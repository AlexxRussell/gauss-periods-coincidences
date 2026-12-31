#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
export ELAN_HOME="${ELAN_HOME:-$HOME/.local/share/left-to-solve/elan}"
export PATH="$ELAN_HOME/toolchains/leanprover--lean4---v4.37.1/bin:$PATH"

PKGS="${MATHLIB_PACKAGES:-$PWD/.lake/packages}"
MATH_PATH="$PKGS/mathlib/.lake/build/lib/lean:$PKGS/batteries/.lake/build/lib/lean:$PKGS/aesop/.lake/build/lib/lean:$PKGS/Qq/.lake/build/lib/lean:$PKGS/proofwidgets/.lake/build/lib/lean:$PKGS/importGraph/.lake/build/lib/lean:$PKGS/LeanSearchClient/.lake/build/lib/lean:$PKGS/plausible/.lake/build/lib/lean"

SLOT="${COMPILE_SLOT:-}"
MEM="${MEMGUARD:-}"
run_guarded() {
  if [ -n "$SLOT" ] && [ -n "$MEM" ]; then
    run_guarded "$@"
  else
    "$@"
  fi
}

mkdir -p build/Periods

compile_optA() {
  local mod="$1"
  if [ "${FULL_REBUILD:-0}" != "1" ] && [ -f "build/Periods/$mod.olean" ] && [ "src/Periods/$mod.lean" -ot "build/Periods/$mod.olean" ]; then
    echo "[skip-optA] Periods.$mod"
    return 0
  fi
  echo "[compile-optA] Periods.$mod"
  LEAN_PATH="$PWD/build" lean -t0 -j2 -DwarningAsError=true -R src -o "build/Periods/$mod.olean" "src/Periods/$mod.lean"
}

compile_optB() {
  local mod="$1"
  if [ "${FULL_REBUILD:-0}" != "1" ] && [ -f "build/Periods/$mod.olean" ] && [ "src/Periods/$mod.lean" -ot "build/Periods/$mod.olean" ]; then
    echo "[skip-optB] Periods.$mod"
    return 0
  fi
  echo "[compile-optB] Periods.$mod"
  LEAN_PATH="$PWD/build:$MATH_PATH" lean -t0 -j2 -DwarningAsError=true -R src -o "build/Periods/$mod.olean" "src/Periods/$mod.lean"
}

FULL_REBUILD="${FULL_REBUILD:-0}"
export -f compile_optA compile_optB
export PWD MATH_PATH FULL_REBUILD

# Hold one compile slot + memguard for the whole bounded build (<= 4 threads total)
run_guarded bash -euo pipefail -c '
  compile_optA Run
  compile_optB Join
  compile_optB Append
  compile_optB Orders
  compile_optB Instances
  compile_optB Finish
  compile_optA Rows7
  compile_optB Table7
  compile_optA Rows6
  compile_optB Table6

  # Run up to 4 parallel pure-Init Rows5Part builds (-j1 each = 4 threads max per Mac smoothness rule)
  run_part() {
    local mod="Rows5Part$1"
    if [ "$FULL_REBUILD" != "1" ] && [ -f "build/Periods/$mod.olean" ] && [ "src/Periods/$mod.lean" -ot "build/Periods/$mod.olean" ]; then
      echo "[skip-optA] Periods.$mod"
      return 0
    fi
    echo "[compile-optA] Periods.$mod"
    LEAN_PATH="$PWD/build" lean -t0 -j1 -DwarningAsError=true -R src -o "build/Periods/$mod.olean" "src/Periods/$mod.lean"
  }
  for base in 0 4 8 12 16; do
    pids=()
    for off in 0 1 2 3; do
      idx=$((base + off))
      if [ "$idx" -le 18 ]; then
        run_part "$idx" &
        pids+=($!)
      fi
    done
    for pid in "${pids[@]}"; do
      wait "$pid"
    done
  done

  compile_optA Rows5
  compile_optB Table5
  compile_optB All

  # Extra Part 2 modules
  compile_optB Square
  compile_optB Example
  compile_optB Offset
  compile_optB Score
  compile_optB ScoreSum

  echo "[audit] Audit.lean"
  LEAN_PATH="$PWD/build:$MATH_PATH" lean -t0 -j2 -DwarningAsError=true Audit.lean > audit.log 2>&1

  echo "[leanchecker] replaying root modules"
  : > leanchecker.log
  for root in Periods.All Periods.Square Periods.Example Periods.Offset Periods.ScoreSum; do
    echo "=== leanchecker -v $root ===" >> leanchecker.log
    LEAN_PATH="$PWD/build:$MATH_PATH" leanchecker -v "$root" >> leanchecker.log 2>&1
  done
  echo "ALL OK"
'
