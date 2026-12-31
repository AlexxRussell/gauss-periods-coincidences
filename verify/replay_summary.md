# Verification Summary: Coinciding Gauss Periods (Part 1 and Length-4 Relaxation)

Date: 31 December 2026

## 1. Scope Summary
- Part 1 resolves Gauss's *Analysis residuorum* section 251 existence question for `e = 5, 6, 7` via explicit prime pairs verified by both direct coset enumeration and unmodified Lean `v4.37.1` (`module` mode).
- Part 2 proves an unconditional extension-field relaxation (`q^4 = 1 mod n`) for infinitely many prime conductors `n >= 29`, `n = 1 (mod 4)`, together with `V_n^3 | I^2` universally and `V_n^2 | I` for all `n != 41` (with necessary exception `V_41 = 9`, `I(41, 10) = 2241`). Strict prime-field Part 2 infinitude (`q = 1 mod n`) remains open.

## 2. Independent Direct Coset-Enumeration Dual-Mode Replay
Script: `witness/check.py` (uses explicit `need()` raising `ValueError`, zero bare `assert` statements).
- Standard mode (`python -B`): `verify/witness_debug.json` matches the archived replay byte-for-byte.
- Optimized mode (`python -B -O`): `verify/witness_opt.json` matches `verify/witness_debug.json` byte-for-byte.
- Confirmed all 3 Part 1 witnesses (`e=5: (17859631, 535788931, g=11, r=2163962, (2,3) -> 291757342)`, `e=6: (1121443, 47100607, g=2, r=27332479, (3,4) -> 8772455)`, `e=7: (23899, 95597, g=2, r=16, (0,2) -> 75296)`), the Gauss section 252 control `(31, 5, 311)` (`{17, 67, 91, 183, 263}`), and 8 rejected single-field mutations.

## 3. Stock Lean `v4.37.1` `module`-Mode Suite (`lean/`)
- **37 modules, 56/56 audited declarations**, compiled with `-DwarningAsError=true`.
- **Init-only modules:** `Periods.Run`, `Periods.Rows5Part0`..`18`, `Periods.Rows5`, `Periods.Rows6`, `Periods.Rows7` (23 modules).
- **Mathlib v4.37.1 modules:** `Periods.{Join,Append,Orders,Instances,Finish,Table7,Table6,Table5,All,Square,Example,Offset,Score,ScoreSum}` (14 modules).
- **Axioms (`lean/audit.log`):** 56/56 strictly within `{propext, Classical.choice, Quot.sound}`. Zero `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe`, `extern`, `implemented_by`, or `partial`.
- **Kernel replay (`lean/leanchecker.log`):** `leanchecker -v` exited 0 on all 5 roots (`Periods.All`, `Periods.Square`, `Periods.Example`, `Periods.Offset`, `Periods.ScoreSum`). Full SHA-256 manifest in `lean/receipt.json`.
