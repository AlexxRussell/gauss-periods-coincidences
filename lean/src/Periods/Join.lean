module

public import Periods.Run
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
The integer evaluator gives both an exact endpoint and a sum of nonnegative
differences. Composition uses disjoint successive ranges of the same orbit.
-/
namespace Periods
open Finset Function

def tally (p g e d k x : ℕ) : ℕ :=
  ∑ j ∈ range k, price p g d ((hop p g e)^[j] x)

theorem hop_zero (p g x : ℕ) : hop p g 0 x = x := rfl

theorem hop_succ (p g k x : ℕ) :
    hop p g (k+1) x = hop p g k x ^ g % p := rfl

theorem hop_small {p g k x : ℕ} (hx : x < p) : hop p g k x < p := by
  cases k with
  | zero => exact hx
  | succ k =>
    rw [hop_succ]
    exact Nat.mod_lt _ (Nat.zero_le x |>.trans_lt hx)

theorem chain_small {p g e k x : ℕ} (hx : x < p) : (hop p g e)^[k] x < p := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [iterate_succ_apply']
    exact hop_small ih

theorem run_succ (p g e d k x s : ℕ) :
    run p g e d (k+1) x s =
      run p g e d k (hop p g e x) (s + price p g d x) := rfl

theorem run_value (p g e d k x s : ℕ) :
    run p g e d k x s = (hop p g e)^[k] x + p * (s + tally p g e d k x) := by
  induction k generalizing x s with
  | zero =>
    simp only [tally,range_zero,sum_empty,add_zero]
    rfl
  | succ k ih =>
    rw [run_succ,ih,iterate_succ_apply]
    simp only [tally,sum_range_succ',iterate_succ_apply,iterate_zero_apply]
    ring

theorem Piece.unpack {p g e d k x y s : ℕ} (h : Piece p g e d k x y s) :
    (hop p g e)^[k] x = y ∧ tally p g e d k x = s := by
  obtain ⟨hr,hx,hy⟩ := h
  rw [run_value, zero_add] at hr
  have h₁ := congrArg (fun z => z % p) hr
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt (chain_small hx)] at h₁
  rw [h₁] at hr
  exact ⟨h₁, Nat.eq_of_mul_eq_mul_left (Nat.zero_le x |>.trans_lt hx)
    (Nat.add_left_cancel hr)⟩

theorem Piece.join {p g e d m n x y z a b : ℕ}
    (h₁ : Piece p g e d m x y a) (h₂ : Piece p g e d n y z b) :
    Piece p g e d (m+n) x z (a+b) := by
  obtain ⟨xy,sa⟩ := h₁.unpack
  obtain ⟨yz,sb⟩ := h₂.unpack
  have hs : tally p g e d (m+n) x = a+b := by
    unfold tally at *
    rw [sum_range_add,sa]
    simp_rw [Nat.add_comm m, iterate_add_apply, xy]
    rw [sb]
  refine ⟨?_,h₁.2.1,h₂.2.2⟩
  rw [run_value,zero_add,hs, Nat.add_comm m,iterate_add_apply,xy,yz]

def period (p g r e i k : ℕ) : ZMod p :=
  ∑ j ∈ range k, (r : ZMod p) ^ (g ^ (e*j+i))

theorem hop_power (p g k x : ℕ) : (hop p g k x : ZMod p) = (x : ZMod p) ^ (g^k) := by
  induction k with
  | zero => simp [hop_zero]
  | succ k ih =>
    rw [hop_succ,ZMod.natCast_mod,Nat.cast_pow,ih,pow_succ g,pow_mul]

theorem chain_power {p g r e i j x : ℕ} (hx : (x : ZMod p) = (r : ZMod p) ^ (g^i)) :
    (((hop p g e)^[j] x : ℕ) : ZMod p) = (r : ZMod p) ^ (g ^ (e*j+i)) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [iterate_succ_apply',hop_power,ih,← pow_mul,← pow_add]
    rw [show e*(j+1)+i=e*j+i+e by ring]

theorem cast_tally {p g r e i d k x : ℕ} (h : x < p)
    (hx : (x : ZMod p) = (r : ZMod p) ^ (g^i)) :
    (tally p g e d k x : ZMod p) = period p g r e i k - period p g r e (i+d) k := by
  unfold tally period
  rw [Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have le : hop p g d ((hop p g e)^[j] x) ≤ (hop p g e)^[j] x + p :=
    (hop_small (chain_small h)).le.trans (Nat.le_add_left _ _)
  unfold price
  rw [Nat.cast_sub le,Nat.cast_add,ZMod.natCast_self,add_zero,hop_power,
    chain_power hx,←pow_mul,←pow_add,add_assoc]

theorem Piece.collision {p g r e i d k x y s : ℕ} (h : Piece p g e d k x y s)
    (hx : (x : ZMod p) = (r : ZMod p) ^ (g^i)) (hs : s % p = 0) :
    period p g r e i k = period p g r e (i+d) k := by
  have hc := cast_tally (e := e) (d := d) (k := k) h.2.1 hx
  rw [h.unpack.2,←ZMod.natCast_mod s p,hs,Nat.cast_zero] at hc
  exact sub_eq_zero.mp hc.symm

end Periods
end
