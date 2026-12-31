module

public import Periods.Join
public import Periods.Orders

@[expose] public section
namespace Periods
open Finset

def fourSteps (p g e x : ℕ) :=
  x + hop p g e x + hop p g e (hop p g e x) + hop p g e (hop p g e (hop p g e x))

theorem four_value {p g e r i s : ℕ}
    (hs : fourSteps p g e (hop p g i r) % p = s % p) :
    period p g r e i 4 = (s : ZMod p) := by
  have hx : (hop p g i r : ZMod p) = (r : ZMod p)^(g^i) := hop_power _ _ _ _
  have eval : period p g r e i 4 =
      ((∑ j ∈ range 4, (hop p g e)^[j] (hop p g i r) : ℕ) : ZMod p) := by
    unfold period
    rw [Nat.cast_sum]
    exact sum_congr rfl fun _ _ => (chain_power hx).symm
  rw [eval,ZMod.natCast_eq_natCast_iff']
  simp only [sum_range_succ, sum_range_zero,zero_add]
  exact hs

theorem example_generator : orderOf ((2 : ℕ) : ZMod 101) = 100 := by
  refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
  · rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod 101), ZMod.natCast_eq_natCast_iff']
    decide +kernel
  intro q hq hd
  rw [show 100=2*(2*(5*5)) by decide] at hd
  simp only [hq.dvd_mul,prime_cases hq Nat.prime_two,prime_cases hq (show Nat.Prime 5 by decide),
    or_self,or_self_left] at hd
  rcases hd with rfl | rfl <;>
    rw [ne_eq,←Nat.cast_pow,← Nat.cast_one (R := ZMod 101), ZMod.natCast_eq_natCast_iff'] <;>
    decide +kernel

theorem example_root : orderOf ((51 : ℕ) : ZMod 809) = 101 := by
  let _ : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ ?_
  · rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod 809), ZMod.natCast_eq_natCast_iff']
    decide +kernel
  rw [ne_eq, ← Nat.cast_one (R := ZMod 809), ZMod.natCast_eq_natCast_iff']
  decide +kernel

theorem two_pair_example :
    Nat.Prime 101 ∧ Nat.Prime 809 ∧ 809 % 101 = 1 ∧ 25 ∣ 101-1 ∧
    3 ≤ 25 ∧ 2*25 < 101-1 ∧ orderOf ((2 : ℕ) : ZMod 101) = 100 ∧
    orderOf ((51 : ℕ) : ZMod 809) = 101 ∧
    period 809 2 51 25 0 4 = ((309 : ℕ) : ZMod 809) ∧
    period 809 2 51 25 19 4 = ((309 : ℕ) : ZMod 809) ∧
    period 809 2 51 25 1 4 = ((5 : ℕ) : ZMod 809) ∧
    period 809 2 51 25 13 4 = ((5 : ℕ) : ZMod 809) := by
  refine ⟨by norm_num, by norm_num, by decide, by decide, by decide, by decide,
    example_generator,example_root,?_,?_,?_,?_⟩ <;> exact four_value (by decide +kernel)

end Periods
end
