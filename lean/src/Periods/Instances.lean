module

public import Periods.Orders

@[expose] public section
namespace Periods

theorem certN7 : Nat.Prime 23899 ∧ orderOf ((2 : ℕ) : ZMod 23899) = 23899-1 := by
  refine prime_and_order (by decide) ?_ ?_
  · exact (pow_iff [false,true,false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel)).mpr (by decide +kernel)
  intro q hq hd
  rw [show 23899-1 = 2 * (3 * (7 * (569))) by decide] at hd
  simp only [hq.dvd_mul, prime_cases hq (show Nat.Prime 2 by norm_num), prime_cases hq (show Nat.Prime 3 by norm_num), prime_cases hq (show Nat.Prime 7 by norm_num), prime_cases hq (show Nat.Prime 569 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact mt (pow_iff [true,false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,false,true,false,true] (by decide +kernel)).mp (by decide +kernel)

theorem pn7 : Nat.Prime 23899 := certN7.1
theorem generator7 : orderOf ((2 : ℕ) : ZMod 23899) = 23898 := certN7.2

theorem certP7 : Nat.Prime 95597 ∧ orderOf ((2 : ℕ) : ZMod 95597) = 95597-1 := by
  refine prime_and_order (by decide) ?_ ?_
  · exact (pow_iff [false,false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel)).mpr (by decide +kernel)
  intro q hq hd
  rw [show 95597-1 = 23899 * (2 * (2)) by decide] at hd
  simp only [hq.dvd_mul, prime_cases hq pn7, prime_cases hq (show Nat.Prime 2 by norm_num), or_self] at hd
  rcases hd with rfl | rfl
  · exact mt (pow_iff [false,false,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel)).mp (by decide +kernel)

theorem pp7 : Nat.Prime 95597 := certP7.1

theorem root7 : orderOf ((16 : ℕ) : ZMod 95597) = 23899 := by
  let _ : Fact (Nat.Prime 23899) := ⟨pn7⟩
  refine orderOf_eq_prime ?_ ?_
  · exact (pow_iff [true,true,false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel)).mpr (by decide +kernel)
  rw [ne_eq, ← Nat.cast_one (R := ZMod _), ZMod.natCast_eq_natCast_iff']
  decide +kernel

theorem certN6 : Nat.Prime 1121443 ∧ orderOf ((2 : ℕ) : ZMod 1121443) = 1121443-1 := by
  refine prime_and_order (by decide) ?_ ?_
  · exact (pow_iff [false,true,false,false,false,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel)).mpr (by decide +kernel)
  intro q hq hd
  rw [show 1121443-1 = 2 * (3 * (7 * (26701))) by decide] at hd
  simp only [hq.dvd_mul, prime_cases hq (show Nat.Prime 2 by norm_num), prime_cases hq (show Nat.Prime 3 by norm_num), prime_cases hq (show Nat.Prime 7 by norm_num), prime_cases hq (show Nat.Prime 26701 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact mt (pow_iff [true,false,false,false,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,true,false,true,true,false,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,true,true,false,false,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,false,true,false,true] (by decide +kernel)).mp (by decide +kernel)

theorem pn6 : Nat.Prime 1121443 := certN6.1
theorem generator6 : orderOf ((2 : ℕ) : ZMod 1121443) = 1121442 := certN6.2

theorem certP6 : Nat.Prime 47100607 ∧ orderOf ((5 : ℕ) : ZMod 47100607) = 47100607-1 := by
  refine prime_and_order (by decide) ?_ ?_
  · exact (pow_iff [false,true,true,true,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel)).mpr (by decide +kernel)
  intro q hq hd
  rw [show 47100607-1 = 1121443 * (7 * (3 * (2))) by decide] at hd
  simp only [hq.dvd_mul, prime_cases hq pn6, prime_cases hq (show Nat.Prime 7 by norm_num), prime_cases hq (show Nat.Prime 3 by norm_num), prime_cases hq (show Nat.Prime 2 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact mt (pow_iff [false,true,false,true,false,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,false,false,true,false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,false,true,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,false,true,false,true,true,true,false,false,false,false,true,false,false,true,true,true,true,true,false,true,true,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [true,true,true,true,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true,false,false,true,true,false,true] (by decide +kernel)).mp (by decide +kernel)

theorem pp6 : Nat.Prime 47100607 := certP6.1

theorem root6 : orderOf ((27332479 : ℕ) : ZMod 47100607) = 1121443 := by
  let _ : Fact (Nat.Prime 1121443) := ⟨pn6⟩
  refine orderOf_eq_prime ?_ ?_
  · exact (pow_iff [true,true,false,false,false,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel)).mpr (by decide +kernel)
  rw [ne_eq, ← Nat.cast_one (R := ZMod _), ZMod.natCast_eq_natCast_iff']
  decide +kernel

theorem certN5 : Nat.Prime 17859631 ∧ orderOf ((11 : ℕ) : ZMod 17859631) = 17859631-1 := by
  refine prime_and_order (by decide) ?_ ?_
  · exact (pow_iff [false,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel)).mpr (by decide +kernel)
  intro q hq hd
  rw [show 17859631-1 = 2 * (3 * (5 * (89 * (6689)))) by decide] at hd
  simp only [hq.dvd_mul, prime_cases hq (show Nat.Prime 2 by norm_num), prime_cases hq (show Nat.Prime 3 by norm_num), prime_cases hq (show Nat.Prime 5 by norm_num), prime_cases hq (show Nat.Prime 89 by norm_num), prime_cases hq (show Nat.Prime 6689 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact mt (pow_iff [true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,true,false,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,true,true,true,false,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel)).mp (by decide +kernel)

theorem pn5 : Nat.Prime 17859631 := certN5.1
theorem generator5 : orderOf ((11 : ℕ) : ZMod 17859631) = 17859630 := certN5.2

theorem certP5 : Nat.Prime 535788931 ∧ orderOf ((10 : ℕ) : ZMod 535788931) = 535788931-1 := by
  refine prime_and_order (by decide) ?_ ?_
  · exact (pow_iff [false,true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel)).mpr (by decide +kernel)
  intro q hq hd
  rw [show 535788931-1 = 17859631 * (5 * (3 * (2))) by decide] at hd
  simp only [hq.dvd_mul, prime_cases hq pn5, prime_cases hq (show Nat.Prime 5 by norm_num), prime_cases hq (show Nat.Prime 3 by norm_num), prime_cases hq (show Nat.Prime 2 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact mt (pow_iff [false,true,true,true,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true,true,false,false,false,true,true,false,false,true,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [false,true,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel)).mp (by decide +kernel)
  · exact mt (pow_iff [true,false,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true] (by decide +kernel)).mp (by decide +kernel)

theorem pp5 : Nat.Prime 535788931 := certP5.1

theorem root5 : orderOf ((2163962 : ℕ) : ZMod 535788931) = 17859631 := by
  let _ : Fact (Nat.Prime 17859631) := ⟨pn5⟩
  refine orderOf_eq_prime ?_ ?_
  · exact (pow_iff [true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,true] (by decide +kernel)).mpr (by decide +kernel)
  rw [ne_eq, ← Nat.cast_one (R := ZMod _), ZMod.natCast_eq_natCast_iff']
  decide +kernel

end Periods
end
