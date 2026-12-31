module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Periods.Score
open Finset

def score (m c d : ℕ) (b μ : ℚ) : ℚ :=
  m * (1 - b * (c / μ - 1)^2 - (m - 1) - d)

theorem score_data {m c d : ℕ} {b μ : ℚ} (hb : 1 ≤ b) (hμ : 0 < μ)
    (h : 0 < score m c d b μ) :
    m = 1 ∧ d = 0 ∧ 0 < c ∧ (c : ℚ) < 2 * μ ∧ score m c d b μ ≤ 1 := by
  unfold score at *
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by
    intro H
    simp [H] at h)
  have hm : (1 : ℚ) ≤ m := by exact_mod_cast hm0
  have h' := (mul_pos_iff_of_pos_left (show (0 : ℚ) < m by linarith)).mp h
  have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  have hs := sq_nonneg ((c : ℚ) / μ - 1)
  have hb' := mul_le_mul_of_nonneg_right hb hs
  have hmd : m + d < 2 := by
    have aux : (m : ℚ) + d < 2 := by linarith
    exact_mod_cast aux
  have one : m = 1 := by omega
  have zero : d = 0 := by omega
  have lo : 0 < (c : ℚ) / μ := by nlinarith
  have hi : (c : ℚ) / μ < 2 := by nlinarith
  refine ⟨one, zero, ?_, (div_lt_iff₀ hμ).mp hi, ?_⟩
  · have t := (lt_div_iff₀ hμ).mp lo
    rw [zero_mul] at t
    exact_mod_cast t
  · rw [one, zero, Nat.cast_zero, Nat.cast_one, one_mul]
    linarith

variable {α β : Type} [Fintype α] [Fintype β]

def count (f : α → ℕ) (j : ℕ) := #{i | j ≤ f i}

theorem single_mark {f : α → ℕ} (h : count f 1 = 1) :
    ∃ a, 0 < f a ∧ ∀ i, i ≠ a → f i = 0 := by
  obtain ⟨a, ha⟩ := card_eq_one.mp h
  have t (i : α) : 1 ≤ f i ↔ i = a := by
    classical
    simpa using (show i ∈ univ.filter (fun x => 1 ≤ f x) ↔ i ∈ ({a} : Finset α) by rw [ha])
  refine ⟨a, (t a).mpr rfl, fun i hi => ?_⟩
  have hh := mt (t i).mp hi
  omega

theorem first_digit {g : β → ℕ} (h : count g 2 = 0) :
    ∑ j, g j = count g 1 := by
  classical
  have H := card_eq_zero.mp h
  have small (j : β) : g j < 2 := by
    by_contra! hj
    have ht : j ∈ univ.filter (fun i => 2 ≤ g i) := by simp [hj]
    rw [H] at ht
    simp at ht
  unfold count
  calc
    ∑ j, g j = ∑ j, if 1 ≤ g j then 1 else 0 := by
      refine sum_congr rfl fun j _ => ?_
      have := small j
      split <;> omega
    _ = _ := by rw [← sum_filter]; simp

/-- A positive score forces one unique positive mark and an index
valuation strictly below the given cutoff times the gap. -/
theorem positive_test {f : α → ℕ} {g : β → ℕ} {b μ : ℚ} {k : ℕ}
    (hb : 1 ≤ b) (hμ : 0 < μ) (hk : 2 * μ ≤ k)
    (h : 0 < score (count f 1) (count g 1) (count g 2) b μ) :
    ∃ a, (∀ i, i ≠ a → f i = 0) ∧ 0 < f a ∧ 0 < ∑ j, g j ∧
      ∑ j, g j < k * f a := by
  obtain ⟨hm, hd, lo, hi, _⟩ := score_data hb hμ h
  obtain ⟨a, pos, he⟩ := single_mark hm
  have lim : count g 1 < k := by exact_mod_cast hi.trans_le hk
  rw [first_digit hd]
  exact ⟨a, he, pos, lo, lim.trans_le (Nat.le_mul_of_pos_right k pos)⟩

end Periods.Score
end
