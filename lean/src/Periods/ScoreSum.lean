module

public import Periods.Score

@[expose] public section
namespace Periods.Score
open Finset

variable {α β : Type} [Fintype α] [Fintype β]

def strictTest (f : α → ℕ) (g : β → ℕ) (k : ℕ) : Prop :=
  ∃ a, (∀ i, i ≠ a → f i = 0) ∧ 0 < f a ∧
    0 < ∑ j, g j ∧ ∑ j, g j < k * f a

theorem lower {f : α → ℕ} {g : β → ℕ} {b μ : ℚ} {k : ℕ}
    (hb : 1 ≤ b) (hμ : 0 < μ) (hk : 2 * μ ≤ k) [Decidable (strictTest f g k)] :
    score (count f 1) (count g 1) (count g 2) b μ ≤
      if strictTest f g k then (1 : ℚ) else 0 := by
  by_cases hp : 0 < score (count f 1) (count g 1) (count g 2) b μ
  · have test : strictTest f g k := positive_test hb hμ hk hp
    rw [ite_eq_left test]
    exact (score_data hb hμ hp).2.2.2.2
  · apply (le_of_not_gt hp).trans
    split <;> simp

/-- One score per conductor and prime, with both list lengths allowed to vary. -/
theorem total {ι : Type} (s : Finset ι) (A B : ι → Type)
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (f : (i : ι) → A i → ℕ) (g : (i : ι) → B i → ℕ)
    (k : ι → ℕ) (μ : ι → ℚ) (b : ℚ)
    (hb : 1 ≤ b) (hμ : ∀ i ∈ s, 0 < μ i) (hk : ∀ i ∈ s, 2 * μ i ≤ k i)
    [DecidablePred (fun i => strictTest (f i) (g i) (k i))] :
    (∑ i ∈ s, score (count (f i) 1) (count (g i) 1) (count (g i) 2) b (μ i)) ≤
      ((s.filter fun i => strictTest (f i) (g i) (k i)).card : ℚ) := by
  calc
    _ ≤ ∑ i ∈ s, if strictTest (f i) (g i) (k i) then (1 : ℚ) else 0 :=
      sum_le_sum fun i hi => lower hb (hμ i hi) (hk i hi)
    _ = _ := by rw [← sum_filter]; simp

end Periods.Score
end
