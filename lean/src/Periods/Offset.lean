module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section
/-! The arithmetic dichotomy for the local Gauss period test. The arguments
are integer valuations. The correspondence with the period polynomial and
its resultant is a separate step. -/
namespace Periods.Offset
open Finset
variable {j L k w x y : ℤ}

/-- Positive offset below L prevents cancellation in every local factor. -/
theorem separate (hj : 0 < j) (hL : j < L) (x w : ℤ) :
    L*x ≠ j + L*w := by
  intro h
  rcases le_or_gt x w with he|he
  · have := mul_le_mul_of_nonneg_left he (by omega : 0 ≤ L)
    omega
  · have := mul_le_mul_of_nonneg_left (show w+1 ≤ x by omega) (by omega : 0 ≤ L)
    rw [mul_add,mul_one] at this
    omega

def loss (j L k w x : ℤ) := min 0 (L*(k*x) - (j+L*w))

theorem safe (hL : j < L) (hj : 0 < j) (h : w < k*x) : loss j L k w x = 0 := by
  have := mul_le_mul_of_nonneg_left (show w+1 ≤ k*x by omega) (by omega : 0 ≤ L)
  rw [mul_add,mul_one] at this
  unfold loss
  omega

theorem drop (hL : 0 ≤ L) (h : k*x ≤ w) : loss j L k w x ≤ -j := by
  have := mul_le_mul_of_nonneg_left h hL
  unfold loss
  omega

def test {ι : Type*} (j L k w x y : ℤ) (S : Finset ι) (z : ι → ℤ) :=
  L*(k*x) + loss j L k w y + ∑ i ∈ S, loss j L k w (z i)

theorem dichotomy {ι : Type*} (S : Finset ι) (z : ι → ℤ)
    (hj : 0 < j) (hL : j < L) (hk : 0 < k) (hw : 0 ≤ w)
    (hx : x ≤ 0) (hy : 0 < y → x = 0) (hz : ∀ i ∈ S, y ≤ z i) :
    (w < k*y ∧ test j L k w x y S z = 0) ∨
    (k*y ≤ w ∧ test j L k w x y S z ≤ -j) := by
  rcases lt_or_ge w (k*y) with he|he
  · have hp : 0 < y := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos hk.le hn
      omega
    left
    refine ⟨he,?_⟩
    have hsum : ∑ i ∈ S, loss j L k w (z i) = 0 := by
      apply sum_eq_zero
      intro i hi
      exact safe hL hj (he.trans_le (mul_le_mul_of_nonneg_left (hz i hi) hk.le))
    rw [test,hy hp,mul_zero,mul_zero,safe hL hj he,hsum,add_zero,add_zero]
  · right
    refine ⟨he,?_⟩
    have hl : 0 ≤ L := by omega
    have hsum : ∑ i ∈ S, loss j L k w (z i) ≤ 0 :=
      sum_nonpos (fun _ _ => min_le_left _ _)
    have ht := mul_nonpos_of_nonneg_of_nonpos hl (mul_nonpos_of_nonneg_of_nonpos hk.le hx)
    have hb := drop (j := j) hl he
    unfold test
    omega

theorem cap (hk : 0 < k) (hw : 0 ≤ w) (h : y ≤ x) :
    min w (k * min x w) < k*y ↔ w < k*y := by
  have hx := mul_le_mul_of_nonneg_left h hk.le
  have ha := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hw
  rw [one_mul] at ha
  rcases le_total x w with he|he
  · rw [min_eq_left he]
    omega
  · rw [min_eq_right he]
    omega

end Periods.Offset
end
