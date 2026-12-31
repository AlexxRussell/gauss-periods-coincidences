module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-! A simultaneous collision for the four-element orbits. -/
namespace Periods
variable {K : Type*} [Field K]

def block (x y : K) := x + x⁻¹ + y + y⁻¹

theorem block_factor {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    block x y = (x+y)*(x*y+1)/(x*y) := by
  unfold block
  field_simp
  ring

theorem block_identity {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    block (x^3) (y^3) - block x y =
      block x y * (block (x^2) (y^2) - block (x*y) (y/x)) := by
  unfold block
  field_simp
  ring

theorem not_opposite {x y : K} {n : ℕ} (hn : Odd n)
    (hx : x ^ n = 1) (hy : y ^ n = 1) (hne : x ≠ y) : x + y ≠ 0 := by
  intro hz
  have h := eq_neg_of_add_eq_zero_left hz
  rw [h,hn.neg_pow,hy] at hx
  apply hne
  rw [h, ← neg_one_mul y,hx,one_mul]

theorem block_ne_zero {x y : K} {n : ℕ} (hn : Odd n)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxn : x ^ n = 1) (hyn : y ^ n = 1)
    (hd : x ≠ y) (hp : x*y ≠ 1) : block x y ≠ 0 := by
  have hxy : (x*y)^n=1 := by rw [mul_pow,hxn,hyn,mul_one]
  rw [block_factor hx hy]
  exact div_ne_zero (mul_ne_zero (not_opposite hn hxn hyn hd)
    (not_opposite hn hxy (one_pow _) hp)) (mul_ne_zero hx hy)

def lengthFour (z : K) (h j : ℕ) := block (z^j) ((z^h)^j)

theorem two_pairs {z : K} {h n : ℕ} (hn : Odd n) (hz : z ≠ 0)
    (hr : z ^ n = 1) (hh : z ^ (h*h+1) = 1)
    (hd : z ≠ z^h) (hp : z * z^h ≠ 1) :
    lengthFour z h 3 = lengthFour z h 1 ↔
      lengthFour z h 2 = lengthFour z h (1+h) := by
  have hs : (z^h)^n = 1 := by rw [pow_right_comm,hr,one_pow]
  have inv : (z^h)^h = z⁻¹ := by
    apply (mul_left_inj' hz).mp
    rw [←pow_mul, ←pow_succ, hh, inv_mul_cancel₀ hz]
  have hc := block_ne_zero hn hz (pow_ne_zero h hz) hr hs hd hp
  unfold lengthFour
  rw [pow_one,pow_one, pow_add,pow_one,pow_add,pow_one,inv, ←div_eq_mul_inv,
    ←sub_eq_zero,block_identity hz (pow_ne_zero h hz),mul_eq_zero,or_iff_right hc,
    sub_eq_zero]

end Periods
end
