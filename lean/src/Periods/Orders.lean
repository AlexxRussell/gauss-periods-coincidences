module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section
/-! Small certificates for the exponents in the period examples, low bit first. -/
namespace Periods

def exponent : List Bool → ℕ
  | [] => 0
  | b::bs => exponent bs * 2 + (if b then 1 else 0)

def residue (p a : ℕ) : List Bool → ℕ
  | [] => 1
  | b::bs => (residue p a bs ^ 2 * (if b then a else 1)) % p

theorem residue_cast (p a : ℕ) (l : List Bool) :
    (residue p a l : ZMod p) = (a : ZMod p) ^ exponent l := by
  induction l with
  | nil => simp [residue,exponent]
  | cons b l ih =>
    rw [residue, ZMod.natCast_mod, Nat.cast_mul,Nat.cast_pow, ih, exponent, pow_add,pow_mul]
    cases b <;> simp

theorem pow_iff {a p k : ℕ} (l : List Bool) (h : exponent l = k) :
    (a : ZMod p) ^ k = 1 ↔ residue p a l % p = 1 % p := by
  rw [← h, ← residue_cast, ← Nat.cast_one (R := ZMod p)]
  exact ZMod.natCast_eq_natCast_iff' _ _ _

theorem prime_cases {q n : ℕ} (hq : Nat.Prime q) (hn : Nat.Prime n) :
    q ∣ n ↔ q = n := by
  rw [Nat.dvd_prime hn, or_iff_right hq.ne_one]

theorem prime_and_order {n a : ℕ} (_h : 0 < n - 1)
    (ha : (a : ZMod n) ^ (n-1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ n-1 → (a : ZMod n) ^ ((n-1)/q) ≠ 1) :
    Nat.Prime n ∧ orderOf (a : ZMod n) = n - 1 :=
  ⟨lucas_primality n a ha hd, orderOf_eq_of_pow_and_pow_div_prime ha hd⟩

end Periods
end
