module

public import Periods.Instances
public import Periods.Join

@[expose] public section
namespace Periods

/-- Existence question for a fixed number of periods. -/
def CollisionAt (e : ℕ) : Prop :=
  ∃ n p g r i j : ℕ, Nat.Prime n ∧ Nat.Prime p ∧ 2 < n ∧ 2 < p ∧
    p % n = 1 ∧ e ∣ n - 1 ∧ 3 ≤ e ∧ 2*e < n-1 ∧
    0 < g ∧ g < n ∧ orderOf ((g : ℕ) : ZMod n) = n-1 ∧
    0 < r ∧ r < p ∧ orderOf ((r : ℕ) : ZMod p) = n ∧ i < j ∧ j < e ∧
    period p g r e i ((n-1)/e) = period p g r e j ((n-1)/e)

theorem exhibit7 (h : Piece 95597 2 7 2 3414 16 16 326846143) : CollisionAt 7 := by
  refine ⟨23899, 95597, 2, 16, 0, 2, pn7, pp7,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, generator7, by decide, by decide, root7, by decide, by decide, ?_⟩
  refine h.collision (i := 0) (r := 16) ?_ (by decide +kernel)
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
  decide +kernel

theorem exhibit6 (h : Piece 47100607 2 6 1 186907 43636115 43636115 8809179426603) : CollisionAt 6 := by
  refine ⟨1121443, 47100607, 2, 27332479, 3, 4, pn6, pp6,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, generator6, by decide, by decide, root6, by decide, by decide, ?_⟩
  refine h.collision (i := 3) (r := 27332479) ?_ (by decide +kernel)
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
  decide +kernel

theorem exhibit5 (h : Piece 535788931 11 5 1 3571926 282497800 282497800 1913349422026928) : CollisionAt 5 := by
  refine ⟨17859631, 535788931, 11, 2163962, 2, 3, pn5, pp5,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, generator5, by decide, by decide, root5, by decide, by decide, ?_⟩
  refine h.collision (i := 2) (r := 2163962) ?_ (by decide +kernel)
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
  decide +kernel

end Periods
end
