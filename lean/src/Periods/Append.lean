module

public import Periods.Join

@[expose] public section
namespace Periods

theorem Piece.append {p g e d m n x y z a b : ℕ} (length sum : ℕ)
    (h₁ : Piece p g e d m x y a) (h₂ : Piece p g e d n y z b)
    (hk : m + n = length) (hs : a + b = sum) :
    Piece p g e d length x z sum := by
  subst length sum
  exact h₁.join h₂

end Periods
end
