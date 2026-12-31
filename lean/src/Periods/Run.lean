module

@[expose] public section
/-!
Integer evaluation of two columns of a Gauss period table.
The low digit records the next residue, the high part the sum of differences.
-/
namespace Periods

def hop (p g k x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) x (fun _ a => a ^ g % p) k

def price (p g d x : Nat) : Nat := x + p - hop p g d x

def run (p g e d k x s : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun a b => a + p * b)
    (fun _ go a b => go (hop p g e a) (b + price p g d a)) k x s

def Piece (p g e d k x y s : Nat) : Prop :=
  run p g e d k x 0 = y + p * s ∧ x < p ∧ y < p

end Periods
end
