import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.SlotError

/-!
Progression windows for a two-step joint between two free rows.
L and R are the first values of the two pairs of progressions.
B t is the first value of the center progression in slot t.
-/

namespace GN06.JointFree

open GN06.Segments GN06.Obstruction GN06.Ordinary GN06.ReuseRows
open GN06.ColumnGraph Finset

def incoming (L : Duo) (b : ℕ) (t : Row.Slot) : ℤ :=
  (b:ℤ) - (neighbor (coord L t.1) t.2 : ℤ)

def outgoing (R : Duo) (b : ℕ) (i : Bool) : ℤ :=
  (coord R i : ℤ) - (neighbor b i : ℤ)

structure ClassBand (M N X : ℕ) (r : ℤ) : Prop where
  unit : r.natAbs.Coprime M
  band : ∀ z ∈ Icc (1-(N:ℤ)) ((N:ℤ)-1), inBand X (r + (M:ℤ)*z)

structure Windows (S : Segment) (s j : ℕ) (C : ℕ → ℤ)
    (L R : Duo) (B : Row.Slot → ℕ) : Prop where
  left_pos : ∀ i, 0 < coord L i
  center_pos : ∀ t, 0 < B t
  fixed : ∀ t, (B t : ℤ) ≡ C (slot t) [ZMOD (baseModulus S (2^s) j:ℤ)]
  first : ∀ t, ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j)
    (scale (advance j)) (incoming L (B t) t)
  last : ∀ t i, ClassBand (baseModulus S (2^s) j) (SizeBudget.length S s j)
    (scale (advance j)) (outgoing R (B t) i)

end GN06.JointFree
