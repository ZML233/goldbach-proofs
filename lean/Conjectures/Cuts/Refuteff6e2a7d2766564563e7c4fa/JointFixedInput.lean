import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTables

/-! Local input for the ordinary joints adjacent to a prescribed free row. -/

namespace GN06.ColumnGraph.Concrete.Joint

open GN06.Segments GN06.Ordinary GN06.OrdinaryCRT GN06.Obstruction
open GN06.ColumnCRT GN06.Translate.Bounded GN06.ReuseRows Finset

noncomputable section

/-- Conditions common to the two kinds of fixed-side middle lists. -/
def Middle (S : Segment) (s j : ℕ) (C : ℕ → ℤ) (v : ℕ → ℕ)
    (t : Row.Slot) (a : ℤ) (w : ℕ) : Prop :=
  let M := baseModulus S (2^s) j
  InLine M (SizeBudget.length S s j) a w ∧ 0 < w ∧
  (w:ℤ) ≡ C (slot t) [ZMOD (M:ℤ)] ∧ (∀ l, Sift S s j v (neighbor w l))

def Protected (M X : ℕ) (z : ℤ) : Prop := z.natAbs.Coprime M ∧ inBand X z

def PrimeAt (X q : ℕ) : Prop := q.Prime ∧ X < 2*q ∧ q ≤ 2*X

/-- Two incoming labels are already prime. Both outgoing ones vary. -/
def RawLeft (S : Segment) (s j : ℕ) (C : ℕ → ℤ) (v : ℕ → ℕ)
    (p : Duo) (L : Row) : Prop :=
  let M := baseModulus S (2^s) j
  let N := SizeBudget.length S s j
  let X := scale (advance j)
  ∀ t : Row.Slot, ∃ (a : ℤ) (A : Finset ℕ),
    N ≤ A.card * (advance j)^6 ∧ ∀ w ∈ A, Middle S s j C v t a w ∧
      (∀ i, PrimeAt X (w - left S L t i)) ∧
      ∀ i y, InLine M N (coord p i : ℤ) y →
        Protected M X ((y:ℤ) - neighbor w i)

/-- Two outgoing labels are already prime. The incoming ones coincide. -/
def RawRight (S : Segment) (s j : ℕ) (C : ℕ → ℤ) (v : ℕ → ℕ)
    (p : Duo) (R : Row) : Prop :=
  let M := baseModulus S (2^s) j
  let N := SizeBudget.length S s j
  let X := scale (advance j)
  ∀ t : Row.Slot, ∃ (a : ℤ) (A : Finset ℕ),
    N ≤ A.card * (advance j)^6 ∧ ∀ w ∈ A, Middle S s j C v t a w ∧
      (∀ i, PrimeAt X (right S R t i - neighbor w i)) ∧
      ∀ y, InLine M N (coord p t.1 : ℤ) y →
        Protected M X ((w:ℤ) - neighbor y t.2)

end
end GN06.ColumnGraph.Concrete.Joint
