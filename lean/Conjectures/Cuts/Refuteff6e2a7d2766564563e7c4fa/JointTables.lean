import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Residual

/-! Deterministic ordinary lists after the early residues have been
fixed. All labels are tested at their actual positive offsets.
The late residues have no role in the definitions. -/

namespace GN06.ColumnGraph.Concrete.Joint
open GN06.Segments GN06.GridStep GN06.ColumnCRT GN06.Ordinary GN06.OrdinaryCRT
open GN06.ReuseRows GN06.Obstruction GN06.Intersections
open GN06.Translate GN06.Translate.Bounds GN06.Translate.Bounded GN06.Translate.Supply
open Finset

noncomputable section
open scoped Classical

def Sift (S : Segment) (s j : ℕ) (v : ℕ → ℕ) (u : ℕ) : Prop :=
  ∀ q ∈ early (tested (2^s) j (baseModulus S (2^s) j)) j, ¬ q ∣ v q + u

/-- Four independent middle lists for one ordinary joint. -/
def Bridge (S : Segment) (s j : ℕ) (C : ℕ → ℤ) (v : ℕ → ℕ) (L R : Row) : Prop :=
  ∀ t : Row.Slot, ∃ (a : ℤ) (A : Finset ℕ),
    SizeBudget.length S s j ≤ A.card * (advance j)^20 ∧ ∀ w ∈ A,
      InLine (baseModulus S (2^s) j) (SizeBudget.length S s j) a w ∧ 0 < w ∧
      (w:ℤ) ≡ C (slot t) [ZMOD (baseModulus S (2^s) j:ℤ)] ∧
      (∀ l, Sift S s j v (neighbor w l)) ∧
      ∀ i, let q := label (left S L t) (right S R t) w i
           q.Prime ∧ scale (advance j) < 2*q ∧ q ≤ 2*scale (advance j)

def Lines (S : Segment) (s j : ℕ) (p x : Duo) : Prop :=
  ∀ i, InLine (baseModulus S (2^s) j) (SizeBudget.length S s j) (coord p i : ℤ) (coord x i)

/-- A fixed row on either side is optional. For a pair of consecutive
free rows the separate exceptional-pair estimate is used instead. -/
def Free (S : Segment) (s j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (v : ℕ → ℕ)
    (p : Duo) (A B : Option Row) : Prop :=
  ∃ Z : Finset Duo, (SizeBudget.length S s j)^2 ≤ Z.card * (advance j)^10 ∧ ∀ x ∈ Z,
    Lines S s j p x ∧ 0 < x.1 ∧ 0 < x.2 ∧ RowClass S (2^s) j ρ (.free x.1 x.2) ∧
    (∀ u ∈ states x, Sift S s j v u) ∧
    (∀ L, A = some L → Bridge S s j C v L (.free x.1 x.2)) ∧
    (∀ R, B = some R → Bridge S s j C v (.free x.1 x.2) R)

def Consecutive (S : Segment) (s j : ℕ) (C : ℕ → ℤ) (v : ℕ → ℕ) (p r : Duo) : Prop :=
  ∃ E : Finset (Duo × Duo), E.card * (advance j)^200 ≤ (SizeBudget.length S s j)^4 ∧ ∀ x y,
    Lines S s j p x → Lines S s j r y → (x,y) ∉ E →
    Bridge S s j C v (.free x.1 x.2) (.free y.1 y.2)

end
end GN06.ColumnGraph.Concrete.Joint
