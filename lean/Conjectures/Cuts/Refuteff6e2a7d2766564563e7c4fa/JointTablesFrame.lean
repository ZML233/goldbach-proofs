import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTables
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometryFrame

/-! The two kinds of information required from the local prime
estimates. A fixed neighbor is requested only across an ordinary
joint. A free-free joint instead has an exceptional set of its own. -/

namespace GN06.ColumnGraph.Concrete.Joint
open GN06.Segments GN06.Ordinary GN06.GridStep GN06.Translate.Supply

noncomputable section
open scoped Classical

variable {S : Segment} {s j i : ℕ} {G : Grid S s} {I : Finset ℕ}
  {X : ℕ → Anchor s} {Y : ℕ → ℤ} {L R : Row}

def before (G : Grid S s) (j : ℕ) (I : Finset ℕ) (X : ℕ → Anchor s) (Y : ℕ → ℤ)
    (i : ℕ) : Option Row :=
  if 0 < i ∧ i-1 ∈ G.ordinary (advance j) I ∧ i-1 ∉ freeRows G (advance j) I then
    some (gridRow G j I X Y (i-1) (0,0)) else none

def after (G : Grid S s) (j : ℕ) (I : Finset ℕ) (X : ℕ → Anchor s) (Y : ℕ → ℤ)
    (i : ℕ) : Option Row :=
  if i ∈ G.ordinary (advance j) I ∧ i+1 ∉ freeRows G (advance j) I then
    some (gridRow G j I X Y (i+1) (0,0)) else none

theorem before_eq :
    before G j I X Y i = some L ↔
      0 < i ∧ i-1 ∈ G.ordinary (advance j) I ∧ i-1 ∉ freeRows G (advance j) I ∧
      gridRow G j I X Y (i-1) (0,0) = L := by
  unfold before
  split <;> simp_all

theorem after_eq :
    after G j I X Y i = some R ↔
      i ∈ G.ordinary (advance j) I ∧ i+1 ∉ freeRows G (advance j) I ∧
      gridRow G j I X Y (i+1) (0,0) = R := by
  unfold after
  split <;> simp_all

structure LocalCounts (G : Grid S s) (j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (v : ℕ → ℕ)
    (I : Finset ℕ) (X : ℕ → Anchor s) (Y : ℕ → ℤ) (p : ℕ → Duo) : Prop where
  free : ∀ i ∈ freeRows G (advance j) I,
    Free S s j ρ C v (p i) (before G j I X Y i) (after G j I X Y i)
  both : ∀ i ∈ G.ordinary (advance j) I, i ∈ freeRows G (advance j) I →
    i+1 ∈ freeRows G (advance j) I → Consecutive S s j C v (p i) (p (i+1))

end
end GN06.ColumnGraph.Concrete.Joint
