import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFree
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometryFree

/-! Apply the free-to-free estimate to every adjacent pair in a frame. -/

namespace GN06.JointGeometry.Frame

open GN06.Segments GN06.Ordinary GN06.GridStep GN06.ColumnCRT GN06.ColumnGraph.Concrete
open GN06.Translate.Supply

theorem consecutive {S : Segment} {s j : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {G : GridStep.Grid S s}
    {I : Finset ℕ} {X : ℕ → Anchor s} {Y : ℕ → ℤ} {z : ℕ → ℕ}
    {p : ℕ → Duo} {W : ℕ → Row.Slot → ℕ}
    (h : Frame G j ρ C I X Y z p W) (st : Stage S s j) (hd : Distribution S s j)
    (hC : Classes S (2^s) j ρ C) (v : ℕ → ℕ) (i : ℕ) :
    Joint.Consecutive S s j C v (p i) (p (i+1)) :=
  st.free_free hd v (h.windows st hC i)

end GN06.JointGeometry.Frame
