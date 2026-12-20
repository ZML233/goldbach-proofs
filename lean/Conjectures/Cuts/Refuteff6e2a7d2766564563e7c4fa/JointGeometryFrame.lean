import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometry
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Residual

/-! The ordinary rows can be handled with a single starting pair of
progressions per row. The two members of each fixed pair refer to the
actual copy shifts, before adding old entry or exit offsets. -/

namespace GN06.JointGeometry

open Finset GN06.Segments GN06.GridStep GN06.Ordinary GN06.ReuseRows
open GN06.ColumnGraph GN06.ColumnGraph.Concrete GN06.ColumnCRT

noncomputable section

variable {S : Segment} {s j i : ℕ} {ρ : ℤ} {C : ℕ → ℤ}
  {G : Grid S s} {I : Finset ℕ} {X : ℕ → Translate.Supply.Anchor s} {Y : ℕ → ℤ}
  {z : ℕ → ℕ} {p : ℕ → Duo} {W : ℕ → Row.Slot → ℕ}


structure FixedAt (S : Segment) (s j : ℕ) (ρ : ℤ) (r u v : ℕ) : Prop where
  positive : ∀ l, 0 < Row.pick u v l
  cap : ∀ l, Row.pick u v l + Layout.bound j ≤ (4*copies (advance j))*(scale (advance j)/2+1)
  close : ∀ l, 10000*((Row.pick u v l:ℤ)-r).natAbs ≤ 3*scale (advance j)
  classOf : ∀ l, (Row.pick u v l:ℤ) ≡ ρ [ZMOD (baseModulus S (2^s) j:ℤ)]
  left_gap : 8*((u:ℤ)-v).natAbs ≤ scale (advance j)
  right_gap : 8*((u:ℤ)-v-2).natAbs ≤ scale (advance j)

structure Frame (G : Grid S s) (j : ℕ) (ρ : ℤ) (C : ℕ → ℤ)
    (I : Finset ℕ) (X : ℕ → Translate.Supply.Anchor s) (Y : ℕ → ℤ)
    (z : ℕ → ℕ) (p : ℕ → Duo) (W : ℕ → Row.Slot → ℕ) : Prop where
  schedule : Schedule G (advance j) I z
  positive : ∀ i l, 0 < coord (p i) l
  ordered : ∀ i, (p i).1 + (baseModulus S (2^s) j) * (SizeBudget.length S s j) < (p i).2
  top : ∀ i ≤ (copies (advance j)), (p i).2 + (baseModulus S (2^s) j) * (SizeBudget.length S s j) ≤ (4*copies (advance j))*(scale (advance j)/2+1)
  ends : (p 0).2 + (baseModulus S (2^s) j) * (SizeBudget.length S s j) < (p (copies (advance j))).1
  fixedClass : ∀ i, RowClass S (2^s) j ρ (.free (p i).1 (p i).2)
  near : ∀ i l, 100*((coord (p i) l:ℤ)-z i).natAbs ≤ (scale (advance j))
  middle_pos : ∀ i t, 0 < W i t
  middle_class : ∀ i t, (W i t:ℤ) ≡ C (slot t) [ZMOD ((baseModulus S (2^s) j):ℤ)]
  middle_near : ∀ i t, z i + (scale (advance j)) ≤ W i t ∧ W i t < z i + (scale (advance j)) + (baseModulus S (2^s) j)
  ordinary : ∀ i ∈ G.ordinary (advance j) I, i ∈ freeRows G (advance j) I ∨ i+1 ∈ freeRows G (advance j) I
  copy : ∀ i ≤ (copies (advance j)), i ∉ freeRows G (advance j) I →
    ∃ u v, gridRow G j I X Y i (0,0) = .copied u v ∧ FixedAt S s j ρ (z i) u v
  left_pass : ∀ i ∈ G.ordinary (advance j) I, ∀ u v, gridRow G j I X Y i (0,0) = .copied u v →
    (u:ℤ)-v ∉ exclusions S s j (ports S ρ C) 0
  right_pass : ∀ i ∈ G.ordinary (advance j) I, ∀ u v, gridRow G j I X Y (i+1) (0,0) = .copied u v →
    (u:ℤ)-v-2 ∉ exclusions S s j (ports S ρ C) 0

namespace Frame

variable (h : Frame G j ρ C I X Y z p W)
include h

theorem first : z 0 = 0 := h.schedule.first
theorem last : z (copies (advance j)) = 2*(copies (advance j))*(scale (advance j)) := h.schedule.last

theorem step (i : ℕ) :
    100*z i + 198*(scale (advance j)) ≤ 100*z (i+1) ∧ 100*z (i+1) ≤ 100*z i + 202*(scale (advance j)) :=
  h.schedule.step i

theorem fixed (i : ℕ) (hi : i ≤ (copies (advance j))) (hn : i ∉ freeRows G (advance j) I) :
    ∃ u v, u ≤ ((4*copies (advance j))*(scale (advance j)/2+1)) ∧ v ≤ ((4*copies (advance j))*(scale (advance j)/2+1)) ∧ gridRow G j I X Y i (0,0) = .copied u v := by
  obtain ⟨u,v,he,hd⟩ := h.copy i hi hn
  exact ⟨u,v,(Nat.le_add_right _ _).trans (hd.cap true),
    (Nat.le_add_right _ _).trans (hd.cap false),he⟩

end Frame

end
end GN06.JointGeometry
