import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTablesLate
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointTablesFrame

/-! A geometric placement and the two local estimates already imply
all of the raw tables, once the common late windows were retained.
Only failed edges between consecutive free rows are charged. -/

namespace GN06.ColumnGraph.Concrete.Joint
open GN06.Segments GN06.Ordinary GN06.OrdinaryCRT GN06.GridStep
open GN06.Translate.Supply GN06.JointGeometry Finset

noncomputable section
open scoped Classical

variable {S : Segment} {s j i : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {v w : ℕ → ℕ}
  {G : Grid S s} {I : Finset ℕ} {X : ℕ → Anchor s} {Y : ℕ → ℤ}
  {z : ℕ → ℕ} {p : ℕ → Duo} {W : ℕ → Row.Slot → ℕ} {x y : Duo}


def listAt (G : Grid S s) (j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (v w : ℕ → ℕ)
    (I : Finset ℕ) (X : ℕ → Anchor s) (Y : ℕ → ℤ) (p : ℕ → Duo) (i : ℕ) :=
  survivors S s j ρ C v w (p i) (before G j I X Y i) (after G j I X Y i)

def forbidden (S : Segment) (s j : ℕ) (C : ℕ → ℤ) (v : ℕ → ℕ)
    (J : Finset ℕ) (Z : ℕ → Finset Duo) (i : ℕ) (x : Duo) : Finset Duo :=
  if i ∈ J then
    (Z (i+1)).filter (fun y => ¬ Bridge S s j C v (.free x.1 x.2) (.free y.1 y.2))
  else ∅


/-- Only the free case of the rendering is needed here. -/
def FreeRowsOk (G : Grid S s) (j : ℕ) (I : Finset ℕ)
    (X : ℕ → Anchor s) (Y : ℕ → ℤ) : Prop :=
  ∀ i ∈ freeRows G (advance j) I, ∀ x : Duo, gridRow G j I X Y i x = .free x.1 x.2

private theorem fixed_key (hf : Frame G j ρ C I X Y z p W) (hi : i ≤ (copies (advance j)))
    (hn : i ∉ (freeRows G (advance j) I)) : (gridRow G j I X Y) i (0,0) ∈ rowKeys j := by
  obtain ⟨u,v,hu,hv,he⟩ := hf.fixed i hi hn
  rw [he]
  exact copied_key hu hv

private theorem range_free (hi : i ∈ (freeRows G (advance j) I)) : i ≤ (copies (advance j)) :=
  Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hi).1)

private theorem range_ordinary (hi : i ∈ (G.ordinary (advance j) I)) : i < (copies (advance j)) :=
  mem_range.mp (mem_sdiff.mp hi).1

namespace LocalCounts

variable (h : LocalCounts G j ρ C v I X Y p)
include h

theorem lines (hi : i ∈ (freeRows G (advance j) I)) (hx : x ∈ (listAt G j ρ C v w I X Y p) i) : Lines S s j (p i) x :=
  ((h.free i hi).selected.2 x (survivors_subset hx)).1

theorem row_key (st : Stage S s j) (hf : Frame G j ρ C I X Y z p W)
    (hg : FreeRowsOk G j I X Y) (hi : i ≤ (copies (advance j))) (hx : (Allowed (freeRows G (advance j) I) (fun _ => (0,0)) (listAt G j ρ C v w I X Y p)) i x) :
    (gridRow G j I X Y) i x ∈ rowKeys j := by
  by_cases h₁ : i ∈ (freeRows G (advance j) I)
  · rw [hg i h₁]
    exact free_key ((h.lines h₁ (hx.1 h₁).1).key st (hf.ordered i) (hf.top i hi))
  · rw [hx.2 h₁]
    exact fixed_key hf hi h₁

theorem sparse (st : Stage S s j) (hi : i ∈ (freeRows G (advance j) I)) (hi' : i+1 ∈ (freeRows G (advance j) I)) :
    ∑ x ∈ (listAt G j ρ C v w I X Y p) i, ((forbidden S s j C v (G.ordinary (advance j) I) (listAt G j ρ C v w I X Y p)) i x).card ≤ (quota (SizeBudget.length S s j) (advance j)+1)*(quota (SizeBudget.length S s j) (advance j)+1) := by
  by_cases hj : i ∈ (G.ordinary (advance j) I)
  · obtain ⟨E,he,hpass⟩ := h.both i hj hi hi'
    simp only [forbidden,ite_eq_left hj]
    let fail : Duo → Duo → Prop := fun x y =>
      ¬ Bridge S s j C v (.free x.1 x.2) (.free y.1 y.2)
    have hs : (((listAt G j ρ C v w I X Y p) i ×ˢ (listAt G j ρ C v w I X Y p) (i+1)).filter (fun a => fail a.1 a.2)) ⊆ E := by
      intro a ha
      obtain ⟨ha,hno⟩ := mem_filter.mp ha
      obtain ⟨hx,hy⟩ := mem_product.mp ha
      exact by_contra fun hne => hno (hpass a.1 a.2 (h.lines hi hx) (h.lines hi' hy) hne)
    exact (bad_card ((listAt G j ρ C v w I X Y p) i) ((listAt G j ρ C v w I X Y p) (i+1)) fail).ge.trans
      ((card_le_card hs).trans (quota_sq st.large.pos he))
  · simp [forbidden,hj]

theorem edge (hf : Frame G j ρ C I X Y z p W) (hg : FreeRowsOk G j I X Y)
    (hi : i ∈ (G.ordinary (advance j) I)) (hx : (Allowed (freeRows G (advance j) I) (fun _ => (0,0)) (listAt G j ρ C v w I X Y p)) i x) (hy : (Allowed (freeRows G (advance j) I) (fun _ => (0,0)) (listAt G j ρ C v w I X Y p)) (i+1) y)
    (hb : i ∈ (freeRows G (advance j) I) → i+1 ∈ (freeRows G (advance j) I) → y ∉ (forbidden S s j C v (G.ordinary (advance j) I) (listAt G j ρ C v w I X Y p)) i x) :
    Bridge S s j C v ((gridRow G j I X Y) i x) ((gridRow G j I X Y) (i+1) y) := by
  by_cases hl : i ∈ (freeRows G (advance j) I)
  · rw [hg i hl]
    by_cases hr : i+1 ∈ (freeRows G (advance j) I)
    · rw [hg (i+1) hr]
      by_contra hn
      apply hb hl hr
      rw [forbidden,ite_eq_left hi]
      exact mem_filter.mpr ⟨(hy.1 hr).1,hn⟩
    · rw [hy.2 hr]
      obtain ⟨_,_,_,_,_,_,hnext⟩ :=
        (h.free i hl).selected.2 x (survivors_subset (hx.1 hl).1)
      exact hnext _ (after_eq.mpr ⟨hi,hr,rfl⟩)
  · have hr := (hf.ordinary i hi).resolve_left hl
    rw [hx.2 hl,hg (i+1) hr]
    obtain ⟨_,_,_,_,_,hprev,_⟩ :=
      (h.free (i+1) hr).selected.2 y (survivors_subset (hy.1 hr).1)
    exact hprev _ (before_eq.mpr (by simp [hi,hl]))

theorem raw (st : Stage S s j) (hf : Frame G j ρ C I X Y z p W)
    (hg : FreeRowsOk G j I X Y) (he : 0 ∈ (freeRows G (advance j) I) ∧ (copies (advance j)) ∈ (freeRows G (advance j) I)) (hw : Retained S s j ρ C v w) :
    Raw G j ρ C w I X Y := by
  refine ⟨(listAt G j ρ C v w I X Y p),(forbidden S s j C v (G.ordinary (advance j) I) (listAt G j ρ C v w I X Y p)),(SizeBudget.length S s j),quota (SizeBudget.length S s j) (advance j),quota (SizeBudget.length S s j) (advance j)+1,?_,?_,fun _ hi hi' => h.sparse st hi hi',?_⟩
  · intro x hx y hy
    have hx' := h.lines he.1 hx
    have hy' := h.lines he.2 hy
    exact ⟨hx'.ordered st (hf.ordered 0),
      lt_of_lt_of_le (lt_trans (hx'.bounds st false).2 hf.ends) (hy'.bounds st true).1,
      hy'.ordered st (hf.ordered (copies (advance j)))⟩
  · intro i hi
    refine hw.pairs st (h.free i hi) (hf.ordered i) (hf.top i (range_free hi))
      (side_key ?_) (side_key ?_)
    · intro L hL
      obtain ⟨_,hj,hn,rfl⟩ := before_eq.mp hL
      exact fixed_key hf (range_ordinary hj).le hn
    · intro R hR
      obtain ⟨hj,hn,rfl⟩ := after_eq.mp hR
      exact fixed_key hf (range_ordinary hj) hn
  · intro i hi x y hx hy hb t
    have hij := range_ordinary hi
    exact hw.centers st (h.edge hf hg hi hx hy hb)
      (h.row_key st hf hg hij.le hx) (h.row_key st hf hg hij hy) t

end LocalCounts

end
end GN06.ColumnGraph.Concrete.Joint
