import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Basics

namespace LECDense
open Finset LecCross
noncomputable section
open Classical

variable {V E : Type} {g : E → Sym2 V} {S T : Finset E} {L : E → Finset ℕ} {k n : ℕ}

theorem other (hg : Loop g) {v : V} {e : E} (hv : v ∈ g e) :
    ∃ w, v ≠ w ∧ g e = s(v,w) := by
  obtain ⟨a,b,hab,he⟩ := sympair (hg e)
  rw [he,Sym2.mem_iff] at hv
  rcases hv with rfl|rfl
  · exact ⟨_,hab,he⟩
  exact ⟨_,hab.symm,he.trans Sym2.eq_swap⟩

theorem star_bound (hg : Loop g) (hs : Set.InjOn g ↑S) (v : V) :
    (Star g S v).card ≤ ((Act g S).erase v).card := by
  have hx (e : E) (he : e ∈ Star g S v) := other hg (atStar.mp he).2
  choose w hw hE using hx
  rw [← card_attach]
  apply Finset.card_le_card_of_injOn (fun a : ↥(Star g S v) => w a.val a.property)
  · intro a _
    exact mem_erase.mpr ⟨(hw _ a.property).symm,vertex.mpr ⟨_,(atStar.mp a.property).1,by
      rw [hE _ a.property];simp⟩⟩
  · intro a _ b _ he
    apply Subtype.ext
    apply hs (atStar.mp a.property).1 (atStar.mp b.property).1
    rw [hE _ a.property,hE _ b.property]
    exact congrArg (fun z => s(v,z)) he

theorem lower_order (hg : Loop g) (hr : Reg g S k) (hne : S.Nonempty) :
    k + 1 ≤ (Act g S).card := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨a,b,_,heq⟩ := sympair (hg e)
  have ha : a ∈ Act g S := vertex.mpr ⟨_,he,by simp [heq]⟩
  have hh := star_bound hg (simple hr) a
  rw [degree hr ha,card_erase_of_mem ha] at hh
  have hp := card_pos.mpr (show (Act g S).Nonempty from ⟨_,ha⟩)
  omega

theorem full_reg (hg : Loop g) (hs : Set.InjOn g ↑S) (hf : Complete g S)
    (h : (Act g S).card = n) : Reg g S (n-1) := by
  intro e he
  refine ⟨parallel_one hs he,?_⟩
  intro v hv
  have hV : v ∈ Act g S := vertex.mpr ⟨e,he,hv⟩
  have hh : ((Act g S).erase v).card = n-1 := by rw [card_erase_of_mem hV,h]
  rw [← hh]
  refine le_antisymm (star_bound hg hs _) ?_
  have hx (x : ↥((Act g S).erase v)) := hf v hV x.val (mem_erase.mp x.property).2
    (mem_erase.mp x.property).1.symm
  choose f hf' hgf using hx
  rw [← card_attach]
  apply card_le_card_of_injOn f
  · intro x _
    exact atStar.mpr ⟨hf' x,by simp [hgf]⟩
  intro x _ y _ hx
  have heq := (hgf x).symm.trans ((congrArg g hx).trans (hgf y))
  rw [Sym2.eq_iff] at heq
  exact Subtype.ext (by grind)

end
end LECDense
