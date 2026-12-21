import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Basics

namespace LECDense
open Finset LecCross
noncomputable section
open Classical

variable {V E : Type} {g : E → Sym2 V} {S T : Finset E} {L : E → Finset ℕ} {k n : ℕ}

def Apart (g : E → Sym2 V) (A B : Finset E) :=
  ∀ e ∈ A, ∀ f ∈ B, ∀ x ∈ g e, x ∉ g f

theorem split_cut {W : Finset V} (hs : W ⊆ Act g S) (hn : W.Nonempty)
    (hne : W ≠ Act g S) (hc : ¬ (Cut g S W).Nonempty) :
    ∃ A B : Finset E, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = S ∧ Apart g A B := by
  let A := S.filter fun e => ∃ x ∈ W, x ∈ g e
  have hA {e : E} (he : e ∈ A) {v : V} (hv : v ∈ g e) : v ∈ W := by
    by_contra h
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact hc ⟨e,mem_filter.mpr ⟨he,hx,v,h,hv⟩⟩
  refine ⟨A,S \ A,?_,?_,union_sdiff_of_subset (filter_subset _ _),?_⟩
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨e,he,hve⟩ := vertex.mp (hs hv)
    exact ⟨e,mem_filter.mpr ⟨he,v,hv,hve⟩⟩
  · obtain ⟨v,hv,hw⟩ := exists_of_ssubset (show W ⊂ Act g S from ⟨hs,fun h => hne (Subset.antisymm hs h)⟩)
    obtain ⟨e,he,hve⟩ := vertex.mp hv
    exact ⟨e,mem_sdiff.mpr ⟨he,fun h => hw (hA h hve)⟩⟩
  intro e he f hf x hx hx'
  obtain ⟨hf,hnf⟩ := mem_sdiff.mp hf
  exact hnf (mem_filter.mpr ⟨hf,x,hA he hx,hx'⟩)

variable {A B : Finset E}

theorem Apart.swap (h : Apart g A B) : Apart g B A :=
  fun e he f hf x hx hx' => h f hf e he x hx' hx

theorem Apart.reg (h : Apart g A B) (hr : Reg g (A ∪ B) k) : Reg g A k := by
  intro e he
  refine ⟨parallel_one ((simple hr).mono (coe_subset.mpr subset_union_left)) he,?_⟩
  intro v hv
  have hstar : Star g A v = Star g (A ∪ B) v := by
    ext f
    rw [atStar,atStar,mem_union]
    exact ⟨fun p => ⟨Or.inl p.1,p.2⟩,fun p => ⟨p.1.resolve_right
      (fun hf => h e he f hf v hv p.2),p.2⟩⟩
  rw [hstar]
  exact (hr e (mem_union_left _ he)).2 v hv

theorem Plain.sub (hp : Plain g S k) (ht : T ⊆ S) : Plain g T k := by
  obtain ⟨c,hc,h⟩ := hp
  exact ⟨c,fun e he f hf => hc e (ht he) f (ht hf), (card_le_card (image_mono c ht)).trans h⟩

theorem Apart.merge (h : Apart g A B) (ha : Sol g A L) (hb : Sol g B L) : Sol g (A ∪ B) L := by
  obtain ⟨c,hc,hL⟩ := ha
  obtain ⟨d,hd,hR⟩ := hb
  refine ⟨fun e => if e ∈ A then c e else d e,?_,?_⟩
  · rintro e he f hf ⟨hne,v,hv,hw⟩
    rw [mem_union] at he hf
    dsimp only
    split <;> split
    · next ha hb => exact hc e ha f hb ⟨hne,v,hv,hw⟩
    · next ha hb => exact (h e ha f (hf.resolve_left hb) v hv hw).elim
    · next ha hb => exact (h f hb e (he.resolve_left ha) v hw hv).elim
    · next ha hb => exact hd e (he.resolve_left ha) f (hf.resolve_left hb) ⟨hne,v,hv,hw⟩
  · intro e he
    dsimp only
    split
    · next h => exact hL e h
    · next h => exact hR e ((mem_union.mp he).resolve_left h)

theorem Apart.strict (hg : Loop g) (h : Apart g A B) (hb : B.Nonempty) : A ⊂ A ∪ B := by
  obtain ⟨e,he⟩ := hb
  obtain ⟨a,b,_,heq⟩ := sympair (hg e)
  have ha : a ∈ g e := by simp [heq]
  exact ⟨subset_union_left,fun hsub => h e (hsub (mem_union_right A he)) e he a ha ha⟩

theorem by_components (hg : Loop g)
    (h : ∀ A, Conn g A → Reg g A k → Plain g A k → Exact A k L → Sol g A L)
    (hr : Reg g S k) (hc : Plain g S k) (hL : Exact S k L) : Sol g S L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · subst S
      exact ⟨fun _ => 0,by simp [Proper],by simp⟩
    by_cases hconn : Conn g S
    · exact h S hconn hr hc hL
    unfold Conn at hconn
    have hncon := not_and.mp hconn hs
    push Not at hncon
    obtain ⟨W,hw,hne,hn,hcut⟩ := hncon
    obtain ⟨A,B,ha,hb,rfl,hab⟩ := split_cut hw hne hn (by simp [hcut])
    apply hab.merge
    · exact ih A (hab.strict hg hb) (hab.reg hr) (hc.sub subset_union_left)
        (fun _ he => hL _ (mem_union_left _ he))
    · have hb' := hab.swap.reg (show Reg g (B ∪ A) k by rw [union_comm];exact hr)
      have hs' := hab.swap.strict hg ha
      rw [union_comm] at hs'
      exact ih B hs' hb' (hc.sub subset_union_right) (fun _ he => hL _ (mem_union_right _ he))

end
end LECDense
