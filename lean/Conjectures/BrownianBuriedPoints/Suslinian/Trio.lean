import Conjectures.BrownianBuriedPoints.Suslinian.Ports

-- SPDX-License-Identifier: Apache-2.0
-- Assemble three disjoint rows for the planar obstruction of MarkedClosure.
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open ExcursionsBrownianBase FrozenTargets SupportAux MarkedClosureAux MarkedClosureAux.Panel
open MarkedClosureAux.Triple
noncomputable section

variable {A B C D E F' L M N : Set ℂ} {x p q : ℂ}

lemma separate_three {T : Idx → Set ℂ}
    (hs : ∀ i, Disjoint (T i) (closure C))
    (hd : ∀ i j, i ≠ j → Disjoint (T i) (closure (T j))) :
    ∃ O : Idx → Set ℂ, (∀ i, IsOpen (O i)) ∧ (∀ i, T i ⊆ O i) ∧
      (∀ i, Disjoint (O i) (closure C)) ∧ ∀ i j, i ≠ j → Disjoint (O i) (O j) := by
  have h (i j) : ∃ U V, IsOpen U ∧ IsOpen V ∧ T i ⊆ U ∧ T j ⊆ V ∧
      (i ≠ j → Disjoint U V) := by
    by_cases e : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun h => (h e).elim⟩
    have hn := separatedNhds_iff_disjoint.mpr
      (completely_normal (hd j i (Ne.symm e)).symm (hd i j e))
    obtain ⟨U,V,hu,hv,hi,hj,h'⟩ := hn
    exact ⟨U,V,hu,hv,hi,hj,fun _ => h'⟩
  choose U V hu hv hi hj hd' using h
  let O (i : Idx) := (closure C)ᶜ ∩ ⋂ j, U i j ∩ V j i
  refine ⟨O,fun i => isClosed_closure.isOpen_compl.inter
    (isOpen_iInter_of_finite fun j => (hu i j).inter (hv j i)),?_,?_,?_⟩
  · exact fun i _ hz => ⟨disjoint_left.mp (hs i) hz,
      mem_iInter.mpr fun j => ⟨hi i j hz,hj j i hz⟩⟩
  · exact fun _ => disjoint_left.mpr fun _ hz => hz.1
  · intro i j hne
    exact disjoint_left.mpr fun _ hz hz' => disjoint_left.mp (hd' i j hne)
      (mem_iInter.mp hz.2 j).1 (mem_iInter.mp hz'.2 i).2

lemma form_row {G H J : Set ℂ}
    (h0 : Arm x N D G) (h1 : Arm x N E H) (h2 : Arm x N F' J)
    (h01 : Disjoint G E) (h02 : Disjoint G F') (h10 : Disjoint H D)
    (h12 : Disjoint H F') (h20 : Disjoint J D) (h21 : Disjoint J E) :
    ∃ R : Row ![D,E,F'], R.body ⊆ N := by
  let K : Idx → Set ℂ := ![G,H,J]
  have hh (i : Idx) : Arm x N (![D,E,F'] i) (K i) := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hc : ∀ i j : Idx, i ≠ j → Disjoint (K i) (![D,E,F'] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact h10
    · exact (hij rfl).elim
    · exact h12
    · exact h20
    · exact h21
    · exact (hij rfl).elim
  exact ⟨⟨x,K,fun i => (hh i).1,fun i => (hh i).2.1,fun i => (hh i).2.2.1,
    fun i => (hh i).2.2.2.2,hc⟩,iUnion_subset fun i => (hh i).2.2.2.1⟩

lemma no_rows {T : Idx → Set ℂ}
    (hd : IsCompact D) (he : IsCompact E) (hf : IsCompact F')
    (hd' : IsPreconnected D) (he' : IsPreconnected E) (hf' : IsPreconnected F')
    (hde : Disjoint D E) (hdf : Disjoint D F') (hef : Disjoint E F')
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hr : ∀ i, ∃ R : Row ![D,E,F'], R.body ⊆ T i) : False := by
  choose R hR using hr
  refine Row.impossible R ?_ ?_ ?_ (fun i j h => (hT i j h).mono (hR i) (hR j))
  · intro i
    fin_cases i
    · exact hd
    · exact he
    · exact hf
  · intro i
    fin_cases i
    · exact hd'
    · exact he'
    · exact hf'
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hde
    · exact hdf
    · exact hde.symm
    · exact (hij rfl).elim
    · exact hef
    · exact hdf.symm
    · exact hef.symm
    · exact (hij rfl).elim

lemma start_arm (hx : x ∈ L) (hl : IsPreconnected L) (hm : (L ∩ D).Nonempty)
    (hn : IsOpen N) (hs : L ⊆ N) : ∃ G, Arm x N D G := by
  obtain ⟨y,hy,hy'⟩ := hm
  obtain ⟨G,hk,hp,hx',hs',hyG⟩ :=
    component_links hn _ (hl.subset_connectedComponentIn hx hs hy)
  exact ⟨G,hk,hp,hx',hs',y,hyG,hy'⟩

/-- First draw the three arms reaching the distant target. The disk about
the outer mark can now avoid all three arms. The inner mark is still free
after the next three arms have been drawn. -/
lemma obstruction {T : Idx → Set ℂ}
    (ha : IsCompact A) (hb : IsCompact B) (hd : IsCompact D) (hd' : IsPreconnected D)
    (hab : A ⊆ B) (hbd : Disjoint B D)
    (hq : q ∈ closure C ∩ A) (hp : p ∈ closure C ∩ B) (hpa : p ∉ A)
    (ht : ∀ i, IsPreconnected (T i))
    (hct : ∀ i, Disjoint (T i) (closure C))
    (htr : ∀ i j, i ≠ j → Disjoint (T i) (closure (T j)))
    (hr : ∀ i, Reaches A B q p D (T i)) : False := by
  obtain ⟨O,ho,hsub,hm,hsep⟩ := separate_three hct htr
  choose z hz hq' hp' using fun i => (hr i).2
  choose G hG using fun i => start_arm (hz i).1 (ht i) (hr i).1 (ho i) (hsub i)
  have hf (i) : Disjoint (G i) (closure C) := (hm i).mono_left (hG i).2.2.2.1
  have hfg := disjoint_iUnion_left.mpr hf
  have hg := isCompact_iUnion fun i => (hG i).1
  have hp'out : p ∉ (D ∪ A) ∪ ⋃ i, G i := fun h => h.elim
    (fun e => e.elim (disjoint_left.mp hbd hp.2) hpa)
    (fun e => disjoint_left.mp hfg e hp.1)
  obtain ⟨r,hr',hrG⟩ := far hp'out (((hd.union ha).union hg).isClosed)
  let E := closedBall p r
  have he : IsCompact E := isCompact_closedBall _ _
  obtain ⟨hE,hEG⟩ := disjoint_union_right.mp hrG
  obtain ⟨hED,hEA⟩ := disjoint_union_right.mp hE
  have hobs (i) : T i ∩ B ⊆ O i \ D :=
    fun _ h => ⟨hsub i h.1,disjoint_left.mp hbd h.2⟩
  choose H hH using fun i => (hp' i).arm ⟨(hz i).1,hab (hz i).2⟩ hb
    ((ho i).sdiff hd.isClosed) (hobs i) hr'
  have hfh (i) : Disjoint (H i) (closure C) :=
    (hm i).mono_left ((hH i).2.2.2.1.trans sdiff_subset)
  have hh := isCompact_iUnion fun i => (hH i).1
  have hq'out : q ∉ (D ∪ E) ∪ ((⋃ i, G i) ∪ (⋃ i, H i)) := fun h =>
    h.elim (fun e => e.elim (disjoint_left.mp hbd (hab hq.2))
      (disjoint_left.mp hEA.symm hq.2))
      (fun e => disjoint_left.mp (disjoint_union_left.mpr
        ⟨hfg,disjoint_iUnion_left.mpr hfh⟩) e hq.1)
  obtain ⟨s,hs,hsG⟩ := far hq'out (((hd.union he).union (hg.union hh)).isClosed)
  obtain ⟨hF,hFG⟩ := disjoint_union_right.mp hsG
  obtain ⟨hFD,hFE⟩ := disjoint_union_right.mp hF
  obtain ⟨hFG',hFH⟩ := disjoint_union_right.mp hFG
  refine no_rows hd he (isCompact_closedBall q s) hd'
    (convex_closedBall _ _).isPreconnected (convex_closedBall _ _).isPreconnected
    hED.symm hFD.symm hFE.symm hsep ?_
  intro i
  have hs' : T i ∩ A ⊆ O i \ (D ∪ E) := fun _ h => ⟨hsub i h.1,fun e =>
    e.elim (disjoint_left.mp hbd (hab h.2)) (disjoint_left.mp hEA.symm h.2)⟩
  obtain ⟨J,hj,hjp,hzJ,hJs,hJ⟩ :=
    (hq' i).arm (hz i) ha ((ho i).sdiff (hd.union he).isClosed) hs' hs
  obtain ⟨hhk,hhp,hzh,hHs,hH'⟩ := hH i
  exact form_row (hG i) ⟨hhk,hhp,hzh,hHs.trans sdiff_subset,hH'⟩
    ⟨hj,hjp,hzJ,hJs.trans sdiff_subset,hJ⟩
    (disjoint_iUnion_right.mp hEG i).symm (disjoint_iUnion_right.mp hFG' i).symm
    (disjoint_left.mpr fun _ h => (hHs h).2) (disjoint_iUnion_right.mp hFH i).symm
    (disjoint_left.mpr fun _ h e => (hJs h).2 (Or.inl e))
    (disjoint_left.mpr fun _ h e => (hJs h).2 (Or.inr e))

end
end Conjectures.BrownianBuriedPoints.SuslinianAux
