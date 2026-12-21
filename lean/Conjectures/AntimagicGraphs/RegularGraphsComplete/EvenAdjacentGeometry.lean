import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenCrossBlocks

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular
namespace Scheme

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} (P : Scheme G root)

noncomputable def trailInc (i : ℕ) (v : V) : Finset (Sym2 V) :=
  G.incidenceFinset v ∩ P.evenRestEdges i

noncomputable def linkInc (i : ℕ) (v : V) : Finset (Sym2 V) :=
  G.incidenceFinset v ∩ P.linkEdges i

noncomputable def otherInc (i : ℕ) (v : V) (hv : v ≠ root) : Finset (Sym2 V) :=
  ((G.incidenceFinset v).erase (P.selected v hv).val) \ (P.evenRestEdges i ∪ P.linkEdges i)

theorem incidence_partition (hp : P.Proper) (i : ℕ) (v : V) (hv : v ≠ root) :
    G.incidenceFinset v = insert (P.selected v hv).val (P.trailInc i v ∪ P.linkInc i v ∪ P.otherInc i v hv) ∧
    (P.selected v hv).val ∉ P.trailInc i v ∪ P.linkInc i v ∪ P.otherInc i v hv ∧
    Disjoint (P.trailInc i v) (P.linkInc i v) ∧
    Disjoint (P.trailInc i v ∪ P.linkInc i v) (P.otherInc i v hv) := by
  classical
  have hz : (P.selected v hv).val ∈ G.incidenceFinset v :=
    mem_incidenceFinset.mpr ⟨(P.selected v hv).prop,Sym2.mem_mk_left _ _⟩
  have hm : P.Marked (P.selected v hv).val := ⟨v,hv,rfl⟩
  have hs : (P.selected v hv).val ∉ P.evenRestEdges i :=
    fun H => (P.mem_evenRestEdges.mp H).2.1 hm
  have ht : (P.selected v hv).val ∉ P.linkEdges i :=
    fun H => hp.disjoint _ (P.mem_linkEdges.mp H).2 hm
  refine ⟨?_,?_,?_,?_⟩
  · ext e
    simp only [trailInc,linkInc,otherInc,mem_insert,mem_union,mem_inter,mem_sdiff,mem_erase]
    constructor
    · intro h
      by_cases He : e=(P.selected v hv).val
      · exact Or.inl He
      · by_cases Hr : e∈P.evenRestEdges i
        · exact Or.inr (Or.inl (Or.inl ⟨h,Hr⟩))
        · by_cases Ht : e∈P.linkEdges i
          · exact Or.inr (Or.inl (Or.inr ⟨h,Ht⟩))
          · exact Or.inr (Or.inr ⟨⟨He,h⟩,fun hl => hl.elim Hr Ht⟩)
    · rintro (rfl|((h|h)|h))
      · exact hz
      · exact h.1
      · exact h.1
      · exact h.1.2
  · simp [trailInc,linkInc,otherInc,hs,ht]
  · refine Finset.disjoint_left.mpr ?_
    intro e ha hb
    exact (P.mem_evenRestEdges.mp (mem_inter.mp ha).2).2.2
      (P.mem_linkEdges.mp (mem_inter.mp hb).2).2
  · refine Finset.disjoint_left.mpr ?_
    intro e ha hb
    exact (mem_sdiff.mp hb).2 ((mem_union.mp ha).elim
      (fun H => mem_union_left _ (mem_inter.mp H).2) (fun H => mem_union_right _ (mem_inter.mp H).2))

theorem incidence_card (hp : P.Proper) (i : ℕ) (v : V) (hv : v ≠ root) :
    G.degree v = (P.trailInc i v).card+(P.linkInc i v).card+(P.otherInc i v hv).card+1 := by
  obtain ⟨h,hs,hd1,hd2⟩ := P.incidence_partition hp i v hv
  rw [← G.card_incidenceFinset_eq_degree,h,card_insert_of_notMem hs,card_union_of_disjoint hd2,
    card_union_of_disjoint hd1]

theorem incidence_weight (hp : P.Proper) (f : Sym2 V → ℕ) (i : ℕ) (v : V) (hv : v ≠ root) :
    (∑ e∈G.incidenceFinset v, f e) = (∑ e∈P.trailInc i v,f e)+(∑ e∈P.linkInc i v,f e)+
      (∑ e∈P.otherInc i v hv,f e)+f (P.selected v hv).val := by
  obtain ⟨h,hs,hd1,hd2⟩ := P.incidence_partition hp i v hv
  rw [h,sum_insert hs,sum_union hd2,sum_union hd1,add_comm (f (P.selected v hv).val)]

theorem other_begin_earlier (hp : P.Proper) (hC : G.Connected) {i : ℕ} {u : V} (hu : u ≠ root)
    (hl : level G root u=i+1) {e : G.edgeSet} (he : e.val∈P.otherInc i u hu) :
    stage G root hC P.tag e < evenRestKey (V:=V) i := by
  have he' := mem_erase.mp (mem_sdiff.mp he).1
  have hnot := (mem_sdiff.mp he).2
  have hinc : u∈e.val := (mem_incidenceFinset.mp he'.2).2
  have hsel : e ≠ P.selected u hu := fun eq => he'.1 (congrArg Subtype.val eq)
  have H := P.earlier_nonselected hC hu hinc hsel
  rw [congrArg (sigmaKey (V:=V)) hl] at H
  have hc : i+1 ≤ Fintype.card V := by rw [← hl]; exact (level_lt_card G root hC u).le
  have hne : stage G root hC P.tag e ≠ evenRestKey (V:=V) i := by
    intro eq
    exact hnot (mem_union_left _ (P.mem_evenRestEdges.mpr ((P.stage_rest_iff hC e i hc).mp eq)))
  have hne' : stage G root hC P.tag e ≠ linkKey (V:=V) i := by
    intro eq
    exact hnot (mem_union_right _ (P.mem_linkEdges.mpr ((P.stage_link_iff hp hC e i hc).mp eq)))
  have hn' : (stage G root hC P.tag e).val ≠ (evenRestKey (V:=V) i).val := fun eq => hne (Fin.ext eq)
  have hl' : (stage G root hC P.tag e).val ≠ (linkKey (V:=V) i).val := fun eq => hne' (Fin.ext eq)
  change (stage G root hC P.tag e).val < 4*(Fintype.card V-(i+1))+3 at H
  change (stage G root hC P.tag e).val ≠ 4*(Fintype.card V-(i+1))+1 at hn'
  change (stage G root hC P.tag e).val ≠ 4*(Fintype.card V-(i+1))+2 at hl'
  change (stage G root hC P.tag e).val < 4*(Fintype.card V-(i+1))+1
  omega

theorem other_end_later (hC : G.Connected) {i : ℕ} (hi : i+1 ≤ Fintype.card V)
    {v : V} (hv : v ≠ root) (hl : level G root v=i)
    {e : G.edgeSet} (he : e.val∈P.otherInc i v hv) :
    linkKey (V:=V) i < stage G root hC P.tag e := by
  classical
  have he' := mem_erase.mp (mem_sdiff.mp he).1
  have hnot := (mem_sdiff.mp he).2
  have hinc : v∈e.val := (mem_incidenceFinset.mp he'.2).2
  have hbounds := topLayer_incident G root hC hinc
  rw [hl] at hbounds
  by_cases heq : topLayer G root e.val=i+1
  · have hc : e.val∈(cross G root i).edgeSet := by
      obtain ⟨a,hraw⟩ := Sym2.mem_iff_exists.mp hinc
      have top := topLayer_apply G root v a
      rw [← hraw,heq] at top
      rw [hl] at top
      have hl' : level G root a=i+1 := by omega
      have ha := e.prop
      rw [hraw] at ha
      change G.Adj v a at ha
      rw [hraw]
      exact (cross_adj G root i).mpr ⟨ha,Or.inl ⟨hl,hl'⟩⟩
    have hr : P.Marked e.val := by
      by_contra H
      exact hnot (mem_union_left _ (P.mem_evenRestEdges.mpr ⟨hc,H,fun HL =>
        hnot (mem_union_right _ (P.mem_linkEdges.mpr ⟨hc,HL⟩))⟩))
    have ht := (P.tag_three e.val).mpr hr
    change 4*(Fintype.card V-(i+1))+2 <
      4*(Fintype.card V-topLayer G root e.val)+(P.tag e.val).val
    rw [heq,ht]
    omega
  · have he0 : topLayer G root e.val=i := by omega
    change 4*(Fintype.card V-(i+1))+2 <
      4*(Fintype.card V-topLayer G root e.val)+(P.tag e.val).val
    rw [he0]
    omega

theorem label_other_begin (hp : P.Proper) (hC : G.Connected) {i : ℕ} {u : V} (hu : u ≠ root)
    (hl : level G root u=i+1) (r : LocalRanks (stage G root hC P.tag)) {e : Sym2 V}
    (he : e∈P.otherInc i u hu) :
    fullLabelOf G (stage G root hC P.tag) r e ≤
      edgePrefix (blockSize (stage G root hC P.tag)) (evenRestKey (V:=V) i) := by
  let a : G.edgeSet := ⟨e,(mem_incidenceFinset.mp (Finset.mem_of_mem_erase (mem_sdiff.mp he).1)).1⟩
  have H := label_before_block _ r _ (P.other_begin_earlier hp hC hu hl (e:=a) he)
  change fullLabelOf G (stage G root hC P.tag) r a.val ≤ _
  rw [fullLabelOf_edge]
  exact Nat.lt_succ_iff.mp H

theorem label_other_end (hC : G.Connected) {i : ℕ} (hi : i+1 ≤ Fintype.card V) {v : V} (hv : v ≠ root)
    (hl : level G root v=i) (r : LocalRanks (stage G root hC P.tag)) {e : Sym2 V}
    (he : e∈P.otherInc i v hv) :
    edgePrefix (blockSize (stage G root hC P.tag)) (sigmaKey (V:=V) (i+1))+1 ≤
      fullLabelOf G (stage G root hC P.tag) r e := by
  let owner := stage G root hC P.tag
  let a : G.edgeSet := ⟨e,(mem_incidenceFinset.mp (Finset.mem_of_mem_erase (mem_sdiff.mp he).1)).1⟩
  have H := prefix_sep (blockSize owner) (P.other_end_later hC hi hv hl (e:=a) he)
  rw [← P.prefix_sigma hC i] at H
  change _ ≤ fullLabelOf G (stage G root hC P.tag) r a.val
  rw [fullLabelOf_edge,labelAt,global_rank_val]
  dsimp [owner] at H
  omega

theorem selected_label_lt (hC : G.Connected) {u v : V} (hu : u ≠ root) (hv : v ≠ root)
    (hl : level G root v < level G root u) (r : LocalRanks (stage G root hC P.tag)) :
    fullLabelOf G (stage G root hC P.tag) r (P.selected u hu).val <
      fullLabelOf G (stage G root hC P.tag) r (P.selected v hv).val := by
  rw [fullLabelOf_edge,fullLabelOf_edge]
  apply labelAt_lt
  apply stage_of_deeper
  rwa [P.selected_top,P.selected_top]

end Scheme
end AntimagicResearch.RegularEven
