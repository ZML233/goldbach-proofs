import Conjectures.AntimagicGraphs.RegularGraphsComplete.CrossBlocks

namespace AntimagicResearch.Regular
open SimpleGraph Finset
namespace LayerParents

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} (P : LayerParents G root)

noncomputable def trailInc (i : ℕ) (v : V) : Finset (Sym2 V) :=
  G.incidenceFinset v ∩ P.restEdges i

noncomputable def otherInc (i : ℕ) (v : V) (hv : v ≠ root) : Finset (Sym2 V) :=
  ((G.incidenceFinset v).erase (P.selected v hv).val) \ P.restEdges i

theorem incidence_partition (i : ℕ) (v : V) (hv : v ≠ root) :
    G.incidenceFinset v = insert (P.selected v hv).val (P.trailInc i v ∪ P.otherInc i v hv) ∧
    (P.selected v hv).val ∉ P.trailInc i v ∪ P.otherInc i v hv ∧
    Disjoint (P.trailInc i v) (P.otherInc i v hv) := by
  classical
  have hz : (P.selected v hv).val ∈ G.incidenceFinset v :=
    mem_incidenceFinset.mpr ⟨(P.selected v hv).prop,Sym2.mem_mk_left _ _⟩
  have hs : (P.selected v hv).val ∉ P.restEdges i := by
    intro H
    exact (P.mem_restEdges.mp H).2 ⟨v,hv,rfl⟩
  refine ⟨?_,?_,?_⟩
  · ext e
    simp only [trailInc,otherInc,mem_insert,mem_union,mem_inter,mem_sdiff,mem_erase]
    constructor
    · intro h
      by_cases He : e=(P.selected v hv).val
      · exact Or.inl He
      · by_cases Hr : e∈P.restEdges i
        · exact Or.inr (Or.inl ⟨h,Hr⟩)
        · exact Or.inr (Or.inr ⟨⟨He,h⟩,Hr⟩)
    · rintro (rfl|(h|h))
      · exact hz
      · exact h.1
      · exact h.1.2
  · simpa [trailInc,otherInc,hs]
  · exact Finset.disjoint_left.mpr fun e h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2

theorem other_begin_earlier (hC : G.Connected) {i : ℕ} {u : V} (hu : u ≠ root)
    (hl : level G root u=i+1) {e : G.edgeSet} (he : e.val∈P.otherInc i u hu) :
    stage G root hC P.tag e < restKey (V:=V) i := by
  have he' := mem_erase.mp (mem_sdiff.mp he).1
  have hnot := (mem_sdiff.mp he).2
  have hinc : u∈e.val := (mem_incidenceFinset.mp he'.2).2
  have hsel : e ≠ P.selected u hu := fun eq => he'.1 (congrArg Subtype.val eq)
  have H := P.earlier_nonselected hC hu hinc hsel
  rw [congrArg (sigmaKey (V:=V)) hl] at H
  have hc : i+1 ≤ Fintype.card V := by rw [← hl]; exact (level_lt_card G root hC u).le
  have hne : stage G root hC P.tag e ≠ restKey (V:=V) i := by
    intro eq
    exact hnot (P.mem_restEdges.mpr ((P.stage_rest_iff hC e i hc).mp eq))
  have hn' : (stage G root hC P.tag e).val ≠ (restKey (V:=V) i).val := fun eq => hne (Fin.ext eq)
  change (stage G root hC P.tag e).val < 3*(Fintype.card V-(i+1))+2 at H
  change (stage G root hC P.tag e).val≠3*(Fintype.card V-(i+1))+1 at hn'
  change (stage G root hC P.tag e).val<3*(Fintype.card V-(i+1))+1
  omega

theorem other_end_later (hC : G.Connected) {i : ℕ} (hi : i+1 ≤ Fintype.card V)
    {v : V} (hv : v ≠ root) (hl : level G root v=i)
    {e : G.edgeSet} (he : e.val∈P.otherInc i v hv) :
    restKey (V:=V) i < stage G root hC P.tag e := by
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
      exact hnot (P.mem_restEdges.mpr ⟨hc,H⟩)
    have ht := (P.tag_two e.val).mpr hr
    change 3*(Fintype.card V-(i+1))+1 <
      3*(Fintype.card V-topLayer G root e.val)+(P.tag e.val).val
    rw [heq,ht]
    omega
  · have he0 : topLayer G root e.val=i := by omega
    change 3*(Fintype.card V-(i+1))+1 <
      3*(Fintype.card V-topLayer G root e.val)+(P.tag e.val).val
    rw [he0]
    omega

theorem label_other_begin (hC : G.Connected) {i : ℕ} {u : V} (hu : u ≠ root)
    (hl : level G root u=i+1) (r : LocalRanks (stage G root hC P.tag)) {e : Sym2 V}
    (he : e∈P.otherInc i u hu) :
    fullLabelOf G (stage G root hC P.tag) r e ≤ blockFirst (stage G root hC P.tag) (restKey (V:=V) i) := by
  let a : G.edgeSet := ⟨e,(mem_incidenceFinset.mp (Finset.mem_of_mem_erase (mem_sdiff.mp he).1)).1⟩
  have H := P.other_begin_earlier hC hu hl (e:=a) he
  change fullLabelOf G (stage G root hC P.tag) r a.val ≤ _
  rw [fullLabelOf_edge]
  exact (label_before_block _ r _ H).le

theorem label_other_end (hC : G.Connected) {i : ℕ} (hi : i+1 ≤ Fintype.card V) {v : V} (hv : v ≠ root)
    (hl : level G root v=i) (r : LocalRanks (stage G root hC P.tag)) {e : Sym2 V}
    (he : e∈P.otherInc i v hv) :
    blockLast (stage G root hC P.tag) (restKey (V:=V) i) ≤ fullLabelOf G (stage G root hC P.tag) r e := by
  let a : G.edgeSet := ⟨e,(mem_incidenceFinset.mp (Finset.mem_of_mem_erase (mem_sdiff.mp he).1)).1⟩
  have H := P.other_end_later hC hi hv hl (e:=a) he
  change _ ≤ fullLabelOf G (stage G root hC P.tag) r a.val
  rw [fullLabelOf_edge]
  exact label_after_block _ r _ H

theorem selected_label_lt (hC : G.Connected) {u v : V} (hu : u ≠ root) (hv : v ≠ root)
    (hl : level G root v < level G root u) (r : LocalRanks (stage G root hC P.tag)) :
    fullLabelOf G (stage G root hC P.tag) r (P.selected u hu).val <
      fullLabelOf G (stage G root hC P.tag) r (P.selected v hv).val := by
  rw [fullLabelOf_edge,fullLabelOf_edge]
  apply labelAt_lt
  apply stage_of_deeper
  rwa [P.selected_top,P.selected_top]

end LayerParents
end AntimagicResearch.Regular
