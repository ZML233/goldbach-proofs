import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenSetup

namespace AntimagicResearch.RegularEven.Context

open Finset SimpleGraph AntimagicResearch.Regular

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k)

/-- In the nearer non-root layer, a vertex with no other non-reserved
edge must receive a link pair. This is the leftover-link case of the
lower vertex-sum bound. -/
theorem link_nonempty_of_other_empty (hg : G.IsRegularOfDegree (2*k+2))
    {i : ℕ} {v : V} (hv : v≠root) (hl : level G root v=i)
    (hother : D.scheme.otherInc i v hv=∅) :
    (D.scheme.linkInc i v).Nonempty := by
  classical
  by_contra hbad
  have hlink : D.scheme.linkInc i v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hbad
  have hi := D.scheme.incidence_card D.proper i v hv
  simp [hlink,hother,hg v] at hi
  have htrail : (D.scheme.trailInc i v).card=2*k+1 := by omega
  have hc : (cross G root i).incidenceFinset v = D.scheme.trailInc i v := by
    ext e
    constructor
    · intro he
      have hm := mem_incidenceFinset.mp he
      have eG : e ∈ G.incidenceFinset v := mem_incidenceFinset.mpr
        ⟨Scheme.cross_to_edgeSet i hm.1,hm.2⟩
      have hneq : e ≠ (D.scheme.selected v hv).val := by
        intro h
        have h₁ := topLayer_cross G root i hm.1
        rw [h,D.scheme.selected_top,hl] at h₁
        omega
      have hp := (D.scheme.incidence_partition D.proper i v hv).1
      rw [hp,hlink,hother,union_empty,union_empty] at eG
      exact (mem_insert.mp eG).resolve_left hneq
    · intro he
      have h := mem_inter.mp he
      exact mem_incidenceFinset.mpr
        ⟨(D.scheme.mem_evenRestEdges.mp h.2).1,(mem_incidenceFinset.mp h.1).2⟩
  let x : Near G root i := ⟨v,(mem_layer G root).mpr hl⟩
  have hdeg : (leftNeighbors (layerRelation G root i) x).card=2*k+1 := by
    rw [layerRelation_left_card,← (cross G root i).card_incidenceFinset_eq_degree]
    exact congrArg Finset.card hc |>.trans htrail
  rcases (D.slices i).covers x hdeg with ⟨c,he⟩|⟨y,hy⟩
  · let a : (D.slices i).centers × Bool := (c,false)
    let e := (D.slices i).rawLink a
    have hL : e∈D.scheme.linkEdges i := (D.mem_link_iff i).mpr ⟨a,rfl⟩
    have eG : e∈G.edgeSet := Scheme.cross_to_edgeSet i ((D.slices i).rawLink_cross a)
    have hV : v∈e := by
      change v∈s(c.val.val.val,((D.slices i).endVertex a).val)
      have he' : c.val.val.val=v := congrArg Subtype.val he
      rw [he']
      exact Sym2.mem_mk_left _ _
    have hh : e∈D.scheme.linkInc i v :=
      mem_inter.mpr ⟨mem_incidenceFinset.mpr ⟨eG,hV⟩,hL⟩
    rw [hlink] at hh
    exact notMem_empty _ hh
  · have hyl : level G root y.val=i+1 := (mem_layer G root).mp y.prop
    have hy₀ : y.val≠root := by
      intro h
      rw [h,level_root] at hyl
      omega
    have hyup : D.scheme.up y.val=v :=
      (D.parent_agrees i y).trans (congrArg Subtype.val hy)
    let e := D.scheme.selected y.val hy₀
    have hV : v∈e.val := by
      change v∈s(y.val,D.scheme.up y.val)
      rw [hyup]
      exact Sym2.mem_mk_right _ _
    have hmarked : D.scheme.Marked e.val := ⟨y.val,hy₀,rfl⟩
    have hn : e.val≠(D.scheme.selected v hv).val := by
      intro he
      have H : topLayer G root e.val=i+1 := (D.scheme.selected_top y.val hy₀).trans hyl
      rw [he,D.scheme.selected_top,hl] at H
      omega
    have hR : e.val∉D.scheme.evenRestEdges i := fun h=>(D.scheme.mem_evenRestEdges.mp h).2.1 hmarked
    have hL : e.val∉D.scheme.linkEdges i := fun h=>
      D.proper.disjoint _ (D.scheme.mem_linkEdges.mp h).2 hmarked
    have hm : e.val∈D.scheme.otherInc i v hv := mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨hn,mem_incidenceFinset.mpr ⟨e.prop,hV⟩⟩,fun h=> (mem_union.mp h).elim hR hL⟩
    rw [hother] at hm
    exact notMem_empty _ hm

end AntimagicResearch.RegularEven.Context
