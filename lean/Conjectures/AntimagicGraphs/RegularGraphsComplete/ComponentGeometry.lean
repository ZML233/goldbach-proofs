import Conjectures.AntimagicGraphs.RegularGraphsComplete.Intervals

namespace AntimagicResearch.Regular
open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def edgeIncl (C : G.ConnectedComponent) : Sym2 C ↪ Sym2 V :=
  ⟨Sym2.map Subtype.val,Sym2.map.injective Subtype.val_injective⟩

theorem comp_edgeIncl {C : G.ConnectedComponent} (e : C.toSimpleGraph.edgeSet) :
    ((G.edgeSetEquivSigmaConnectedComponent.symm ⟨C,e⟩).val) = edgeIncl G C e.val := rfl

theorem comp_incidence (C : G.ConnectedComponent) [Fintype C] [DecidableEq C]
    [DecidableRel C.toSimpleGraph.Adj] (u : C) :
    (C.toSimpleGraph.incidenceFinset u).map (edgeIncl G C) = G.incidenceFinset u.val := by
  classical
  ext e
  rw [Finset.mem_map,mem_incidenceFinset]
  constructor
  · rintro ⟨f,hf,rfl⟩
    rw [mem_incidenceFinset,incidenceSet] at hf
    exact ⟨(G.edgeSetEquivSigmaConnectedComponent.symm ⟨C,⟨f,hf.1⟩⟩).prop,
      Sym2.mem_map.mpr ⟨u,hf.2,rfl⟩⟩
  · intro h
    obtain ⟨hedge,hm⟩ := h
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hm
    have hv : v ∈ C := C.mem_supp_of_adj_mem_supp u.prop hedge
    let w : C := ⟨v,hv⟩
    refine ⟨s(u,w),mem_incidenceFinset.mpr ⟨?_,Sym2.mem_mk_left _ _⟩,rfl⟩
    exact hedge

theorem comp_degree (C : G.ConnectedComponent) [Fintype C] [DecidableEq C]
    [DecidableRel C.toSimpleGraph.Adj] (u : C) :
    C.toSimpleGraph.degree u = G.degree u.val := by
  rw [← card_incidenceFinset_eq_degree,← card_incidenceFinset_eq_degree,
    ← comp_incidence G C u,Finset.card_map]

theorem comp_regular (C : G.ConnectedComponent) [Fintype C] [DecidableEq C]
    [DecidableRel C.toSimpleGraph.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) :
    C.toSimpleGraph.IsRegularOfDegree d := fun u => (comp_degree G C u).trans (h u.val)

theorem comp_sum (C : G.ConnectedComponent) [Fintype C] [DecidableEq C]
    [DecidableRel C.toSimpleGraph.Adj] (u : C) (f : Sym2 V → ℕ) :
    (∑ e ∈ G.incidenceFinset u.val, f e) =
      ∑ e ∈ C.toSimpleGraph.incidenceFinset u, f (edgeIncl G C e) := by
  rw [← comp_incidence G C u,Finset.sum_map]

end AntimagicResearch.Regular
