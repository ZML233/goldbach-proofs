import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenRestTransfer
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EulerStart

namespace AntimagicResearch.RegularEven.Context

open Finset SimpleGraph AntimagicResearch.Regular AntimagicResearch.RegularEuler

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k)

/-- A nontrivial even residual component has a fully typed Eulerian
circuit based at the correct kind of starting vertex for the even trail
labeling. A bad component starts in the far layer; a nonbad one starts
at a low-degree vertex or at an unlinked far vertex. -/
theorem exists_classified_closed_circuit (hg : G.IsRegularOfDegree (2*k+2))
    (hC : G.Connected) (i : ℕ) (C : (D.restGraph i).ConnectedComponent)
    (even : ∀ v : C, Even (D.restDegree i v.val))
    (positive : ∃ v : C, 0 < D.restDegree i v.val) :
    ∃ (u : C) (p : C.toSimpleGraph.Walk u u), p.IsEulerian ∧
      ((∃ v : Far G root i, v.val=u.val ∧ (D.slices i).links.Bad (D.slices i).sigma k v) ∨
      ((∀ v : Far G root i, v.val∈C.supp → ¬ (D.slices i).links.Bad (D.slices i).sigma k v) ∧
        (D.restDegree i u.val<2*k ∨ ∃ v : Far G root i,
          v.val=u.val ∧ ¬(D.slices i).links.Used v))) := by
  classical
  let H := D.restGraph i
  let _ : DecidableRel H.Adj := Classical.decRel _
  let _ : Fintype C := Fintype.ofFinite _
  let _ : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  have ev (u : C) : Even (C.toSimpleGraph.degree u) := by
    have hCard : D.restDegree i u.val=H.degree u.val := by
      change (H.neighborSet u.val).ncard=H.degree u.val
      exact H.ncard_neighborSet u.val
    rw [comp_degree H C u,←hCard]
    exact even u
  have getEuler (u : C) : ∃ p : C.toSimpleGraph.Walk u u,p.IsEulerian :=
    exists_eulerian C.toSimpleGraph C.connected_toSimpleGraph.preconnected u u
      (fun v=>⟨fun _ h=>(h rfl).elim,fun _=>ev v⟩)
  by_cases hbad : ∃ u : Far G root i, u.val∈C.supp ∧ (D.slices i).links.Bad (D.slices i).sigma k u
  · obtain ⟨u,hu,h⟩ := hbad
    let w : C := ⟨u.val,hu⟩
    obtain ⟨p,hp⟩ := getEuler w
    exact ⟨w,p,hp,Or.inl ⟨u,rfl,h⟩⟩
  · push Not at hbad
    have right_in : ∃ u : Far G root i,u.val∈C.supp := by
      obtain ⟨x,hx⟩ := positive
      have hh : 0 < H.degree x.val := by
        change 0 < (H.neighborSet x.val).ncard at hx
        rwa [SimpleGraph.ncard_neighborSet] at hx
      obtain ⟨y,hy⟩ := (H.degree_pos_iff_exists_adj x.val).mp hh
      have hyC : y∈C.supp := C.mem_supp_of_adj_mem_supp x.prop hy
      have hEdge : s(x.val,y)∈D.scheme.evenRestEdges i :=
        (D.restAdj_iff i x.val y).mp hy
      have hcross := (D.scheme.mem_evenRestEdges.mp hEdge).1
      rcases ((cross_adj G root i).mp hcross).2 with ⟨_,h⟩|⟨_,h⟩
      · exact ⟨⟨y,(mem_layer G root).mpr h⟩,hyC⟩
      · exact ⟨⟨x.val,(mem_layer G root).mpr h⟩,x.prop⟩
    obtain ⟨v,hv⟩ := right_in
    have evR (z : V) (h : (D.restGraph i).Reachable v.val z) :
        Even (D.restDegree i z) := by
      have hz : z∈C.supp := by
        change H.connectedComponentMk z=C
        have hve : H.connectedComponentMk v.val=C := hv
        exact (ConnectedComponent.eq.mpr h).symm.trans hve
      exact even ⟨z,hz⟩
    obtain ⟨u,hu,huStart⟩ := D.rest_closed_start hg hC i v (hbad v hv) evR
    have huC : u∈C.supp := by
      change H.connectedComponentMk u=C
      have hve : H.connectedComponentMk v.val=C := hv
      exact (ConnectedComponent.eq.mpr hu).symm.trans hve
    let w : C := ⟨u,huC⟩
    obtain ⟨p,hp⟩ := getEuler w
    refine ⟨w,p,hp,Or.inr ⟨hbad,?_⟩⟩
    rcases huStart with h|⟨z,hz,hnot⟩
    · exact Or.inl h
    · exact Or.inr ⟨z,hz.symm,hnot⟩

end AntimagicResearch.RegularEven.Context
