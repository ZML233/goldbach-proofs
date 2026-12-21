import Conjectures.AntimagicGraphs.RegularGraphsComplete.Components
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.PathsCycles

namespace AntimagicResearch.Regular
open SimpleGraph Finset

private theorem card_two_regular {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsRegularOfDegree 2) : G.edgeFinset.card = Fintype.card V := by
  have H := G.sum_degrees_eq_twice_card_edges
  simp only [show ∀ v, G.degree v=2 from h,Finset.sum_const_nat,Finset.card_univ] at H
  omega

theorem connected_two_regular (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hreg : G.IsRegularOfDegree 2) : IsAntimagic G := by
  classical
  obtain ⟨x⟩ := hc.nonempty
  have hcys : G.IsCycles := by
    intro v _
    simpa only [G.ncard_neighborSet] using hreg v
  have hnx : (G.neighborSet x).Nonempty := by
    obtain ⟨y,hy⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hreg x]; decide)
    exact ⟨y,hy⟩
  obtain ⟨p,hp,hcover⟩ := hcys.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (ConnectedComponent.connectedComponentMk_mem (G := G) (v := x)) hnx
  have hp3 := hp.three_le_length
  have all (v : V) : v ∈ p.support := by
    apply p.mem_verts_toSubgraph.mp
    rw [hcover,ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (hc v x)
  let pw : Fin p.length → V := fun i => p.getVert i.val
  have hpw_inj : Function.Injective pw := by
    intro i j e
    exact Fin.ext (hp.getVert_injOn' (by change i.val≤p.length-1; omega)
      (by change j.val≤p.length-1; omega) e)
  have hpw_surj : Function.Surjective pw := by
    intro v
    obtain ⟨k,eh,hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (all v)
    by_cases h : k<p.length
    · exact ⟨⟨k,h⟩,eh⟩
    · have hk : k=p.length := by omega
      subst k
      exact ⟨⟨0,by omega⟩,by simpa [pw] using eh⟩
  let eg : Fin p.length ≃ V := Equiv.ofBijective pw ⟨hpw_inj,hpw_surj⟩
  have hlen : p.length = Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_congr eg
  let K := cycleGraph p.length
  obtain ⟨c⟩ : K ⊑ G :=
    (cycleGraph_isContained_iff (show 2<p.length by omega)).mpr ⟨x,p,hp,rfl⟩
  have hc_inj : Function.Injective c := c.injective
  have hcomp : Function.Surjective (eg.symm ∘ c) :=
    Finite.surjective_of_injective (eg.symm.injective.comp hc_inj)
  have hc_surj : Function.Surjective c := by
    intro v
    obtain ⟨i,hi⟩ := hcomp (eg.symm v)
    exact ⟨i,eg.symm.injective hi⟩
  let e : Fin p.length ≃ V := Equiv.ofBijective c ⟨hc_inj,hc_surj⟩
  have he : e.toEmbedding = c.toEmbedding := by ext x; rfl
  have hK : K.IsRegularOfDegree 2 := by
    intro i
    have aux : ∀ k (i : Fin k), 3≤k → (cycleGraph k).degree i=2 := by
      rintro (_|_|_|k) i hi <;> first | omega | exact cycleGraph_degree_three_le
    exact aux p.length i hp3
  have le : K.map e.toEmbedding ≤ G := by
    rw [he,map_le_iff_le_comap]
    exact fun x y h => c.toHom.map_adj h
  have hEq : K.map e.toEmbedding = G := by
    apply edgeFinset_inj.mp
    apply eq_of_subset_of_card_le (edgeFinset_mono le)
    have hM : (K.map e.toEmbedding).edgeFinset.card = K.edgeFinset.card := by
      simp only [edgeFinset,Set.toFinset_card,Set.fintypeCard_eq_ncard]
      rw [K.edgeSet_map e.toEmbedding,Set.ncard_image_of_injective _ e.toEmbedding.sym2Map.injective]
    rw [hM,card_two_regular K hK,card_two_regular G hreg,Fintype.card_fin,hlen]
  let Iso : K ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro u v
      exact (Iff.of_eq (congrArg (fun X : SimpleGraph V => X.Adj (e u) (e v)) hEq.symm)).trans
        (SimpleGraph.Iso.map e K).map_adj_iff }
  exact (isAntimagic_iso K G Iso).mp (cycle_antimagic p.length hp3)

theorem two_regular (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) : IsAntimagic G :=
  regular_of_connected V G 2 (by decide) hreg connected_two_regular

end AntimagicResearch.Regular
