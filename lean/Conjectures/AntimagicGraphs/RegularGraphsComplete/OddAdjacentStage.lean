import Conjectures.AntimagicGraphs.RegularGraphsComplete.AdjacentGeometry
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddCoverBridge

namespace AntimagicResearch.RegularOdd
open SimpleGraph Finset AntimagicResearch.Regular

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {root : V} (P : LayerParents G root)

private theorem cross_edge_subset {i : ℕ} :
    (cross G root i).edgeSet ⊆ G.edgeSet := by
  intro e h
  induction e using Sym2.ind with
  | _ x y =>
    change (cross G root i).Adj x y at h
    exact ((cross_adj G root i).mp h).1

theorem adjacent_stage_weight (hC : G.Connected) {i k : ℕ}
    (hi : 0 < i) (hg : G.IsRegularOfDegree (2*k+1))
    {u v : V} (hu : level G root u=i+1) (hv : level G root v=i)
    (C : Cover (cross G root i) (layer G root (i+1)) (↑(layer G root i) : Set V))
    (hCoverRest : trailSet C.trails = (↑(P.restEdges i) : Set (Sym2 V)))
    (hN : C.trails.Nodup) (hOpen : ∀ t ∈ C.trails, t.first≠t.last)
    (hEnd : ∀ t ∈ C.trails, ∀ w ∈ C.trails, ∀ z, t.End (cross G root i) z →
      w.End (cross G root i) z → t=w)
    (r : LocalRanks (stage G root hC P.tag))
    (hGood : ∀ t ∈ C.trails, WalkGood (↑(layer G root (i+1)) : Set V) t.p
      (fullLabelOf G (stage G root hC P.tag) r)
      (blockFirst (stage G root hC P.tag) (LayerParents.restKey (V:=V) i) +
        blockLast (stage G root hC P.tag) (LayerParents.restKey (V:=V) i))) :
    sumAt (stage G root hC P.tag) r (incidentEdges G u) <
      sumAt (stage G root hC P.tag) r (incidentEdges G v) := by
  classical
  have huv : u ≠ root := fun he => by
    have hh := (level_zero_iff G root hC u).mpr he
    omega
  have hvv : v ≠ root := fun he => by
    have hh := (level_zero_iff G root hC v).mpr he
    omega
  have hiV : i+1 ≤ Fintype.card V := by
    rw [← hu]
    exact (level_lt_card G root hC u).le
  let owner := stage G root hC P.tag
  let s := blockFirst owner (LayerParents.restKey (V:=V) i)
  let l := blockLast owner (LayerParents.restKey (V:=V) i)
  let f := fullLabelOf G owner r
  have hvis (z : V) : vis (cross G root i) z C.trails = P.trailInc i z := by
    ext e
    simp only [vis,vertexTrailEdges,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    change (e ∈ trailSet C.trails ∧ z ∈ e) ↔ e ∈ P.trailInc i z
    rw [hCoverRest]
    change (e ∈ P.restEdges i ∧ z ∈ e) ↔ e ∈ P.trailInc i z
    rw [LayerParents.trailInc,mem_inter,mem_incidenceFinset,incidenceSet]
    constructor
    · rintro ⟨he,hz⟩
      exact ⟨⟨cross_edge_subset G (P.mem_restEdges.mp he).1,hz⟩,he⟩
    · rintro ⟨⟨_,hz⟩,he⟩
      exact ⟨he,hz⟩
  have make_ledger (z : V) (hz : z≠root) :
      LocalLedger G (cross G root i) C.trails z (P.selected z hz).val (P.otherInc i z hz) := by
    obtain ⟨h₁,h₂,h₃⟩ := P.incidence_partition i z hz
    exact ⟨(hvis z).symm ▸ h₁,(hvis z).symm ▸ h₂,(hvis z).symm ▸ h₃⟩
  have hWin : Set.MapsTo f (trailSet C.trails) (Set.Icc s l) := by
    intro e he
    rw [hCoverRest] at he
    have hr := P.mem_restEdges.mp he
    let a : G.edgeSet := ⟨e,cross_edge_subset G hr.1⟩
    have ha : owner a = LayerParents.restKey (V:=V) i :=
      (P.stage_rest_iff hC a i hiV).mpr hr
    have H := range_label owner r a
    rw [ha] at H
    change fullLabelOf G owner r a.val ∈ Set.Icc s l
    rw [fullLabelOf_edge]
    exact H
  have hh := adjacent_weight G (cross G root i) C hN hOpen hEnd f s l k
    (block_nonempty_range owner _) hWin hGood
    ((mem_layer G root).mpr hu)
    (fun he => by have h := (mem_layer G root).mp he; omega)
    (hg u) (hg v) (make_ledger u huv) (make_ledger v hvv)
    (fun _ he => P.label_other_begin hC huv hu r he)
    (fun _ he => P.label_other_end hC hiV hvv hv r he)
    (P.selected_label_lt hC huv hvv (by omega) r)
  exact (fullLabelOf_sum G owner r u) ▸ (fullLabelOf_sum G owner r v) ▸ hh

end AntimagicResearch.RegularOdd
