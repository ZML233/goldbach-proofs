import Conjectures.AntimagicGraphs.RegularGraphsComplete.Layers
import Conjectures.AntimagicGraphs.RegularGraphsComplete.BlockAssembly

namespace AntimagicResearch.Regular
open SimpleGraph Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V) (root : V)

noncomputable def topLayer : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => max (level G root u) (level G root v),fun _ _ => max_comm _ _⟩

theorem topLayer_apply (u v : V) :
    topLayer G root s(u,v) = max (level G root u) (level G root v) := rfl

theorem topLayer_lt_card (hC : G.Connected) (e : Sym2 V) :
    topLayer G root e < Fintype.card V := by
  induction e using Sym2.ind with
  | _ u v => exact max_lt (level_lt_card G root hC u) (level_lt_card G root hC v)

theorem topLayer_incident (hC : G.Connected) {e : G.edgeSet} {u : V} (h : u∈e.val) :
    level G root u ≤ topLayer G root e.val ∧ topLayer G root e.val ≤ level G root u+1 := by
  obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp h
  have he := e.prop
  rw [hv] at he
  have H := (level_adj G root hC he).2
  rw [hv,topLayer_apply]
  exact ⟨le_max_left _ _,max_le (by omega) H⟩

theorem topLayer_same (i : ℕ) {e : Sym2 V} (he : e∈(same G root i).edgeSet) :
    topLayer G root e=i := by
  induction e using Sym2.ind with
  | _ u v =>
    have h := (same_adj G root i).mp he
    simp [topLayer_apply,h.2.1,h.2.2]

theorem topLayer_cross (i : ℕ) {e : Sym2 V} (he : e∈(cross G root i).edgeSet) :
    topLayer G root e=i+1 := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases ((cross_adj G root i).mp he).2 with h|h
    · simp [topLayer_apply,h.1,h.2]
    · simp [topLayer_apply,h.1,h.2]

noncomputable def stage {t : ℕ} (hC : G.Connected) (tag : Sym2 V → Fin t) (e : G.edgeSet) :
    Fin (t*(Fintype.card V+1)) :=
  ⟨t*(Fintype.card V-topLayer G root e.val)+(tag e.val).val,by
    have ht := (tag e.val).isLt
    have hbound : t*(Fintype.card V-topLayer G root e.val) ≤ t*Fintype.card V :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [Nat.mul_succ]
    omega⟩

theorem stage_of_deeper {t : ℕ} (hC : G.Connected) (tag : Sym2 V → Fin t) {a b : G.edgeSet}
    (hlt : topLayer G root b.val < topLayer G root a.val) :
    stage G root hC tag a < stage G root hC tag b := by
  have H := topLayer_lt_card G root hC a.val
  have H' := topLayer_lt_card G root hC b.val
  have H1 : Fintype.card V-topLayer G root a.val+1 ≤ Fintype.card V-topLayer G root b.val := by omega
  have H2 := Nat.mul_le_mul_left t H1
  rw [Nat.mul_succ] at H2
  have H3 := (tag a.val).isLt
  change t*(Fintype.card V-topLayer G root a.val)+(tag a.val).val <
    t*(Fintype.card V-topLayer G root b.val)+(tag b.val).val
  omega

theorem stage_same_height {t : ℕ} (hC : G.Connected) (tag : Sym2 V → Fin t) {a b : G.edgeSet}
    (he : topLayer G root a.val=topLayer G root b.val) :
    stage G root hC tag a < stage G root hC tag b ↔ tag a.val < tag b.val := by
  change t*(Fintype.card V-topLayer G root a.val)+(tag a.val).val <
    t*(Fintype.card V-topLayer G root b.val)+(tag b.val).val ↔ (tag a.val).val < (tag b.val).val
  rw [he,Nat.add_lt_add_iff_left]

section Incident
variable [DecidableEq V] [DecidableRel G.Adj]

noncomputable def incidentEdges (v : V) : Finset G.edgeSet := by
  classical exact univ.filter (fun e => v∈e.val)

@[simp] theorem mem_incidentEdges {v : V} {e : G.edgeSet} :
    e∈incidentEdges G v ↔ v∈e.val := by classical simp [incidentEdges]

theorem incident_map (v : V) :
    (incidentEdges G v).map ⟨Subtype.val,Subtype.val_injective⟩ = G.incidenceFinset v := by
  ext a
  rw [Finset.mem_map,mem_incidenceFinset]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ⟨e.prop,(mem_incidentEdges G).mp he⟩
  · rintro ⟨h,he⟩
    exact ⟨⟨a,h⟩,(mem_incidentEdges G).mpr he,rfl⟩

theorem incident_card (v : V) : (incidentEdges G v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v,← incident_map G v,Finset.card_map]

noncomputable def fullLabelOf {n : ℕ} (owner : G.edgeSet → Fin n) (r : LocalRanks owner) :
    Sym2 V → ℕ :=
  ofRank G ((globalRank owner r).trans (finCongr G.edgeFinset_card.symm))

theorem fullLabelOf_bij {n : ℕ} (owner : G.edgeSet → Fin n) (r : LocalRanks owner) :
    Set.BijOn (fullLabelOf G owner r) G.edgeSet (Set.Icc 1 G.edgeFinset.card) :=
  ofRank_bij G _

theorem fullLabelOf_edge {n : ℕ} (owner : G.edgeSet → Fin n) (r : LocalRanks owner) (e : G.edgeSet) :
    fullLabelOf G owner r e.val = labelAt owner r e := by
  unfold fullLabelOf
  rw [ofRank_apply]
  rfl

theorem fullLabelOf_sum {n : ℕ} (owner : G.edgeSet → Fin n) (r : LocalRanks owner) (v : V) :
    (∑ e ∈ G.incidenceFinset v, fullLabelOf G owner r e) = sumAt owner r (incidentEdges G v) := by
  rw [← incident_map G v,Finset.sum_map]
  exact Finset.sum_congr rfl (fun e _ => fullLabelOf_edge G owner r e)

theorem weights_different_by_gap {t d : ℕ} (hC : G.Connected) (reg : G.IsRegularOfDegree d)
    (hd : 0<d) (tag : Sym2 V → Fin t) (r : LocalRanks (stage G root hC tag)) {u v : V}
    (hgap : level G root v+2 ≤ level G root u) :
    sumAt (stage G root hC tag) r (incidentEdges G u) <
      sumAt (stage G root hC tag) r (incidentEdges G v) := by
  refine sumAt_lt _ _ _ _ ?_ ?_ ?_
  · exact Finset.card_pos.mp (by rwa [incident_card G u,reg u])
  · rw [incident_card,incident_card,reg u,reg v]
  · intro a ha b hb
    apply stage_of_deeper
    have ha' := (topLayer_incident G root hC ((mem_incidentEdges G).mp ha)).1
    have hb' := (topLayer_incident G root hC ((mem_incidentEdges G).mp hb)).2
    omega

end Incident
end AntimagicResearch.Regular
