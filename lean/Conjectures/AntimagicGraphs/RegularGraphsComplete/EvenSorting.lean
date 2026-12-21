import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenStages

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular
namespace Scheme

variable {V : Type} [Fintype V] {G : SimpleGraph V} {root : V}
variable [DecidableEq V] [DecidableRel G.Adj] (P : Scheme G root)

theorem root_incident_stage (hC : G.Connected) {e : G.edgeSet} (hin : root∈e.val) :
    stage G root hC P.tag e = sigmaKey (V:=V) 1 := by
  obtain ⟨v,he⟩ := Sym2.mem_iff_exists.mp hin
  have hadj : G.Adj root v := by
    have h := e.prop
    rw [he] at h
    exact h
  have lv : level G root v=1 := G.dist_eq_one_iff_adj.mpr hadj
  have hu := (P.parents.steps v hadj.ne.symm).2
  change level G root (P.up v)+1=level G root v at hu
  have hu0 : P.up v=root := (level_zero_iff G root hC _).mp (by omega)
  have hEq : e=P.selected v hadj.ne.symm := by
    apply Subtype.ext
    change e.val=s(v,P.up v)
    rw [he,hu0,Sym2.eq_swap]
  rw [hEq,P.selected_stage,lv]

theorem first_layer_lt_root (hC : G.Connected) {d : ℕ} (hd : 2 ≤ d)
    (hg : G.IsRegularOfDegree d) (r : LocalRanks (stage G root hC P.tag))
    {v : V} (hl : level G root v=1) :
    sumAt (stage G root hC P.tag) r (incidentEdges G v) <
      sumAt (stage G root hC P.tag) r (incidentEdges G root) := by
  have hv : v ≠ root := by intro E; rw [E,level_root] at hl; omega
  let a := P.selected v hv
  have hu := (P.parents.steps v hv).2
  change level G root (P.up v)+1=level G root v at hu
  have hu0 : P.up v=root := (level_zero_iff G root hC _).mp (by omega)
  have hx : a ∈ incidentEdges G root := (mem_incidentEdges G).mpr (by
    change root∈s(v,P.up v)
    rw [hu0]
    exact Sym2.mem_mk_right _ _)
  have hv' : a∈incidentEdges G v := (mem_incidentEdges G).mpr (Sym2.mem_mk_left _ _)
  have ht := sumAt_lt (stage G root hC P.tag) r
    ((incidentEdges G v).erase a) ((incidentEdges G root).erase a)
    (Finset.card_pos.mp (by rw [card_erase_of_mem hv',incident_card,hg]; omega))
    (by rw [card_erase_of_mem hv',card_erase_of_mem hx,incident_card,incident_card,hg,hg])
    (by
      intro e he f hf
      have hx' := (mem_incidentEdges G).mp (Finset.mem_of_mem_erase hf)
      rw [P.root_incident_stage hC hx']
      have hh := P.earlier_nonselected hC hv
        ((mem_incidentEdges G).mp (Finset.mem_of_mem_erase he)) (Finset.ne_of_mem_erase he)
      exact (congrArg (sigmaKey (V:=V)) hl) ▸ hh)
  have H1 := Finset.sum_erase_add (incidentEdges G v) (labelAt (stage G root hC P.tag) r) hv'
  have H2 := Finset.sum_erase_add (incidentEdges G root) (labelAt (stage G root hC P.tag) r) hx
  change sumAt _ r _ + labelAt _ r a = sumAt _ r _ at H1 H2
  omega

theorem incident_stage_le (hC : G.Connected) {v : V} (hv : v ≠ root) {e : G.edgeSet}
    (hin : e∈incidentEdges G v) :
    stage G root hC P.tag e ≤ sigmaKey (V:=V) (level G root v) := by
  by_cases he : e=P.selected v hv
  · rw [he,P.selected_stage]
  · exact (P.earlier_nonselected hC hv ((mem_incidentEdges G).mp hin) he).le

theorem tune_layer (hC : G.Connected) (i : ℕ) (hi : 0 < i) (hiv : i ≤ Fintype.card V)
    (r : LocalRanks (stage G root hC P.tag)) :
    ∃ c : Fiber (stage G root hC P.tag) (sigmaKey (V:=V) i) ≃
        Fin (blockSize (stage G root hC P.tag) (sigmaKey (V:=V) i)),
      Function.Injective (fun v : layer G root i =>
        sumAt (stage G root hC P.tag) (Function.update r (sigmaKey (V:=V) i) c) (incidentEdges G v.val)) := by
  let hv (v : layer G root i) : v.val ≠ root := by
    have H := (mem_layer G root).mp v.prop
    intro h
    rw [h,level_root] at H
    omega
  let σ := P.layerEquiv hC i hi hiv
  have hσ (v : layer G root i) : (σ v).val = P.selected v.val (hv v) := rfl
  refine tune_bucket (stage G root hC P.tag) _ (fun v : layer G root i => incidentEdges G v.val)
    σ ?_ ?_ r
  · intro v
    rw [hσ]
    exact (mem_incidentEdges G).mpr (Sym2.mem_mk_left _ _)
  · intro v e he
    rw [hσ] at he
    have hin := (mem_incidentEdges G).mp (Finset.mem_of_mem_erase he)
    have H := P.earlier_nonselected hC (hv v) hin (Finset.ne_of_mem_erase he)
    rw [(mem_layer G root).mp v.prop] at H
    exact H

theorem sigmaKey_injective (i j : ℕ) (hi : i ≤ Fintype.card V) (hj : j ≤ Fintype.card V)
    (h : sigmaKey (V:=V) i=sigmaKey (V:=V) j) : i=j := by
  have h' := congrArg Fin.val h
  change 4*(Fintype.card V-i)+3 = 4*(Fintype.card V-j)+3 at h'
  omega

theorem exists_sorted_layers (hC : G.Connected) (base : LocalRanks (stage G root hC P.tag)) :
    ∃ r : LocalRanks (stage G root hC P.tag),
      (∀ k, (∀ i, 0 < i → i ≤ Fintype.card V → sigmaKey (V:=V) i ≠ k) → r k=base k) ∧
      (∀ i, 0 < i → i ≤ Fintype.card V → Function.Injective (fun v : layer G root i =>
        sumAt (stage G root hC P.tag) r (incidentEdges G v.val))) := by
  classical
  let owner := stage G root hC P.tag
  let Q (k : Fin (4*(Fintype.card V+1))) (r : LocalRanks owner) :=
    ((∀ i, 0 < i → i ≤ Fintype.card V → sigmaKey (V:=V) i ≠ k) → r k=base k) ∧
    ∀ i, 0 < i → i ≤ Fintype.card V → sigmaKey (V:=V) i=k →
      Function.Injective (fun v : layer G root i => sumAt owner r (incidentEdges G v.val))
  letI (k : Fin (4*(Fintype.card V+1))) :
      Nonempty (Fiber owner k ≃ Fin (blockSize owner k)) := ⟨base k⟩
  have causal (k : Fin (4*(Fintype.card V+1))) (f g : LocalRanks owner)
      (agree : ∀ j, j ≤ k → f j=g j) : Q k f ↔ Q k g := by
    have same (i : ℕ) (hi : 0 < i) (he : sigmaKey (V:=V) i=k) (v : layer G root i) :
        sumAt owner f (incidentEdges G v.val) = sumAt owner g (incidentEdges G v.val) := by
      apply sumAt_same owner
      intro e hin
      have hLv := (mem_layer G root).mp v.prop
      have hv : v.val ≠ root := by intro H; rw [H,level_root] at hLv; omega
      have H := P.incident_stage_le hC hv hin
      rw [hLv,he] at H
      exact agree _ H
    constructor
    · intro hf
      refine ⟨fun hn => (agree k le_rfl).symm.trans (hf.1 hn),?_⟩
      intro i hi hiv he v w H
      apply hf.2 i hi hiv he
      change sumAt owner f (incidentEdges G v.val) = sumAt owner f (incidentEdges G w.val)
      rw [same i hi he v,same i hi he w]
      exact H
    · intro hg
      refine ⟨fun hn => (agree k le_rfl).trans (hg.1 hn),?_⟩
      intro i hi hiv he v w H
      apply hg.2 i hi hiv he
      change sumAt owner g (incidentEdges G v.val) = sumAt owner g (incidentEdges G w.val)
      rw [← same i hi he v,← same i hi he w]
      exact H
  have can (k : Fin (4*(Fintype.card V+1))) (f : LocalRanks owner) :
      ∃ c, Q k (Function.update f k c) := by
    by_cases ex : ∃ i, 0 < i ∧ i ≤ Fintype.card V ∧ sigmaKey (V:=V) i=k
    · obtain ⟨i,hi,hiv,rfl⟩ := ex
      obtain ⟨c,hc⟩ := P.tune_layer hC i hi hiv f
      refine ⟨c,fun hn => (hn i hi hiv rfl).elim,?_⟩
      intro j hj hjv he
      have E := sigmaKey_injective j i hjv hiv he
      subst j
      exact hc
    · refine ⟨base k,fun _ => Function.update_self _ _ _,?_⟩
      exact fun i hi hiv he => (ex ⟨i,hi,hiv,he⟩).elim
  obtain ⟨r,hr⟩ := choose_by_blocks Q causal can
  exact ⟨r,fun k => (hr k).1,fun i hi hiv => (hr (sigmaKey (V:=V) i)).2 i hi hiv rfl⟩

theorem isAntimagic_of_layers (hC : G.Connected) {d : ℕ} (hd : 2 ≤ d) (hg : G.IsRegularOfDegree d)
    (r : LocalRanks (stage G root hC P.tag))
    (sameOrder : ∀ i, 0 < i → i ≤ Fintype.card V → Function.Injective (fun v : layer G root i =>
      sumAt (stage G root hC P.tag) r (incidentEdges G v.val)))
    (adjOrder : ∀ u v, level G root u = level G root v+1 → 0 < level G root v →
      sumAt (stage G root hC P.tag) r (incidentEdges G u) <
      sumAt (stage G root hC P.tag) r (incidentEdges G v)) : IsAntimagic G := by
  let owner := stage G root hC P.tag
  refine ⟨fullLabelOf G owner r,fullLabelOf_bij G owner r,?_⟩
  intro u v hv
  change (∑ e∈G.incidenceFinset u, fullLabelOf G owner r e) =
    (∑ e∈G.incidenceFinset v, fullLabelOf G owner r e) at hv
  rw [fullLabelOf_sum,fullLabelOf_sum] at hv
  have order (a b : V) (H : level G root b < level G root a) :
      sumAt owner r (incidentEdges G a) < sumAt owner r (incidentEdges G b) := by
    by_cases h : level G root b+2 ≤ level G root a
    · exact weights_different_by_gap G root hC hg (by omega) P.tag r h
    have hh : level G root a=level G root b+1 := by omega
    by_cases h0 : level G root b=0
    · have H0 := (level_zero_iff G root hC b).mp h0
      rw [H0]
      exact P.first_layer_lt_root hC hd hg r (by omega)
    · exact adjOrder a b hh (by omega)
  rcases lt_trichotomy (level G root u) (level G root v) with h|h|h
  · exact ((order v u h).not_ge hv.le).elim
  · by_cases h0 : level G root u=0
    · exact ((level_zero_iff G root hC u).mp h0).trans
        ((level_zero_iff G root hC v).mp (h.symm.trans h0)).symm
    · let i := level G root u
      let a : layer G root i := ⟨u,(mem_layer G root).mpr rfl⟩
      let b : layer G root i := ⟨v,(mem_layer G root).mpr h.symm⟩
      have he : a=b := sameOrder i (by dsimp [i]; omega)
        (level_lt_card G root hC u).le hv
      exact congrArg Subtype.val he
  · exact ((order u v h).ne hv).elim

end Scheme
end AntimagicResearch.RegularEven
