import Conjectures.BrownianBuriedPoints.Clock.Witness

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

variable {α : Type*} [MeasurableSpace α] {F₀ : α → Ω} {Y Z : α → ℂ}
  {c d : α → Curve} {n : ℕ}

lemma cx {β : Type*} [TopologicalSpace β] {g : β → Curve} {t : β → ℝ}
    (hg : Continuous g) (ht : Continuous t) : Continuous fun p => g p (t p) :=
  continuous_eval.comp (hg.prodMk ht)

lemma ex_mem (hf : Measurable F₀) (hy : Measurable Y) (a b : ℝ) :
    MeasurableSet {p | Y p ∈ exterior (F₀ p) a b} :=
  (segment_closed (α := Ω × ℂ) continuous_fst continuous_snd
    (compact_rest a b)).measurableSet.preimage (hf.prodMk hy)

lemma curve_sub (hf : Measurable F₀) (hc : Measurable c) (a b : ℝ) :
    MeasurableSet {p | MapsTo (c p) I_unit (exterior (F₀ p) a b)} := by
  have h : IsClosed {p : Ω × Curve | MapsTo p.2 I_unit (exterior p.1 a b)} := by
    simp only [MapsTo,ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      segment_closed continuous_fst (cx continuous_snd continuous_const) (compact_rest a b)
  exact h.measurableSet.preimage (hf.prodMk hc)

lemma collide {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hc : Measurable c) (hd : Measurable d) :
    MeasurableSet {p | ∃ u ∈ K, c p u.1 = d p u.2} := by
  have h : IsClosed {p : Curve × Curve | ∃ u ∈ K, p.1 u.1 = p.2 u.2} := by
    apply exists_closed hk
    exact isClosed_eq (cx (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))
      (cx (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd))
  exact h.measurableSet.preimage (hc.prodMk hd)

lemma crew_disjoint (hc : Measurable c) (hd : Measurable d) :
    MeasurableSet {p | Disjoint (c p '' I_unit) (d p '' I_unit)} := by
  have he : {p | Disjoint (c p '' I_unit) (d p '' I_unit)} =
      {p | ∃ u ∈ I_unit ×ˢ I_unit, c p u.1 = d p u.2}ᶜ := by
    ext p
    constructor
    · rintro h ⟨u,hu,e⟩
      exact disjoint_left.mp h (mem_image_of_mem _ hu.1) ⟨u.2,hu.2,e.symm⟩
    intro h
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
    exact h ⟨(s,t),⟨hs,ht⟩,e.symm⟩
  rw [he]
  exact (collide (isCompact_Icc.prod isCompact_Icc) hc hd).compl

lemma curve_inj (hc : Measurable c) :
    MeasurableSet {p | InjOn (c p) I_unit} := by
  let K (k : ℕ) := (I_unit ×ˢ I_unit) ∩ {u : ℝ × ℝ | eps k ≤ dist u.1 u.2}
  have hk (k : ℕ) : IsCompact (K k) := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have he : {p | InjOn (c p) I_unit} = ⋂ k, {p | ∃ u ∈ K k, c p u.1 = c p u.2}ᶜ := by
    ext p
    rw [mem_iInter]
    constructor
    · rintro h k ⟨u,hu,he⟩
      have ht := hu.2
      change eps k ≤ dist u.1 u.2 at ht
      rw [h hu.1.1 hu.1.2 he,dist_self] at ht
      exact (eps_pos k).not_ge ht
    intro h s hs t ht he
    by_contra hne
    obtain ⟨k,hk'⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact h k ⟨(s,t),⟨⟨hs,ht⟩,hk'.le⟩,he⟩
  rw [he]
  exact MeasurableSet.iInter fun k => (collide (hk k) hc hc).compl

lemma packet_meas (hf : Measurable F₀) (hy : Measurable Y) (hz : Measurable Z)
    {g : α → Fin n → Curve} (hg : ∀ i, Measurable fun p => g p i)
    (a b : ℝ) (k : ℕ) :
    MeasurableSet {p | packet (exterior (F₀ p) a b) (Y p) (Z p) k n (g p)} := by
  have hm (i : Fin n) (t : ℝ) : Measurable fun p => g p i t :=
    (cx (g := id) (t := fun _ => t) continuous_id continuous_const).measurable.comp (hg i)
  simp only [packet,ofPred_and,ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) ?_
  · exact (curve_inj (hg i)).inter ((curve_sub hf (hg i) _ _).inter
      ((measurableSet_lt ((hm i 0).dist hy) measurable_const).inter
        (measurableSet_lt ((hm i 1).dist hz) measurable_const)))
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => crew_disjoint (hg i) (hg j)

lemma proof_meas (hf : Measurable F₀) (hy : Measurable Y) (hz : Measurable Z)
    {G : α → Crew} (hg : Measurable G) (a b : ℝ) :
    MeasurableSet {p | proofOf (exterior (F₀ p) a b) (Y p) (Z p) (G p)} := by
  simp only [proofOf,ofPred_and,ofPred_or,ofPred_forall]
  refine (ex_mem hf hy _ _).inter ((ex_mem hf hz _ _).inter
    ((measurableSet_eq_fun hy hz).union (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun n => ?_)))
  exact packet_meas hf hy hz (g := fun p i => G p (k,n,i.val))
    (fun _ => (measurable_pi_apply _).comp hg) a b k

end
end Conjectures.BrownianBuriedPoints.ClockAux
