import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Conjectures.BenGreen.BinaryStepCount.Pack053
import Conjectures.BenGreen.BinaryStepCount.Pack056
import Conjectures.BenGreen.BinaryStepCount.Pack059
import Conjectures.BenGreen.BinaryStepCount.Pack061
import Conjectures.BenGreen.BinaryStepCount.Pack064
import Conjectures.BenGreen.BinaryStepCount.Pack065
import Conjectures.BenGreen.BinaryStepCount.Pack066

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CascadeBoundedPhaseApproximation.lean
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))

noncomputable def boundedPhaseApproxDist {α : Type*} (j : α) (a : Fin 3)
    (d : ℕ) (z : PhaseObservationIndex α × Fin 3 → ℂ) : ℝ :=
  min 1 (dist (z (.inl (.inr j),a)) (z (.inr (j,d),a)))

theorem continuous_boundedPhaseApproxDist {α : Type*} (j : α) (a : Fin 3) (d : ℕ) :
    Continuous (boundedPhaseApproxDist j a d) := by
  unfold boundedPhaseApproxDist
  fun_prop

theorem cascadeBoundedPhaseApproxDist_limit
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν))
    (j : (CascadeWitnessIndex U N mark ε hε base)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d (a : Fin 3),
      (∫ z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)), boundedPhaseApproxDist j a d z.2 ∂(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))) ≤
        Real.sqrt (((2*Real.pi)^2*B)/((d : ℝ)+1)) := by
  obtain ⟨B,hB,hE⟩ := boundedPhaseFamily_eventually_energy U (cascadePhaseArray N U mark ε hε base) r j
  refine ⟨B,hB,?_⟩
  intro d a
  let f : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) → ℝ := fun z => boundedPhaseApproxDist j a d z.2
  have hfc : Continuous f := (continuous_boundedPhaseApproxDist j a d).comp continuous_snd
  have hf0 (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) : 0 ≤ f z := le_min zero_le_one dist_nonneg
  have hf1 (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) : f z ≤ 1 := min_le_left _ _
  let g : BoundedContinuousFunction (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) ℝ := ⟨⟨f,hfc⟩,⟨2,fun x y => by
    change dist (f x) (f y) ≤ 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hf0 x,hf1 x,hf0 y,hf1 y]⟩⟩
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν g
  refine le_of_tendsto hT ?_
  filter_upwards [hE] with n hn
  let μ : Measure (ternaryPhaseSupport) := ternaryPhaseProbability
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (ternaryPhaseProbability : Measure (ternaryPhaseSupport)))
  let p := boundedWitnessPhase U (cascadePhaseArray N U mark ε hε base) r j n
  let w := tensorWordMass (n := N n) ternaryNoiseWeight
  let E := fun x => dist (p x) (ternaryDegreeProject d p x)
  change (∫ z, f z ∂((Measure.pi fun _ : Fin (N n) => μ).map
    (cascadeJointObservation N U mark ε hε base r n))) ≤ _
  rw [integral_map (measurable_of_finite _).aemeasurable hfc.measurable.aestronglyMeasurable,
    finitePi_integral_eq_weight_sum μ]
  have he : (fun x : Fin (N n) → (ternaryPhaseSupport) => f (cascadeJointObservation N U mark ε hε base r n x)) =
      fun x => (min 1 ∘ E) (fun i => (x i).val a) := by
    funext x
    rfl
  have hp : (∑ x : Fin (N n) → (ternaryPhaseSupport), coordinateProductWeight (fun _ d => μ.real {d}) x *
      f (cascadeJointObservation N U mark ε hε base r n x)) =
      ∑ x, w x * min 1 (E x) :=
    weighted_role_pullback μ (fun x : (ternaryPhaseSupport) => x.val a) (ternaryPhaseProbability_uniform_role a) (min 1 ∘ E)
  calc
    _ = ∑ x, w x * min 1 (E x) := hp
    _ ≤ ∑ x, w x * E x := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (min_le_right _ _) ((ternaryWordMass_mem (N n)).1 x)
    _ ≤ Real.sqrt (∑ x, w x * (E x)^2) :=
      weighted_mean_le_sqrt_second w E (ternaryWordMass_mem (N n)).1 (ternaryWordMass_mem (N n)).2
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      simp only [E,dist_eq_norm]
      have hAnchor := boundedWitnessPhase_anchor U (cascadePhaseArray N U mark ε hε base) r (fun a => phaseWitnessArray_anchor _ a) j
      refine (ternaryCircle_phase_l2_projection_error
        (fun i a' => boundedPhaseFamily U (cascadePhaseArray N U mark ε hε base) r j a' n i) 0
        (fun i => congrFun (congrFun hAnchor n) i) d).trans ?_

      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (sq_nonneg _)) (by positivity)

end Green17.PhaseHaar
end

-- Green17/CascadePhasePathReadout.lean
section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Green17.PhaseHaar

 
noncomputable def complexPathLimit (x : ℕ → ℂ) : ℂ := by
  classical
  exact if h : CauchySeq x then (cauchySeq_tendsto_of_complete h).choose else 0

theorem complexPathLimit_eq_of_tendsto {x : ℕ → ℂ} {a : ℂ} (h : Tendsto x atTop (𝓝 a)) :
    complexPathLimit x = a := by
  have hc := h.cauchySeq
  unfold complexPathLimit
  rw [dif_pos hc]
  exact tendsto_nhds_unique (cauchySeq_tendsto_of_complete hc).choose_spec h

theorem measurableSet_complexPathCauchy : MeasurableSet {x : ℕ → ℂ | CauchySeq x} := by
  let R (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have h0 : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hEq : {x : ℕ → ℂ | CauchySeq x} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ n : ℕ, ⋂ (_ : m ≤ n), {x | dist (x n) (x m) < R k} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion]
    rw [Metric.cauchySeq_iff']
    exact ⟨fun h k => h (R k) (hR k),fun h ε hε => by
      obtain ⟨k,hk⟩ := (h0.eventually (gt_mem_nhds hε)).exists
      obtain ⟨m,hm⟩ := h k
      exact ⟨m,fun n hn => (hm n hn).trans hk⟩⟩
  rw [hEq]
  exact .iInter fun k => .iUnion fun m => .iInter fun n => .iInter fun _ =>
    measurableSet_lt ((measurable_pi_apply n).dist (measurable_pi_apply m)) measurable_const

theorem measurable_complexPathLimit : Measurable complexPathLimit := by
  classical
  let B := {x : ℕ → ℂ | CauchySeq x}
  let f (n : ℕ) := B.piecewise (fun x : ℕ → ℂ => x n) (fun _ => 0)
  refine measurable_of_tendsto_metrizable (f := f) (fun n =>
    (measurable_pi_apply n).piecewise measurableSet_complexPathCauchy measurable_const) ?_
  rw [tendsto_pi_nhds]
  intro x
  by_cases hx : CauchySeq x
  · have hx' : x ∈ B := hx
    simpa only [f,Set.piecewise_eq_of_mem B _ _ hx',complexPathLimit,dif_pos hx] using
      (cauchySeq_tendsto_of_complete hx).choose_spec
  · have hx' : x ∉ B := hx
    simpa only [f,Set.piecewise_eq_of_notMem B _ _ hx',complexPathLimit,dif_neg hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

 
theorem ae_complexPathLimit_of_summable_clipped {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : ℕ → Ω → ℂ) (g : Ω → ℂ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∑' n, ENNReal.ofReal (∫ x, min 1 (dist (g x) (f n x)) ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, complexPathLimit (fun n => f n x) = g x := by
  let d (n : ℕ) (x : Ω) : ℝ := min 1 (dist (g x) (f n x))
  have hd (n : ℕ) : Measurable (d n) := measurable_const.min (hg.dist (hf n))
  have h0 (n : ℕ) (x : Ω) : 0 ≤ d n x := le_min zero_le_one dist_nonneg
  have h1 (n : ℕ) (x : Ω) : d n x ≤ 1 := min_le_left _ _
  have hi (n : ℕ) : Integrable (d n) μ := Integrable.of_bound (hd n).aestronglyMeasurable 1 <|
    .of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 n x)]; exact h1 n x
  have hEq (n : ℕ) : (∫⁻ x, ENNReal.ofReal (d n x) ∂μ) = ENNReal.ofReal (∫ x, d n x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (h0 n))).symm
  have hfin : (∫⁻ x, ∑' n, ENNReal.ofReal (d n x) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hd n).ennreal_ofReal.aemeasurable)]
    simpa only [hEq] using h
  filter_upwards [ae_lt_top (Measurable.tsum fun n => (hd n).ennreal_ofReal) hfin] with x hx
  apply complexPathLimit_eq_of_tendsto
  have H := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hD : Tendsto (fun n => d n x) atTop (𝓝 0) := by
    have H' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
    simpa only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (h0 _ x)] using H'
  rw [tendsto_iff_dist_tendsto_zero]
  apply (hD.congr' ?_)
  filter_upwards [hD.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have he : dist (g x) (f n x) < 1 := by
    by_contra! hh
    exact (not_lt_of_ge (by simpa [d,min_eq_left hh] : 1 ≤ d n x)) hn
  change min 1 (dist (g x) (f n x)) = dist (f n x) (g x)
  rw [min_eq_right he.le,dist_comm]

end Green17.PhaseHaar
end

-- Green17/CascadeBoundedPhaseReadout.lean
section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace Green17.PhaseHaar
open Green17 CharacteristicRefinement

variable (N : ℕ → ℕ) (U : Ultrafilter ℕ)
variable (mark : ∀ i, TWord (N i) → Bool) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
variable (base : CharacteristicLevel N)
variable (r : ScalarPhaseArray N →+ boundedPhaseSubgroup N (U : Filter ℕ))

 
theorem exists_cascadeBoundedPhaseReadout
    (ν : ProbabilityMeasure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))
    (hν : Tendsto (cascadeJointEmpirical N U mark ε hε base r) (U : Filter ℕ) (𝓝 ν)) :
    ∃ d : (CascadeWitnessIndex U N mark ε hε base) → ℕ → ℕ, ∀ᵐ z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)) ∂(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))), ∀ (j : (CascadeWitnessIndex U N mark ε hε base)) (a : Fin 3),
      complexPathLimit (fun m => z.2 (.inr (j,d j m),a)) = z.2 (.inl (.inr j),a) := by
  have H (j : (CascadeWitnessIndex U N mark ε hε base)) := cascadeBoundedPhaseApproxDist_limit N U mark ε hε base r ν hν j
  choose B hB hE using H
  let A (j : (CascadeWitnessIndex U N mark ε hε base)) := (2*Real.pi)^2 * B j
  let w (m : ℕ) := (1/2 : ℝ)^m
  have hw (m : ℕ) : 0 < w m := by unfold w; positivity
  have hd (j : (CascadeWitnessIndex U N mark ε hε base)) (m : ℕ) : ∃ d : ℕ, Real.sqrt (A j / ((d : ℝ)+1)) ≤ w m := by
    obtain ⟨d,hd⟩ := exists_nat_gt (A j / (w m)^2)
    refine ⟨d,(Real.sqrt_le_iff).mpr ⟨(hw m).le,?_⟩⟩
    apply (div_le_iff₀ (by positivity : 0 < (d : ℝ)+1)).mpr
    have H := (div_lt_iff₀ (sq_pos_of_pos (hw m))).mp hd
    nlinarith [sq_nonneg (w m)]
  choose d hd using hd
  refine ⟨d,?_⟩
  simp only [ae_all_iff]
  intro j a
  let f (m : ℕ) (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) := z.2 (.inr (j,d j m),a)
  let g (z : (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) := z.2 (.inl (.inr j),a)
  have hm (m : ℕ) : Measurable (f m) := (measurable_pi_apply _).comp measurable_snd
  have hg : Measurable g := (measurable_pi_apply _).comp measurable_snd
  have hT (m : ℕ) : (∫ x, min 1 (dist (g x) (f m x)) ∂(ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ)))) ≤ w m :=
    (hE j (d j m) a).trans (hd j m)
  apply ae_complexPathLimit_of_summable_clipped (ν : Measure (((CascadeCompPhase N U mark ε hε base r) × (Fin 3 → Bool)) × ((PhaseObservationIndex (CascadeWitnessIndex U N mark ε hε base) × Fin 3) → ℂ))) f g hm hg
  have hsum : (∑' m, ENNReal.ofReal (w m)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (hw m).le)
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  exact ne_of_lt ((ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal (hT m)).trans_lt hsum.lt_top)

end Green17.PhaseHaar
end

