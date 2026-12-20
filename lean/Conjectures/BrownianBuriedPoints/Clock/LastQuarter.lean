import Conjectures.BrownianBuriedPoints.Clock.Completion
import Conjectures.BrownianBuriedPoints.Clock.Foundation.Gaussian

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

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℝ≥0} {N : ℝ} {q : ℝ≥0∞}

abbrev diskLaw (N : ℝ) : Measure ℂ := volume.restrict (closedBall 0 N)

lemma finite_disk (N : ℝ) : IsFiniteMeasure (diskLaw N) :=
  isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne

lemma section_bound {A : Set (Ω × ℂ)} (hN : 0 ≤ N)
    (ha : NullMeasurableSet A (μ.prod (diskLaw N)))
    (h : ∀ z : ℂ, ∀ B : Set Ω, MeasurableSet B → (∀ g ∈ B, (g,z) ∈ A) → μ B ≤ q) :
    (μ.prod (diskLaw N)) A ≤ q * ENNReal.ofReal (N^2 * Real.pi) := by
  have := finite_disk N
  obtain ⟨E,he,hm,heq⟩ := ha.exists_measurable_subset_ae_eq
  rw [← measure_congr heq,Measure.prod_apply_symm hm]
  have hv : diskLaw N univ = ENNReal.ofReal (N^2 * Real.pi) := by
    rw [diskLaw,Measure.restrict_apply_univ,Complex.volume_closedBall,ENNReal.ofReal_mul
      (sq_nonneg _),ENNReal.ofReal_pow hN]
    rw [← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
  rw [← hv,← lintegral_const]
  exact lintegral_mono fun z => h z _ (hm.preimage (measurable_id.prodMk measurable_const))
    (fun _ hg => he hg)

lemma shift_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hd : 0 < (d:ℝ)) (z : ℂ) {A : Set ℂ} (ha : MeasurableSet A)
    (hn : A ⊆ closedBall 0 N) :
    (P.prod P) ((fun g => z + X g d) ⁻¹' A) ≤
      ENNReal.ofReal (1/(2*Real.pi*(d:ℝ))) * diskLaw N A := by
  have he := gauss2D_shift_le_smul_volume (NNReal.coe_pos.mp hd).ne' z A
  have hz : Measurable (fun w : ℂ => z + w) := measurable_const.add measurable_id
  rw [← planar_law hB,Measure.map_map hz
    (measurable_X_eval _),Measure.map_apply (hz.comp (measurable_X_eval _)) ha,
    smul_apply,smul_eq_mul] at he
  rw [diskLaw,Measure.restrict_apply ha,inter_eq_self_of_subset_left hn]
  exact he

set_option maxHeartbeats 500000 in
lemma last_quarter (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hd : 0 < (d:ℝ)) (hN : 0 ≤ N) {A : Set (Ω × ℂ)}
    (ha : NullMeasurableSet A ((P.prod P).prod (diskLaw N)))
    (hn : ∀ p ∈ A, ‖p.2‖ ≤ N)
    (h : ∀ z : ℂ, ∀ B : Set Ω, MeasurableSet B → (∀ g ∈ B, (g,z) ∈ A) → (P.prod P) B ≤ q)
    {Z : Ω → ℂ} (hz : Measurable Z) :
    ((P.prod P).prod (P.prod P)) ((fun p => (p.1,Z p.1 + X p.2 d)) ⁻¹' A) ≤
      ENNReal.ofReal (N^2/(2*d)) * q := by
  have := finite_disk N
  let μ := P.prod P
  let ν := μ.prod (diskLaw N)
  let E := toMeasurable ν A ∩ (univ ×ˢ closedBall (0:ℂ) N)
  have he : A ⊆ E := fun p hp => ⟨subset_toMeasurable _ _ hp,mem_univ _,by
    rw [mem_closedBall,dist_zero_right]; exact hn p hp⟩
  have hm : MeasurableSet E := (measurableSet_toMeasurable _ _).inter
    (MeasurableSet.univ.prod isClosed_closedBall.measurableSet)
  let W (p : Ω × Ω) := (p.1,Z p.1 + X p.2 d)
  have hw : Measurable W := measurable_fst.prodMk
    ((hz.comp measurable_fst).add ((measurable_X_eval _).comp measurable_snd))
  let c := ENNReal.ofReal (1/(2*Real.pi*(d:ℝ)))
  calc
    _ ≤ (μ.prod μ) (W ⁻¹' E) := measure_mono (preimage_mono he)
    _ ≤ c * ν E := by
      rw [Measure.prod_apply (hm.preimage hw),Measure.prod_apply hm,
        ← lintegral_const_mul _ (measurable_measure_prodMk_left (ν := diskLaw N) hm)]
      exact lintegral_mono fun g => shift_bound hB hd (Z g)
        (hm.preimage (measurable_const.prodMk measurable_id)) (fun _ hg => hg.2.2)
    _ ≤ c * ν (toMeasurable ν A) := mul_le_mul_right (measure_mono inter_subset_left) _
    _ ≤ c * (q * ENNReal.ofReal (N^2*Real.pi)) := by
      rw [measure_toMeasurable]; exact mul_le_mul_right (section_bound hN ha h) _
    _ = _ := by
      rw [mul_left_comm,← ENNReal.ofReal_mul (show 0 ≤ 1/(2*Real.pi*(d:ℝ)) by positivity),
        mul_comm q]
      congr 2
      have := Real.pi_pos
      field_simp

end
end Conjectures.BrownianBuriedPoints.ClockAux
