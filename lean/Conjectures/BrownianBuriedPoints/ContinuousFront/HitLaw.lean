import Conjectures.BrownianBuriedPoints.ContinuousFront.Candidate

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P] {b x : ℝ}

lemma hit_law (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : x < b) (N : ℕ) :
    MeasurePreserving (fun a : Ω × Ω => spliceAt (hit b x N) a.1 a.2)
      ((P.prod P).prod (P.prod P)) (P.prod P) := by
  let μ := P.prod P
  let σ := hit b x N
  let R (n : ℕ) (f : Ω) := σ f + 1/(n+1:ℝ)
  let G (n : ℕ) (a : Ω × Ω) := spliceAt (R n) a.1 a.2
  let H (a : Ω × Ω) := spliceAt σ a.1 a.2
  have hm : Measurable H := paste_meas (hit_meas b x N).real_toNNReal
  have hn (n : ℕ) : MeasurePreserving (G n) (μ.prod μ) μ :=
    Past.law hB.toIsPreBrownianReal (hit_delayed h N (by positivity : 0 < 1/(n+1:ℝ)))
  have ht : TendstoInDistribution G atTop H (fun _ => μ.prod μ) (μ.prod μ) := by
    refine tendstoInDistribution_of_ae_tendsto (fun i => (hn i).measurable.aemeasurable)
      hm.aemeasurable (Eventually.of_forall fun a => ?_)
    have ht : Tendsto (fun n => R n a.1) atTop (𝓝 (σ a.1)) := by
      simpa [R] using (tendsto_const_nhds (x := σ a.1)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have he : Tendsto (fun n => epoch (R n) a.1) atTop (𝓝 (epoch σ a.1)) :=
      ((show Continuous Real.toNNReal by fun_prop).tendsto _).comp ht
    exact (paste_cont.tendsto (epoch σ a.1, a)).comp (he.prodMk_nhds
      (tendsto_const_nhds (x := a)))
  have hu : TendstoInDistribution G atTop id (fun _ => μ.prod μ) μ :=
    tendstoInDistribution_of_identDistrib 0
      (fun i => ⟨(hn 0).measurable.aemeasurable,(hn i).measurable.aemeasurable,
        (hn 0).map_eq.trans (hn i).map_eq.symm⟩)
      ⟨(hn 0).measurable.aemeasurable,measurable_id.aemeasurable,
        (hn 0).map_eq.trans Measure.map_id.symm⟩
  exact ⟨hm,(tendstoInDistribution_unique G ht hu).trans Measure.map_id⟩

lemma same_hit {f g : Ω} {t : ℝ} {N : ℕ} (hf : sound f b) (h : x < b)
    (he : EqOn (X f) (X g) (Icc 0 (hit b x N f)))
    (ht : t < N) (hp : passage g b x t) : t = hit b x N f := by
  have hv (s : ℝ) (hs : s ≤ hit b x N f) : front f b s = front g b s := by
    have hT : T f s = T g s := image_congr (he.mono (Icc_subset_Icc_right hs))
    unfold front
    rw [hT]
  refine le_antisymm (le_of_not_gt fun h' => ?_) (le_of_not_gt fun h' => ?_)
  · have hl := at_hit hf (h'.trans ht)
    rw [hv _ le_rfl] at hl
    exact hl.not_gt (hp.2.2.1 _ h')
  have hl := before_hit h h'
  rw [hv _ h'.le,hp.value] at hl
  exact lt_irrefl _ hl

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
