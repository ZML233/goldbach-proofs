import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.LocalTrial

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
variable {P : Measure F} [IsProbabilityMeasure P]

lemma paste_zero {u v : Ω} (hu : X u 0 = 0) (hv : X v 0 = 0) :
    paste 0 v u = u := by
  have hu₁ := congrArg Complex.re hu
  have hu₂ := congrArg Complex.im hu
  have hv₁ := congrArg Complex.re hv
  have hv₂ := congrArg Complex.im hv
  simp [X] at hu₁ hu₂ hv₁ hv₂
  ext s <;> simp [paste,graft,hu₁,hu₂,hv₁,hv₂]

/-- Inserting any short independent Brownian initial segment has the same law.
If each insertion can destroy an event with uniformly positive chance,
that event has zero measure. -/
lemma origin_null (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {B : Set Ω} {p : ℝ} (hp : 0 < p) (hb : MeasurableSet B)
    (hout : ∀ u : Ω, ∀ δ : ℝ≥0, 0 < (δ:ℝ) →
      p ≤ (P.prod P).real {v | paste δ v u ∉ B}) : (P.prod P) B = 0 := by
  let δ (n : ℕ) : ℝ≥0 := ⟨1/(n+1:ℝ),by positivity⟩
  have hd : Tendsto δ atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let G (n : ℕ) (z : Ω × Ω) := paste (δ n) z.2 z.1
  let L (z : Ω × Ω) := paste 0 z.2 z.1
  let C := {u : Ω | u ∈ B ∧ X u 0 = 0}
  let D := {u : Ω | u ∈ B ∨ X u 0 ≠ 0}
  have hm (n : ℕ) : MeasurePreserving (G n) ((P.prod P).prod (P.prod P)) (P.prod P) :=
    (paste_preserving hB.toIsPreBrownianReal (δ n)).comp Measure.measurePreserving_swap
  have hm' : MeasurableSet D :=
    hb.union (measurableSet_eq_fun
      (path_joint.measurable.comp (measurable_id.prodMk measurable_const)) measurable_const).compl
  have heq : B =ᵐ[P.prod P] C := by
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with u hu
    simp [C,hu]
  rw [measure_congr heq]
  refine null_of_trial (L := L) hp hm' hm ?_ ?_ ?_
  · exact fun u _ v => (paste_cont.tendsto (0,v,u)).comp
      (hd.prodMk_nhds (tendsto_const_nhds (x := (v,u))))
  · intro u hu v
    by_cases hv : X v 0 = 0
    · exact .inl (by change paste 0 v u ∈ B; rw [paste_zero hu.2 hv]; exact hu.1)
    exact .inr (by change X (paste 0 v u) 0 ≠ 0
                   rw [X_paste_before (NNReal.coe_nonneg _)]; exact hv)
  intro u _
  refine Eventually.of_forall fun n => (hout u (δ n) (by change 0 < 1/(n+1:ℝ); positivity)).trans
    (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with v hv hv'
  exact fun h => h.elim hv' (fun hn => hn ((X_paste_before (δ n).2 v u).trans hv))

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
