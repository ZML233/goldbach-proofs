import Conjectures.BrownianBuriedPoints.ContinuousFront.Restart
import Conjectures.BrownianBuriedPoints.ContinuousFront.JointPassage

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
variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {b x h : ℝ} {M : ℕ}

lemma exceptional_after (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hh : 0 < h) (hp : 0 < (P.prod P).real (fast h M))
    (hf : sound f b) (ho : porous f b h) (hx : x < b) (N m : ℕ) :
    ∀ᵐ g ∂P.prod P, (spliceAt (hit b x N) f g,x) ∉ exceptional b h N m := by
  by_cases he : ∃ g, (spliceAt (hit b x N) f g,x) ∈ exceptional b h N m
  swap
  · exact Eventually.of_forall (not_exists.mp he)
  obtain ⟨g,hg⟩ := he
  let a := epoch (hit b x N) f
  obtain ⟨he,hfr,hw⟩ := exceptional_tip hf hx hg
  have hb : (X f a).re < b := he.trans_lt hx
  have hv : (X f a).re = front f b a := he.trans hfr.symm
  have hol := ho a a.2 hb hv hw
  have hz := restart_null hB hh hp hb hv hw hol m
  rw [ae_iff]
  refine measure_mono_null ?_ hz
  intro u hu
  have hl := (not_not.mp hu).2.2.2
  change rich (passed (paste a f u) b) h (X f a).re m
  rw [show (X f a).re = x from he]
  exact hl

lemma exceptional_null (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hh : 0 < h) (hp : 0 < (P.prod P).real (fast h M))
    (ho : ∀ᵐ f ∂P.prod P, porous f b h) (N m : ℕ) (x : ℝ) :
    ∀ᵐ f ∂P.prod P, (f,x) ∉ exceptional b h N m := by
  by_cases hx : x < b
  swap
  · exact Eventually.of_forall fun _ he => hx he.1
  let μ := P.prod P
  let G (z : Ω × Ω) := spliceAt (hit b x N) z.1 z.2
  have hG : MeasurePreserving G (μ.prod μ) μ := hit_law hB hx N
  have he : MeasurableSet {f : Ω | (f,x) ∉ exceptional b h N m} :=
    ((exceptional_meas b h N m).preimage (measurable_id.prodMk measurable_const)).compl
  change ∀ᵐ f ∂μ, (f,x) ∉ exceptional b h N m
  suffices ∀ᵐ f ∂(μ.prod μ).map G, (f,x) ∉ exceptional b h N m by rwa [hG.map_eq] at this
  apply (ae_map_iff hG.measurable.aemeasurable he).mpr
  apply (Measure.ae_prod_iff_ae_ae (he.preimage hG.measurable)).mpr
  filter_upwards [ae_sound hB b,ho] with f hf ho'
  exact exceptional_after hB hh hp hf ho' hx N m

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
