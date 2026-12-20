import Conjectures.BrownianBuriedPoints.Clock.LabelsMeas
import Conjectures.BrownianBuriedPoints.Clock.Exceptions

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

variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {s t : ℝ} {C : Set ℂ}

def lastTime (f : Ω) (s : ℝ) : Prop :=
  ∀ q : ℚ, 0 ≤ s → s < (q:ℝ) → (q:ℝ) ≤ 1 → X f s ∉ X f '' Icc (q:ℝ) 1

set_option maxHeartbeats 500000 in
lemma last_meas : MeasurableSet {p : Ω × ℝ | lastTime p.1 p.2} := by
  simp only [lastTime,ofPred_forall]
  refine MeasurableSet.iInter fun q => MeasurableSet.imp ?_ (MeasurableSet.imp ?_
    (MeasurableSet.imp (MeasurableSet.const _) ?_))
  · exact measurableSet_le measurable_const measurable_snd
  · exact measurableSet_lt measurable_snd measurable_const
  let H (p : Ω × ℝ) (u : ℝ) := dist (X p.1 u) (X p.1 p.2)
  have he : {p : Ω × ℝ | X p.1 p.2 ∉ X p.1 '' Icc (q:ℝ) 1} =
      (detects H q 1)ᶜ := by
    ext p
    simp [detects,H,mem_image,dist_le_zero]
  rw [he]
  exact (detects_meas (H := H) (fun p => (continuous_X p.1).dist (continuous_const (y := X p.1 p.2)))
    (fun u => (mx (F₀ := Prod.fst) (t := fun _ => u) measurable_fst measurable_const).dist path_joint.measurable) _ _).compl

def diffuse (f : Ω) := ∀ C : Set ℂ, C.Countable → occMass f 1 C = 0

lemma diffuse_ae (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, diffuse f := by
  have hall : ∀ᵐ f ∂P.prod P, ∀ᵐ s ∂(volume : Measure ℝ), lastTime f s := by
    apply (Measure.ae_ae_comm (p := lastTime) last_meas).mpr
    refine Eventually.of_forall fun s => ae_all_iff.mpr fun q =>
      ae_all_iff.mpr fun hs => ae_all_iff.mpr fun hq => ae_all_iff.mpr fun hq' => ?_
    exact ae_point_notMem_future hB.toIsPreBrownianReal hs hq hq'
  filter_upwards [hall] with f hf C hc
  let E := {s | (s ∈ I_unit ∧ X f s ∈ C) ∧ lastTime f s}
  have hl {s t : ℝ} (hs : s ∈ E) (ht : t ∈ E) (he : X f s = X f t) : t ≤ s := by
    by_contra! h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
    exact hs.2 q hs.1.1.1 hq (hq'.le.trans ht.1.1.2) ⟨t,⟨hq'.le,ht.1.1.2⟩,he.symm⟩
  have he : E.Countable := MapsTo.countable_of_injOn (f := X f) (fun _ h => h.1.2)
    (fun _ hs _ ht e => le_antisymm (hl ht hs e.symm) (hl hs ht e)) hc
  refine measure_mono_null ?_ (measure_union_null (he.measure_zero volume) (ae_iff.mp hf))
  intro s hs
  exact or_iff_not_imp_right.mpr fun h => ⟨hs,not_not.mp h⟩

lemma sample {G : ℝ → Prop} (hd : diffuse f) (hg : ∀ᵐ s ∂volume, G s)
    (hc : 0 < occMass f 1 C) {D : Set ℂ} (hD : D.Countable) :
    ∃ s ∈ I_unit, G s ∧ X f s ∈ C ∧ X f s ∉ D := by
  by_contra! h
  apply hc.ne'
  refine measure_mono_null ?_ (measure_union_null (hd D hD) (ae_iff.mp hg))
  intro s hs
  exact or_iff_not_imp_right.mpr fun hn => ⟨hs.1,h s hs.1 (not_not.mp hn) hs.2⟩

end
end Conjectures.BrownianBuriedPoints.ClockAux
