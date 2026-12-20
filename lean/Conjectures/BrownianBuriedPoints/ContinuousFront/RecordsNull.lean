import Conjectures.BrownianBuriedPoints.ContinuousFront.Exceptional
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Origin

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
variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {b h : ℝ}

omit [IsProbabilityMeasure μ] in
lemma records_of_passed (hall : ∀ᵐ f ∂μ, ∀ᵐ x ∂(volume : Measure ℝ), x ∉ passed f b) :
    ∀ᵐ f ∂μ, volume (recordLevels f b) = 0 := by
  filter_upwards [hall] with f hf
  have hd := ((decreasing f b).countable_not_continuousAt.image (front f b)).measure_zero
    (volume : Measure ℝ)
  refine measure_mono_null ?_ (measure_union_null (ae_iff.mp hf) hd)
  rintro _ ⟨t,⟨ht,hx,hs⟩,rfl⟩
  by_cases hc : ContinuousAt (front f b) t
  · exact .inl (not_not.mpr ⟨t,ht,hx,hs,hc⟩)
  exact .inr ⟨t,hc,rfl⟩

lemma records_of_exceptional (hh : 0 < h)
    (he : ∀ N m : ℕ, ∀ x : ℝ, ∀ᵐ f ∂μ, (f,x) ∉ exceptional b h N m) :
    ∀ᵐ f ∂μ, volume (recordLevels f b) = 0 := by
  have hall (N m : ℕ) : ∀ᵐ f ∂μ, ∀ᵐ x ∂(volume : Measure ℝ), (f,x) ∉ exceptional b h N m :=
    (Measure.ae_ae_comm (p := fun f x => (f,x) ∉ exceptional b h N m)
      (exceptional_meas b h N m).compl).mpr (Eventually.of_forall (he N m))
  apply records_of_passed
  filter_upwards [ae_all_iff.mpr fun N => ae_all_iff.mpr (hall N)] with f hf
  have hm : MeasurableSet (passed f b) :=
    (measurable_passage b).preimage (measurable_const.prodMk measurable_id)
  filter_upwards [(ae_restrict_iff' hm).mp (rich_ae (passed f b) hh),
    ae_all_iff.mpr fun N => ae_all_iff.mpr (hf N)] with x hx hn
  intro hp
  obtain ⟨m,hm'⟩ := hx hp
  obtain ⟨t,ht⟩ := hp
  obtain ⟨N,hN⟩ := exists_nat_gt t
  apply hn N m
  change x < b ∧ candidate b N (f,x) < N ∧ passage f b x (candidate b N (f,x)) ∧
    rich (passed f b) h x m
  rw [candidate_eq ht hN]
  exact ⟨(ht.2.2.1 0 ht.1).trans_le (front_le_bank f b 0),hN,ht,hm'⟩

theorem records_null (hB : IsBrownianReal (fun t (x : F) => x t) P) (b : ℝ) :
    ∀ᵐ f ∂P.prod P, volume (recordLevels f b) = 0 := by
  by_cases hl : Nonempty (Lock (P.prod P))
  · obtain ⟨L⟩ := hl
    obtain ⟨η,hη,hη',ho⟩ := left_holes hB L b
    let h := η / 1000
    have hh : 0 < h := by unfold h; positivity
    obtain ⟨M,hM⟩ := fast_pos hB L hh (by unfold h; linarith)
    have ha : ∀ᵐ f ∂P.prod P, porous f b h := by
      unfold porous
      rwa [show 1000*h = η by unfold h; ring]
    exact records_of_exceptional hh (exceptional_null hB hh hM ha)
  have hq (q : ℚ) : ∀ᵐ f ∂P.prod P, (q:ℝ) < b → f ∉ happens q b := by
    by_cases hb : (q:ℝ) < b
    · have hz : (P.prod P) (happens q b) = 0 :=
        nonpos_iff_eq_zero.mp (le_of_not_gt fun hp => hl (get_lock hB hb hp))
      rw [ae_iff]
      exact measure_mono_null (fun _ hf => of_not_not (fun hn => hf (fun _ => hn))) hz
    exact Eventually.of_forall fun _ h => False.elim (hb h)
  filter_upwards [ae_all_iff.mpr hq] with f hf
  apply measure_mono_null _ (measure_empty (μ := volume))
  rintro _ ⟨t,⟨ht,_,hs⟩,rfl⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((hs 0 ht).trans_le (front_le_bank f b 0))
  exact (hf q hq' ⟨t,ht.le,active_of_front_lt ht.le hq' hq⟩).elim

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
