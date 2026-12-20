import Conjectures.BrownianBuriedPoints.FiniteContact.Place
import Conjectures.BrownianBuriedPoints.FiniteContact.Rescale

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community Excursions, Avoidance, Intersection and FrozenTargets
modules, Apache-2.0.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P]

lemma feasible_empty (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    Feasible (P.prod P) (fun _ => True) := by
  let y : ℂ := 3/2
  have hy : ‖y‖ = 3/2 := by norm_num [y,norm_div]
  have hyb : y ∈ band := by
    change 1/2 < ‖y‖ ∧ ‖y‖ < 2
    rw [hy]; norm_num
  apply propagate hB.toIsPreBrownianReal (fun _ _ _ _ => trivial) hyb
  have hp : 0 < Real.log 2 / Real.log (2*1/(1/2)) :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  refine ⟨_,hp,?_⟩
  filter_upwards [band_open.mem_nhds hyb,continuous_norm.continuousAt
    (lt_mem_nhds (show 1 < ‖y‖ by rw [hy]; norm_num))] with z hz hz'
  change 1 < ‖z‖ at hz'
  have hu : 2 ≤ ‖z‖ / (1/2) := by linarith
  have hle : Real.log 2 / Real.log (2*1/(1/2)) ≤ (P.prod P).real (up 1 z) := by
    rw [up,annulusExitProb_eq_log hB (by norm_num) (by norm_num) hz.1 (by
      rw [mul_one]; exact hz.2)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hu)
      (Real.log_pos (by norm_num)).le
  refine hle.trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with f hf
  intro hf'
  refine ⟨hf',0,le_rfl,?_,trivial,by rw [hf,add_zero]; exact hz'⟩
  intro s hs
  have h0 : s = 0 := le_antisymm hs.2 hs.1
  rw [h0,hf,add_zero,mul_one]
  exact hz

lemma perform_followed (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {Q : Set ℂ → Prop} (plan : Plan (P.prod P) Q) :
    ∀ R, Monotone R → Feasible (P.prod P) R → Feasible (P.prod P) (followed Q R) := by
  induction plan with
  | one A s hs => exact fun _ hm hf => Tile.run hB A hs hm hf
  | combine _ _ h ih1 ih2 =>
    intro R hm hf
    apply (ih1 _ (followed_mono _ hm) (ih2 _ hm hf)).mono
    exact fun _ he => ⟨fun U hu => h _ (he.1 U hu) (he.2.1 U hu),he.2.2⟩

theorem perform (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (Q : Set ℂ → Prop) (h : Plan (P.prod P) Q) : Feasible (P.prod P) Q :=
  (perform_followed hB.toIsPreBrownianReal h _ (fun _ _ _ _ => trivial)
    (feasible_empty hB)).mono fun S he => he.1 S Subset.rfl

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
