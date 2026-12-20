import Conjectures.BrownianBuriedPoints.ContinuousFront.Fubini
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Contact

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

variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {t b x : ℝ}

def sound (f : Ω) (b : ℝ) :=
  ∀ a : ℚ, (a:ℝ) < b → timesZ a b f ⊆ timesR a b f

lemma ae_sound (hB : IsBrownianReal (fun t (x : F) => x t) P) (b : ℝ) :
    ∀ᵐ f ∂P.prod P, sound f b := by
  unfold sound
  exact ae_all_iff.mpr fun _ => ae_all_iff.mpr fun h => ae_contact hB h

lemma active_of_front_lt (ht : 0 ≤ t) (hxb : x < b) (h : front f b t < x) :
    active x b f t :=
  (all_symm ht (closed_west x) (closed_bank b) (shores hxb)).mpr
    (crosses_of_lt hxb.le h)

lemma le_of_active (ht : 0 ≤ t) (hxb : x < b) (h : active x b f t) :
    front f b t ≤ x :=
  front_le_of_cross ht ((all_symm ht (closed_west x) (closed_bank b) (shores hxb)).mp h)

lemma sound.right (h : sound f b) (t : ℝ) :
    ContinuousWithinAt (disp f b) (Ici t) t := by
  apply disp_right_of_le
  intro s hs p hp
  by_contra! hlt
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hlt
  have hab := ha'.trans_le (front_le_bank f b s)
  have hb (v : ℝ) (hv : 0 ≤ v) (hvs : v < s) : ¬active a b f v :=
    fun hv' => ha'.not_ge ((decreasing f b hvs.le).trans (le_of_active hv hab hv'))
  have haft (v : ℝ) (hsv : s < v) : active a b f v :=
    active_of_front_lt (hs.trans hsv.le) hab ((front_le (hp _ hsv)).trans_lt ha)
  have hw := critical_reach (f := f) (closed_west a) (closed_bank b)
    (shores hab) hs hb haft
  have he := critical_reach (f := f) (closed_bank b) (closed_west a)
    (shores hab).symm hs
    (fun v hv hvs hv' => hb v hv hvs
      ((all_symm hv (closed_west a) (closed_bank b) (shores hab)).mpr hv'))
    (fun v hsv => (all_symm (hs.trans hsv.le) (closed_west a) (closed_bank b)
      (shores hab)).mp (haft v hsv))
  exact ha'.not_ge (le_of_active hs hab (h a hab (show s ∈ timesZ a b f from ⟨hs,hw,he⟩)).2)

lemma finite_exposed_all (hf : finiteBoundary f) :
    ∀ q : ℚ, 0 < q → finite_exposed f q := by
  intro q hq
  exact hf q (by exact_mod_cast hq.le)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
