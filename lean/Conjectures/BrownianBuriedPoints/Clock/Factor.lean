import Conjectures.BrownianBuriedPoints.Clock.Completion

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

variable {P : Measure F} [IsProbabilityMeasure P] {u g h w : Ω} {a d : ℝ≥0} {b : ℝ}

def combine (a d : ℝ≥0) (u w g h : Ω) :=
  paste a u (paste (3*d) g (paste d h w))

lemma combine_law (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (a d : ℝ≥0) :
    let μ := P.prod P
    let ν := μ.prod μ
    MeasurePreserving (fun p : (Ω × Ω) × (Ω × Ω) => combine a d p.1.1 p.1.2 p.2.1 p.2.2)
      (ν.prod ν) μ := by
  let μ := P.prod P
  let ν := μ.prod μ
  have ha := measurePreserving_prodAssoc μ μ ν
  have hs := ((MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := μ) (ν := ν))).comp ha
  have hc := ((MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ μ μ)).comp hs
  have he := (paste_preserving hB (3*d)).comp
    ((MeasurePreserving.id μ).prod (paste_preserving hB d))
  exact (paste_preserving hB a).comp (((MeasurePreserving.id μ).prod he).comp hc)

lemma combine_matches (hb : b = (a:ℝ) + 4*d) (hg : X g 0 = 0)
    (hh : X h 0 = 0) (hw : X w 0 = 0) :
    Matches (combine a d u w g h) u w g (X u a + X g (3*(d:ℝ)) + X h d) a b := by
  let j := paste d h w
  let k := paste (3*d) g j
  have hj : X j 0 = 0 := (X_paste_before d.2 h w).trans hh
  have hk : X k 0 = 0 := (X_paste_before (3*d).2 g j).trans hg
  have hc : ((3*d:ℝ≥0):ℝ) = 3*(d:ℝ) := by push_cast; rfl
  have hl (t : ℝ) (ht : 0 ≤ t) : X (combine a d u w g h) (b+t) =
      X u a + X g (3*(d:ℝ)) + X h d + X w t := by
    rw [show b+t = (a:ℝ)+(((3*d:ℝ≥0):ℝ)+((d:ℝ)+t)) by rw [hb,hc]; ring]
    unfold combine
    rw [X_paste_after (by positivity) _ _ hk,
      X_paste_after (by positivity) _ _ hj,X_paste_after ht _ _ hw,hc]
    abel
  refine ⟨fun _ ht => X_paste_before ht.2 _ _,?_,fun t ht => hl t ht.1,?_⟩
  · intro t ht
    have ht' : t ≤ ((3*d:ℝ≥0):ℝ) := by rw [hc]; linarith [ht.2]
    unfold combine
    rw [X_paste_after ht.1 _ _ hk,X_paste_before ht']
  simpa [hw] using hl 0 le_rfl

end
end Conjectures.BrownianBuriedPoints.ClockAux
