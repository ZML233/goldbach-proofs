import Conjectures.BrownianBuriedPoints.ContinuousFront.Origin
import Conjectures.BrownianBuriedPoints.ContinuousFront.Density
import Conjectures.BrownianBuriedPoints.ContinuousFront.Timed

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
variable {P : Measure F} [IsProbabilityMeasure P] {f u v g : Ω} {h b d r : ℝ}
  {a δ : ℝ≥0} {M m : ℕ}

lemma paste_trace (f g : Ω) {s : ℝ} (hs : s ≤ a) :
    T (paste a f g) s = T f s :=
  image_congr (fun _ hx => X_paste_before (hx.2.trans hs) _ _)

lemma fast_skip (hh : 0 < h) (hb : (X f a).re < b)
    (hx : (X f a).re = front f b a) (hw : X f a ∈ reach (T f a) (bank b))
    (hr : 0 < r) (hm : r < 1/(m+1:ℝ)) (he : emptyDisk f a h r)
    (hd : 0 < d) (hd' : d*M ≤ δ)
    (hv : X v 0 = 0) (hg : g ∈ fast h M)
    (hs : ∀ s, 0 ≤ s → X v (d*s) = -(r:ℂ)*X g s) (u : Ω) :
    ¬ rich (passed (paste a f (paste δ v u)) b) h (X f a).re m := by
  obtain ⟨t,ht,hi,hp⟩ := hg
  let w := paste δ v u
  let F' := paste a f w
  have hw₀ : X w 0 = 0 := (X_paste_before δ.2 _ _).trans hv
  have hx' : X F' a = X f a := X_paste_before le_rfl _ _
  have hT : T F' a = T f a := paste_trace f w le_rfl
  have hal : aligned F' g a r d t := by
    intro s hs'
    have hle := (mul_le_mul_of_nonneg_left (hs'.2.trans ht.2) hd.le).trans hd'
    rw [hx',show F' = paste a f w from rfl,X_paste_after (mul_nonneg hd.le hs'.1) _ _ hw₀,
      show w = paste δ v u from rfl,X_paste_before hle,hs s hs'.1,neg_mul,embed,sub_eq_add_neg]
  apply fails_rich hh hr hm
  rw [← hx']
  exact skipped hh a.2 (by rwa [hx']) (by unfold front at *; rwa [hx',hT])
    (by rwa [hx',hT]) hr hd (by unfold emptyDisk; rw [hT,hx']; exact he)
    ht.1 hal hi hp


end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
