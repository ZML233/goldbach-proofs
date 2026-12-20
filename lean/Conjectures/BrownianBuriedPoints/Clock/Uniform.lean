import Conjectures.BrownianBuriedPoints.Clock.Anchor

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

variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {c : ℝ} {M : ℕ} {x : ℂ}

lemma all_points (hd : diffuse f) (ht : tame f)
    (hs : ∀ᵐ s ∂volume, s ∈ I_unit → valid f s c M)
    (hm : 0 < occMass f 1 (RClass (T f 1) x)) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ y ∈ RClass (T f 1) x, lower f (RClass (T f 1) x) c M j y := by
  let C := RClass (T f 1) x
  let D := range (label f C)
  have hc : D.Countable := countable_range _
  obtain ⟨s,hsi,hsv,hsc,hsd⟩ := sample hd hs hm hc
  obtain ⟨t,hti,htv,htc,htd⟩ := sample hd hs hm (hc.insert (X f s))
  have h₁ := anchored ht hsi (hsv hsi) hsc (Classical.byContradiction fun hn => hsd (exceptional hsc hn))
  have h₂ := anchored ht hti (htv hti) htc (Classical.byContradiction fun hn =>
    htd (.inr (exceptional htc hn)))
  have hne : X f s ≠ X f t := fun e => htd (.inl e.symm)
  have h₃ := dy_tends.eventually (gt_mem_nhds (half_pos (dist_pos.mpr hne)))
  apply eventually_atTop.1
  filter_upwards [h₁,h₂,h₃] with j hj hj' he y hy
  rcases le_total (dy j) (dist y (X f s)) with h|h
  · exact hj y hy h
  apply hj' y hy
  have h' := dist_triangle (X f s) y (X f t)
  rw [dist_comm (X f s) y] at h'
  change dy j < _ at he
  linarith

theorem clock_bound (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, 0 < M ∧
      ∀ᵐ f ∂P.prod P, ∀ x ∈ T f 1, 0 < occMass f 1 (RClass (T f 1) x) →
        ∃ n : ℕ, ∀ j ≥ n, ∀ y ∈ RClass (T f 1) x, lower f (RClass (T f 1) x) c M j y := by
  by_cases hv : ∀ᵐ f ∂P.prod P, vacant f
  · refine ⟨1,zero_lt_one,1,by decide,?_⟩
    filter_upwards [hv] with f hf x hx h
    exact (h.ne' (hf x hx)).elim
  obtain ⟨c,hc,M,hm,h⟩ := abundance hB hv
  refine ⟨c,hc,M,hm,?_⟩
  filter_upwards [diffuse_ae hB,ae_tame hB.toIsPreBrownianReal,ae_valid hB h]
    with f hd ht hs x _ h'
  exact all_points hd ht hs h'

end
end Conjectures.BrownianBuriedPoints.ClockAux
