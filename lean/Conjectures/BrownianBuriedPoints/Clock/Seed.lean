import Conjectures.BrownianBuriedPoints.Clock.Frame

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

variable {P : Measure F} [IsProbabilityMeasure P] {ρ m L D : ℝ} {z : ℂ}

lemma centered (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hm : 0 < m) (hD : ‖z‖ + L + ρ ≤ D)
    (hs : 0 < (P.prod P).real (stock z ρ L m)) :
    ∃ p : ℝ, 0 < p ∧ ∀ v : ℂ, ‖v+z‖ ≤ ρ/16 → p ≤ (P.prod P).real (paid v (5*D) m) := by
  obtain ⟨lock⟩ := stock_lock hB hρ hm hs
  obtain ⟨c,hc,hf⟩ := finish_prob hB lock hρ (show ρ ≤ D by linarith [norm_nonneg z])
  refine ⟨_,mul_pos hs hc,fun v hv => outer_single (paste_preserving hB.toIsPreBrownianReal 1)
    _ _ hc.le (Eventually.of_forall fun f h => ?_)⟩
  have he := norm_sub_le (v+z) z
  rw [add_sub_cancel_right] at he
  have hw : ‖v + X f 1‖ ≤ D := (norm_add_le _ _).trans (by linarith [h.1 1 one_mem_I_unit])
  refine (hf _ hw).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg h'
  exact build_paid hρ hD hL hv h h' hg

lemma seed (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hn : ¬∀ᵐ f ∂P.prod P, vacant f) :
    ∃ B m p : ℝ, 1 < B ∧ 0 < m ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ u : ℂ, ‖u‖ = 1 → p ≤ (P.prod P).real (paid u B m) := by
  obtain ⟨z,ρ,L,m,hρ,hL,hm,hs⟩ := stock_exists hB hn
  let D := ‖z‖ + L + ρ + 1
  have hd : 1 < D := by unfold D; linarith [norm_nonneg z]
  obtain ⟨c,hc,hc'⟩ := centered hB hρ hL hm (show ‖z‖ + L + ρ ≤ D by unfold D; linarith) hs
  obtain ⟨a,p,hp,hs'⟩ := steer hB.toIsPreBrownianReal (show 0 < D by linarith)
    (show 0 < ρ/16 by positivity)
  refine ⟨5*D,m,min (p*c) 1,by linarith,hm,lt_min (mul_pos hp hc) zero_lt_one,
    min_le_right _ _,fun u hu => ?_⟩
  let w := -z-u
  have hw : ‖w‖ ≤ D := (norm_sub_le _ _).trans (by rw [norm_neg,hu]; unfold D; linarith)
  refine (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right (hs' _ hw) hc.le).trans
    (outer_single (paste_preserving hB.toIsPreBrownianReal a) _ _ hc.le ?_))
  refine Eventually.of_forall fun f hf => ?_
  have he : ‖u + X f a + z‖ ≤ ρ/16 := by
    rw [show u + X f a + z = X f a - w by unfold w; abel]; exact hf.1
  refine (hc' _ he).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg h'
  refine paid_move a.2 ?_ ?_ h'
  · intro s hss
    rw [X_paste_before hss.2]
    exact (travel_bound hf _ hss).trans_lt (by unfold D at *; linarith [norm_nonneg z])
  intro s hss
  exact (congrArg (u + ·) (X_paste_after (t := a) hss f g hg)).trans (add_assoc _ _ _).symm

end
end Conjectures.BrownianBuriedPoints.ClockAux
