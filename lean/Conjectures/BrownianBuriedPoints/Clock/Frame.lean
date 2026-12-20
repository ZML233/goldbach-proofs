import Conjectures.BrownianBuriedPoints.Clock.Steering
import Conjectures.BrownianBuriedPoints.Clock.Stock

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

def finish (w : ℂ) (D ρ : ℝ) := {g : Ω | ∃ t : ℝ, 0 ≤ t ∧
  (∀ u ∈ Icc 0 t, ‖w + X g u‖ < 5*D) ∧
  ∃ σ ∈ Icc (3*ρ/4) (5*ρ/4), fence σ (trace w g t)}

variable {P : Measure F} [IsProbabilityMeasure P] {D ρ σ m L : ℝ}
  {v w z : ℂ} {f g : Ω}

lemma finish_prob (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (lock : Lock (P.prod P)) (hr : 0 < ρ) (hrD : ρ ≤ D) :
    ∃ p : ℝ, 0 < p ∧ ∀ w : ℂ, ‖w‖ ≤ D → p ≤ (P.prod P).real (finish w D ρ) := by
  have hd := hr.trans_le hrD
  obtain ⟨c,hc,_,htrial⟩ := trial_chance hB lock
  obtain ⟨a,p,hp,hs⟩ := steer hB.toIsPreBrownianReal (by positivity : 0 < 2*D) (by positivity : 0 < ρ/4)
  refine ⟨p*c,mul_pos hp hc,fun w hw => ?_⟩
  let y := (ρ:ℂ)-w
  have hy : ‖y‖ ≤ 2*D := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real,Real.norm_of_nonneg hr.le]; linarith)
  refine (mul_le_mul_of_nonneg_right (hs y hy) hc.le).trans
    (outer_single (paste_preserving hB.toIsPreBrownianReal a) _ _ hc.le ?_)
  refine Eventually.of_forall fun f hf => ?_
  let v := w + X f a
  have he : dist v (ρ:ℂ) ≤ ρ/4 := by
    rw [dist_eq_norm,show v-(ρ:ℂ) = X f a-y by unfold v y; abel]
    exact hf.1
  have hv₁ := norm_le_norm_add_dist v (ρ:ℂ)
  have hv₂ := norm_le_norm_add_dist (ρ:ℂ) v
  rw [Complex.norm_real,Real.norm_of_nonneg hr.le] at hv₁
  rw [Complex.norm_real,Real.norm_of_nonneg hr.le,dist_comm] at hv₂
  have hv : ‖v‖ ∈ Icc (3*ρ/4) (5*ρ/4) := ⟨by linarith,by linarith⟩
  have hv' : 0 < ‖v‖ := by linarith [hv.1]
  have hz : ‖v‖ < 2*‖v‖ := by linarith
  refine (htrial _ hv' v rfl).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,FiniteContactAux.reach hB hz] with g hg hh h
  let t := first (rim (2*‖v‖)) v g
  have he' : fence ‖v‖ (trace v g t) := h
  refine ⟨a+t,add_nonneg a.2 t.2,paste_stay hg ?_ ?_,‖v‖,hv,
    fence_mono _ (paste_late a w f hg t) he'⟩
  · intro s h'
    exact (travel_bound (v := w) hf _ h').trans_lt (by linarith)
  intro u hu
  exact (early hg hz hh u hu).trans_lt (by linarith [hv.2])

lemma inside_pocket (hr : 0 < ρ) (hv : ‖v+z‖ ≤ ρ/16)
    (hσ : σ ∈ Icc (3*ρ/4) (5*ρ/4))
    {S : Set ℂ} (hT : MapsTo (fun w => v+w) (T f 1) S)
    {x y : ℂ} (hx : 5*ρ ≤ dist x z) (hy : y ∈ RClass (T f 1) x ∩ ball z (ρ/16)) :
    pocket S σ (v+y) := by
  have he (u : ℂ) : dist (v+u) (v+z) = dist u z := dist_add_left _ _ _
  have h₁ := norm_le_norm_add_dist (v+y) (v+z)
  rw [he] at h₁
  have h₂ : dist x z ≤ ‖v+x‖ + ‖v+z‖ := by rw [← he x,dist_eq_norm]; exact norm_sub_le _ _
  exact ⟨by linarith [hσ.1,mem_ball.mp hy.2],v+x,by linarith [hσ.2],
    convey (by fun_prop) (add_right_injective _) hT hy.1⟩

lemma build_paid (hr : 0 < ρ) (hD : ‖z‖ + L + ρ ≤ D) (hL : 0 ≤ L)
    (hv : ‖v+z‖ ≤ ρ/16) (hf : f ∈ stock z ρ L m)
    (hg : g ∈ finish (v+X f 1) D ρ) (hg₀ : X g 0 = 0) :
    paste 1 f g ∈ paid v (5*D) m := by
  obtain ⟨ht,x,hx,hm⟩ := hf
  obtain ⟨t,ht₀,hb,σ,hσ,hf⟩ := hg
  let A := {u | u ∈ I_unit ∧ X f u ∈ RClass (T f 1) x ∩ ball z (ρ/16)}
  have hv' : ‖v‖ ≤ ‖z‖ + ρ/16 := by
    have h := norm_sub_le (v+z) z
    rw [add_sub_cancel_right] at h; linarith
  have hs : ∀ s ∈ Icc (0:ℝ) 1, ‖v+X f s‖ < 5*D := fun s h =>
    (norm_add_le _ _).trans_lt (by linarith [ht s h,norm_nonneg z])
  refine ⟨(1:ℝ≥0)+t,add_nonneg (1:ℝ≥0).2 ht₀,paste_stay hg₀ hs hb,σ,
    by linarith [hσ.1],by linarith [hσ.2,norm_nonneg z],
    fence_mono _ (paste_late 1 v f hg₀ t) hf,A,
    fun _ hu => ⟨hu.1.1,hu.1.2.trans (le_add_of_nonneg_right ht₀)⟩,hm,?_⟩
  intro u hu
  rw [X_paste_before (t := 1) hu.1.2]
  exact inside_pocket hr hv hσ (paste_before 1 _ _ _ ht₀) hx hu.2

end
end Conjectures.BrownianBuriedPoints.ClockAux
