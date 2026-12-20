import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Backward
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Inbound

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

variable {A : Set ℂ} {y z k : ℂ} {a b c u t d r : ℝ} {f g : Ω}

lemma hits_band (hc : IsPreconnected A) (hy : y ∈ A) (hz : z ∈ A)
    (hk : k ≠ 0) (hfar : ‖k‖/10 ≤ dist z y)
    (hb : containsBand (1/50000) (1/10) ((fun s => X g s-1) '' Icc 0 t)) :
    ∃ s ∈ Icc 0 t, y + k*(X g s-1) ∈ A := by
  let φ (w : ℂ) := (w-y)/k
  have hm : IsPreconnected (φ '' A) := hc.image φ (by unfold φ; fun_prop)
  have hlo : ‖φ y‖ ≤ 1/50000 := by simp [φ]
  have hhi : 1/10 ≤ ‖φ z‖ := by
    rw [show φ z = (z-y)/k from rfl,norm_div,le_div_iff₀ (norm_pos_iff.mpr hk),← dist_eq_norm]
    linarith
  obtain ⟨C,hC,hb',_⟩ := hb
  obtain ⟨p,⟨w,hw,he⟩,hp⟩ := hb'.2 _ hm _ (mem_image_of_mem φ hy) hlo _
    (mem_image_of_mem φ hz) hhi
  obtain ⟨s,hs,hs'⟩ := hC hp
  refine ⟨s,hs,?_⟩
  dsimp only at hs'
  rwa [hs',← he,show φ w = (w-y)/k from rfl,mul_div_cancel₀ _ hk,add_sub_cancel]

lemma unscale (hd : 0 < d) {s : ℝ} (hs : s ∈ Icc (c+d*u) (c+d*t)) :
    ∃ x ∈ Icc u t, s = c+d*x := by
  refine ⟨(s-c)/d,⟨(le_div_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_⟩,?_⟩
  · linarith [hs.1]
  · linarith [hs.2]
  rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel]

/- The cut is separated from the entire incoming trace and its terminal
portion is contained in a small disk around the nearest target point. -/
set_option maxHeartbeats 600000 in
lemma scaled_trial (hc : IsPreconnected A) (hy : y ∈ A) (hz : z ∈ A)
    (hk : k ≠ 0) (hfar : ‖k‖/10 ≤ dist z y) (ha : a ≤ c)
    (hprev : ∀ x ∈ Icc a c, ∀ w ∈ A, ‖k‖ ≤ dist (X f x) w)
    (he : y = X f c + k) (hd : 0 < d)
    (hpath : ∀ s, 0 ≤ s → X f (c+d*s) = X f c + k*X g s) (hg : g ∈ inbound)
    (hfirst : IsLeast {s | a ≤ s ∧ X f s ∈ A} b) (hr : 2 * ‖k‖ ≤ r) :
    ¬ rough f a b r := by
  obtain ⟨t,u,hu,hcut,hl,hh,hb⟩ := hg
  have hk' := norm_pos_iff.mpr hk
  have hU : c+d*u < b := by
    by_contra! hle
    have hmem := hfirst.1.2
    rcases le_total b c with h|h
    · have hle' := hprev b ⟨hfirst.1.1,h⟩ _ hmem
      rw [dist_self] at hle'
      exact hk'.not_ge hle'
    obtain ⟨s,hs,hs'⟩ := unscale (c := c) (u := 0) hd
      (show b ∈ Icc (c+d*0) (c+d*u) from ⟨by simpa using h,hle⟩)
    have hm := hprev c ⟨ha,le_rfl⟩ _ hmem
    rw [hs',hpath _ hs.1,dist_self_add_right,norm_mul] at hm
    exact hm.not_gt (mul_lt_of_lt_one_right hk' ((hl s hs).trans_lt (by norm_num)))
  have hT : b ≤ c+d*t := by
    obtain ⟨s,hs,hs'⟩ := hits_band hc hy hz hk hfar hb
    have hw : X f (c+d*s) ∈ A := by
      rw [hpath _ hs.1]
      rwa [he,mul_sub,mul_one,add_assoc,add_sub_cancel] at hs'
    exact (hfirst.2 ⟨ha.trans (le_add_of_nonneg_right (mul_nonneg hd.le hs.1)),hw⟩).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hd.le) _)
  have hsuf (s : ℝ) (hs : s ∈ Icc (c+d*u) b) : dist (X f s) y < ‖k‖ := by
    obtain ⟨x,hx,rfl⟩ := unscale hd (show s ∈ Icc (c+d*u) (c+d*t) from
      ⟨hs.1,hs.2.trans hT⟩)
    rw [hpath _ (hu.1.trans hx.1),he,dist_add_left,dist_eq_norm,
      ← mul_sub_one,norm_mul]
    exact mul_lt_of_lt_one_right hk' (hh x hx)
  have hbn : bottleneck f a (c+d*u) b := by
    intro x hx w hw hEq
    rcases le_total x c with h|h
    · have hlt := hsuf w hw
      rw [← hEq] at hlt
      exact False.elim (hlt.not_ge (hprev _ ⟨hx.1,h⟩ _ hy))
    obtain ⟨p,hp,rfl⟩ := unscale (c := c) (u := 0) hd
      (show x ∈ Icc (c+d*0) (c+d*u) from ⟨by simpa using h,hx.2⟩)
    obtain ⟨q,hq,rfl⟩ := unscale hd (show w ∈ Icc (c+d*u) (c+d*t) from
      ⟨hw.1,hw.2.trans hT⟩)
    rw [hpath _ hp.1,hpath _ (hu.1.trans hq.1)] at hEq
    obtain ⟨rfl,rfl⟩ := hcut p hp q hq (mul_left_cancel₀ hk (add_left_cancel hEq))
    exact ⟨rfl,rfl⟩
  refine hbn.smooth hU (lt_of_lt_of_le (by positivity) hr) ?_
  intro s hs
  have hs' := hsuf s hs
  have hb' := hsuf b ⟨hU.le,le_rfl⟩
  rw [dist_comm (X f s)] at hs'
  linarith only [hr,dist_triangle (X f b) y (X f s),hs',hb']

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
