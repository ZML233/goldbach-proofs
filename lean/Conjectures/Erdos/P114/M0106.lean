import Conjectures.Erdos.P114.M0035
import Mathlib.Analysis.Calculus.FDeriv.Analytic
section
noncomputable section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real
namespace EHP
set_option maxHeartbeats 8000000 in
theorem moving_evaluation_hasDerivAt
    (f g : ℂ → ℂ → ℂ) (y y' : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (β : ℂ) (hβ : β ∈ U) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) (closedBall (y β) ρ))
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) (closedBall (y β) ρ))
    (hft : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, HasDerivAt (fun u => f u w) (g t w) t)
    (hy : ∀ t ∈ U, HasDerivAt y (y' t) t)
    (hysmall : ∀ t ∈ U, ‖y t - y β‖ ≤ ρ / 2)
    (Bf Bg By : ℝ) (_hBf : 0 ≤ Bf) (_hBg : 0 ≤ Bg) (hBy : 0 ≤ By)
    (hfb : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, ‖f t w‖ ≤ Bf)
    (hgb : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, ‖g t w‖ ≤ Bg)
    (hyb : ∀ t ∈ U, ‖y' t‖ ≤ By) :
    HasDerivAt (fun t => f t (y t)) (g β (y β) + deriv (f β) (y β) * y' β) β := by
  let c := y β
  let A : ℂ → ℂ → ℂ := fun t w => (w - y t)⁻¹ * f t w
  let A' : ℂ → ℂ → ℂ := fun t w =>
    y' t / (w - y t) ^ 2 * f t w + (w - y t)⁻¹ * g t w
  have hhalf : 0 < ρ / 2 := by positivity
  have hsphere : sphere c |ρ| ⊆ closedBall c ρ := by rw [abs_of_pos hρ]; exact sphere_subset_closedBall
  have hden (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      ρ / 2 ≤ ‖w - y t‖ := by
    have hn : ‖w - c‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
    have H := norm_add_le (w - y t) (y t - c)
    rw [sub_add_sub_cancel] at H
    have Hsmall := hysmall t ht
    change ‖y t - c‖ ≤ ρ / 2 at Hsmall
    linarith
  have hne (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) : w - y t ≠ 0 :=
    norm_pos_iff.mp (hhalf.trans_le (hden t ht w hw))
  have hAc (t : ℂ) (ht : t ∈ U) : ContinuousOn (A t) (sphere c |ρ|) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (hne t ht)).mul
      ((hf t ht).continuousOn.mono hsphere)
  have hA'c (t : ℂ) (ht : t ∈ U) : ContinuousOn (A' t) (sphere c |ρ|) :=
    ((continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero 2 (hne t ht w hw))).mul
        ((hf t ht).continuousOn.mono hsphere)).add
      (((continuousOn_id.sub continuousOn_const).inv₀ (hne t ht)).mul
        ((hg t ht).continuousOn.mono hsphere))
  have hAd (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      HasDerivAt (fun u => A u w) (A' t w) t := by
    simpa only [A, A', Pi.inv_apply, neg_neg] using!
      (((hy t ht).const_sub w).inv (hne t ht w hw)).mul (hft t ht w (hsphere hw))
  have hAb (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      ‖A' t w‖ ≤ By / (ρ / 2) ^ 2 * Bf + (ρ / 2)⁻¹ * Bg := by
    have hdenw := hden t ht w hw
    have hfw := hfb t ht w (hsphere hw)
    have hgw := hgb t ht w (hsphere hw)
    have hyw := hyb t ht
    calc
      ‖A' t w‖ ≤ ‖y' t / (w - y t) ^ 2 * f t w‖ + ‖(w - y t)⁻¹ * g t w‖ := norm_add_le _ _
      _ = ‖y' t‖ / ‖w - y t‖ ^ 2 * ‖f t w‖ + ‖w - y t‖⁻¹ * ‖g t w‖ := by
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_inv]
      _ ≤ _ := by gcongr
  have H := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := A) (F' := A') (c := c) (R := ρ)
    (bound := fun _ => By / (ρ / 2) ^ 2 * Bf + (ρ / 2)⁻¹ * Bg)
    (s := U) (hU.mem_nhds hβ) (by
      filter_upwards [hU.mem_nhds hβ] with t ht
      exact ((hAc t ht).comp_continuous (continuous_circleMap c ρ)
        (circleMap_mem_sphere' c ρ)).aestronglyMeasurable)
    (hAc β hβ).circleIntegrable'
    (((hA'c β hβ).comp_continuous (continuous_circleMap c ρ)
      (circleMap_mem_sphere' c ρ)).aestronglyMeasurable)
    (fun w hw t ht => hAb t ht w hw) (circleIntegrable_const _ c ρ)
    (fun w hw t ht => hAd t ht w hw)
  let C : ℂ := 2 * (Real.pi : ℂ) * I
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  have hIf (t : ℂ) (ht : t ∈ U) : (∮ w in C(c, ρ), A t w) = C * f t (y t) := by
    have hyinside : y t ∈ ball c ρ := by
      simp only [mem_ball, dist_eq_norm]
      exact (hysmall t ht).trans_lt (by linarith)
    simpa only [A, C, smul_eq_mul] using (hf t ht).differentiableOn.circleIntegral_sub_inv_smul hyinside
  have hkernel : ContinuousOn (fun w : ℂ => 1 / (w - c) ^ 2) (sphere c |ρ|) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero 2 (hne β hβ w hw))
  have hI2 : (∮ w in C(c, ρ), (1 / (w - c) ^ 2) * f β w) = C * deriv (f β) c := by
    simpa only [C, smul_eq_mul] using (hf β hβ).differentiableOn.deriv_eq_smul_circleIntegral hρ
  have hIg : (∮ w in C(c, ρ), (w - c)⁻¹ * g β w) = C * g β c := by
    simpa only [C, smul_eq_mul] using (hg β hβ).differentiableOn.circleIntegral_sub_inv_smul (mem_ball_self hρ)
  have hI' : (∮ w in C(c, ρ), A' β w) = C * (g β c + deriv (f β) c * y' β) := by
    have he : A' β = fun w => y' β * ((1 / (w - c) ^ 2) * f β w) + (w - c)⁻¹ * g β w := by
      funext w
      dsimp only [A', c]
      ring
    rw [he, circleIntegral.integral_add]
    · rw [circleIntegral.integral_const_mul, hI2, hIg]
      ring
    · exact (continuousOn_const.mul (hkernel.mul ((hf β hβ).continuousOn.mono hsphere))).circleIntegrable'
    · exact (((continuousOn_id.sub continuousOn_const).inv₀ (hne β hβ)).mul
        ((hg β hβ).continuousOn.mono hsphere)).circleIntegrable'
  have Hd := H.2.const_mul C⁻¹
  rw [hI', ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at Hd
  apply Hd.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hβ] with t ht
  rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
end EHP
end
end
section
noncomputable section
open Metric Set Filter
open scoped Topology
namespace EHP
theorem parameter_chain_rule (f g : ℂ → ℂ → ℂ) (U V : Set ℂ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) V)
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) V)
    (hft : ∀ t ∈ U, ∀ z ∈ V, HasDerivAt (fun u => f u z) (g t z) t)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ V, ‖f t z‖ ≤ Bf ∧ ‖g t z‖ ≤ Bg)
    (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y U) (hyV : MapsTo y U V)
    (β : ℂ) (hβ : β ∈ U) :
    HasDerivAt (fun t => f t (y t)) (g β (y β) + deriv (f β) (y β) * deriv y β) β := by
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds (hyV hβ))
  obtain ⟨s, hs, Bf, Bg, hB⟩ := hbound β hβ
  have hclose : ∀ᶠ t in 𝓝 β, y t ∈ ball (y β) (ρ / 2) :=
    (hy β hβ).continuousAt.tendsto.eventually (ball_mem_nhds (y β) (half_pos hρ))
  have hdclose : ∀ᶠ t in 𝓝 β, deriv y t ∈ ball (deriv y β) 1 :=
    (hy.deriv β hβ).continuousAt.tendsto.eventually (ball_mem_nhds (deriv y β) (show (0:ℝ)<1 by norm_num))
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem hs (inter_mem (hU.mem_nhds hβ) (inter_mem hclose hdclose)))
  have hsubU : ball β r ⊆ U := fun t ht => (hrsub ht).2.1
  apply moving_evaluation_hasDerivAt f g y (deriv y) (ball β r) isOpen_ball β
    (mem_ball_self hr) ρ hρ
    (fun t ht => (hf t (hsubU ht)).mono hρV)
    (fun t ht => (hg t (hsubU ht)).mono hρV)
    (fun t ht w hw => hft t (hsubU ht) w (hρV hw))
    (fun t ht => (hy t (hsubU ht)).differentiableAt.hasDerivAt)
    (fun t ht => by
      have H : y t ∈ ball (y β) (ρ / 2) := (hrsub ht).2.2.1
      exact (show ‖y t - y β‖ < ρ / 2 from by simpa only [mem_ball, dist_eq_norm] using H).le)
    (max Bf 0) (max Bg 0) (‖deriv y β‖ + 1)
    (le_max_right _ _) (le_max_right _ _) (by positivity)
    (fun t ht w hw => ((hB t (hrsub ht).1 w (hρV hw)).1).trans (le_max_left _ _))
    (fun t ht w hw => ((hB t (hrsub ht).1 w (hρV hw)).2).trans (le_max_left _ _))
  intro t ht
  have H : ‖deriv y t - deriv y β‖ < 1 := by
    have H : deriv y t ∈ ball (deriv y β) 1 := (hrsub ht).2.2.2
    simpa only [mem_ball, dist_eq_norm] using H
  exact (norm_le_norm_sub_add (deriv y t) (deriv y β)).trans (by linarith)
theorem parameter_composition_analytic (f g : ℂ → ℂ → ℂ) (U V : Set ℂ)
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) V)
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) V)
    (hft : ∀ t ∈ U, ∀ z ∈ V, HasDerivAt (fun u => f u z) (g t z) t)
    (hbound : ∀ β ∈ U, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ V, ‖f t z‖ ≤ Bf ∧ ‖g t z‖ ≤ Bg)
    (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y U) (hyV : MapsTo y U V) :
    AnalyticOnNhd ℂ (fun t => f t (y t)) U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro β hβ
  exact (parameter_chain_rule f g U V hU hV hf hg hft hbound y hy hyV β hβ
    ).differentiableAt.differentiableWithinAt
end EHP
end
end
