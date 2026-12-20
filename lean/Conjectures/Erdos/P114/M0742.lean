import Conjectures.Erdos.P114.M0740
noncomputable section
open Polynomial Complex Real MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem cubic_circle_parameter_half_bound (ζ b q v : ℂ) (σ : ℝ)
    (hζ : ζ≠0) (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hqn : ‖q‖=1) (hv : ‖v‖=1) (hvi : v.im≠0) (hvr : 0≤v.re)
    (hv2 : v^2=q*(σ:ℂ)) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*
      (ENNReal.ofReal (‖q^2-1‖/‖1-q*(σ*t^2:ℝ)‖^2)*
        inverseSpeed (cubicNormalPolynomial ζ b)
          (unitCircleRealParameter q (σ*t^2:ℝ))))≤
      ENNReal.ofReal ((2*‖ζ‖/3)*
        ∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v.re*Real.cos t)) := by
  have hv1 : v.re<1 := by
    have hn := unit_norm_coordinates v hv
    nlinarith [sq_pos_of_ne_zero hvi]
  calc
    _≤∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((2*‖ζ‖/3)*cubicRayMajorant v.re t) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      rw [←mul_assoc,←ENNReal.ofReal_mul (le_of_lt (mul_pos (by norm_num) ht))]
      exact cubic_ray_inverse_speed_bound ζ b q v σ t hζ hq hprod hqn hv hvi hvr hv2 ht
    _=ENNReal.ofReal (2*‖ζ‖/3)*
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (cubicRayMajorant v.re t) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤2*‖ζ‖/3)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _=_ := by
      rw [cubic_ray_lintegral v.re hvr hv1,←ENNReal.ofReal_mul (by positivity : 0≤2*‖ζ‖/3)]
theorem cubic_comparison_integral_nonneg (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    0≤∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (c*Real.cos t) := by
  rw [←cubic_ray_interval_integral c hc hc1]
  apply mul_nonneg (by norm_num)
  exact intervalIntegral.integral_nonneg (by norm_num)
    (fun t _ => cubicRayMajorant_nonneg c t hc hc1)
theorem cubic_normal_length_le_two_integrals (ζ b q v₁ v₂ : ℂ)
    (hζ : ζ≠0) (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hqn : ‖q‖=1) (hqi : q.im≠0)
    (hvp : ‖v₁‖=1) (hvm : ‖v₂‖=1)
    (hvip : v₁.im≠0) (hvim : v₂.im≠0)
    (hvrp : 0≤v₁.re) (hvrm : 0≤v₂.re)
    (hv2p : v₁^2=q) (hv2m : v₂^2= -q) :
    length (cubicNormalPolynomial ζ b)≤
      ENNReal.ofReal ((2*‖ζ‖/3)*
        ((∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v₁.re*Real.cos t))+
         (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v₂.re*Real.cos t)))) := by
  have hdeg := (cubicNormalPolynomial_normalization ζ b).2.1
  rw [length_eq_real_circle_parameter_integral _ (by rw [hdeg]; norm_num) q hqn hqi,
    lintegral_real_square_halves]
  have hp := cubic_circle_parameter_half_bound ζ b q v₁ 1 hζ hq hprod hqn hvp hvip hvrp
    (by simpa using hv2p)
  have hm := cubic_circle_parameter_half_bound ζ b q v₂ (-1) hζ hq hprod hqn hvm hvim hvrm
    (by simpa using hv2m)
  simp only [one_mul,neg_one_mul] at hp hm
  have hpn : 0≤(2*‖ζ‖/3)*
      (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v₁.re*Real.cos t)) := by
    apply mul_nonneg (by positivity)
    apply cubic_comparison_integral_nonneg _ hvrp
    nlinarith [unit_norm_coordinates v₁ hvp,sq_pos_of_ne_zero hvip]
  have hmn : 0≤(2*‖ζ‖/3)*
      (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (v₂.re*Real.cos t)) := by
    apply mul_nonneg (by positivity)
    apply cubic_comparison_integral_nonneg _ hvrm
    nlinarith [unit_norm_coordinates v₂ hvm,sq_pos_of_ne_zero hvim]
  have hadd := add_le_add hp hm
  rw [←ENNReal.ofReal_add hpn hmn,←mul_add] at hadd
  exact hadd
end EHP
