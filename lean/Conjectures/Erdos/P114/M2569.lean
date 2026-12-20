import Conjectures.Erdos.P114.M2499
import Conjectures.Erdos.P114.M0762
import Conjectures.Erdos.P114.M0055
import Conjectures.Erdos.P114.M0630
import Conjectures.Erdos.P114.M0667
import Conjectures.Erdos.P114.M0699
section
noncomputable section
namespace EHP
theorem quartic_small_factor_bound (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72) :
    seriesPerturbationFactor (τ*(5/2)) ≤ (87/2500:ℝ)+(87/2500:ℝ)^2 := by
  have hq0 : 0 ≤ τ*(5/2) := by positivity
  have hq : τ*(5/2) ≤ 5/144 := by linarith
  have hd0 : 0 ≤ 1-(τ*(5/2))^2 := by nlinarith
  have hsq := Real.sq_sqrt hd0
  have hd : (999/1000:ℝ) ≤ Real.sqrt (1-(τ*(5/2))^2) := by
    nlinarith [Real.sqrt_nonneg (1-(τ*(5/2))^2)]
  have hdpos : 0 < Real.sqrt (1-(τ*(5/2))^2) := lt_of_lt_of_le (by norm_num) hd
  have he : τ*(5/2)/Real.sqrt (1-(τ*(5/2))^2) ≤ 87/2500 := by
    apply (div_le_iff₀ hdpos).mpr
    linarith
  have he0 : 0 ≤ τ*(5/2)/Real.sqrt (1-(τ*(5/2))^2) := by positivity
  unfold seriesPerturbationFactor
  nlinarith
theorem quartic_inner_scale_bound : (5/4:ℝ)^(1/4:ℝ) ≤ 53/50 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← Real.rpow_natCast ((5/4:ℝ)^(1/4:ℝ)) 4,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤5/4)]
  norm_num
theorem quartic_bounded_error_endpoint (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72) :
    seriesPerturbationFactor (τ*(5/2))*
        (mobiusUniversalBound 4*(5/4:ℝ)^(1/4:ℝ)/(1-(1/4:ℝ))) +
      (1+(1/4:ℝ))*τ^2*(5/2:ℝ)^(2+(1/4:ℝ))/(2+(1/4:ℝ)) ≤ 3/5 := by
  have hM : mobiusUniversalBound 4*(5/4:ℝ)^(1/4:ℝ)/(1-(1/4:ℝ)) ≤
      (2353/200:ℝ)*(53/50)/(3/4) := by
    rw [show 1-(1/4:ℝ) = 3/4 by norm_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul quartic_universal_rational_bound quartic_inner_scale_bound
      (Real.rpow_nonneg (by norm_num : (0:ℝ)≤5/4) _) (by norm_num)
  have hM0 : 0 ≤ mobiusUniversalBound 4*(5/4:ℝ)^(1/4:ℝ)/(1-(1/4:ℝ)) := by
    apply div_nonneg (mul_nonneg (mobiusUniversalBound_nonneg 4 (by norm_num)) (by positivity))
    norm_num
  have hfirst := mul_le_mul (quartic_small_factor_bound τ hτ hsmall) hM hM0 (by positivity)
  have hp : (5/2:ℝ)^(2+(1/4:ℝ)) ≤ 8 := by
    have he : (5/2:ℝ)^(2+(1/4:ℝ)) = (5/2:ℝ)*(5/2:ℝ)^(5/4:ℝ) := by
      calc
        _ = (5/2:ℝ)^((1:ℝ)+5/4) := by norm_num
        _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ)<5/2), Real.rpow_one]
    rw [he]
    nlinarith [quartic_cutoff_rpow_bound]
  have ht : τ^2 ≤ (1/72:ℝ)^2 := pow_le_pow_left₀ hτ hsmall 2
  have hsecond : (1+(1/4:ℝ))*τ^2*(5/2:ℝ)^(2+(1/4:ℝ))/(2+(1/4:ℝ)) ≤
      (1+(1/4:ℝ))*(1/72:ℝ)^2*8/(2+(1/4:ℝ)) := by
    gcongr
  norm_num at hfirst hsecond ⊢
  linarith
theorem quartic_outer_scale_bound : (5/2:ℝ)^(1/4:ℝ) ≤ 63/50 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← Real.rpow_natCast ((5/2:ℝ)^(1/4:ℝ)) 4,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤5/2)]
  norm_num
theorem quartic_negative_scale_bound : (5/2:ℝ)^(-(3/4:ℝ)) ≤ 63/125 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← Real.rpow_natCast ((5/2:ℝ)^(-(3/4:ℝ))) 4,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤5/2)]
  norm_num [Real.rpow_neg, Real.rpow_natCast]
theorem quartic_real_tail_error_endpoint (τ E : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72)
    (_hE0 : 0 ≤ E) (hE : E ≤ 7/8) :
    (4*(Real.sqrt E*(5/2:ℝ)^(1/4:ℝ)*(2/3)^2/((2-(1/4:ℝ))*Real.sqrt (1-(2/3:ℝ)^4)))+
      2*(2*E*(5/3:ℝ)^(4*(1/4:ℝ))*(5/2:ℝ)^(-3*(1/4:ℝ))/
        (3*(1/4:ℝ)*(1-(2/3:ℝ)^4))))*τ/((2/5:ℝ)-τ) ≤ 9/40 := by
  have hH : Real.sqrt E ≤ 15/16 :=
    (Real.sqrt_le_sqrt hE).trans quartic_sqrt_energy_bound
  have hroot : (179/200:ℝ) ≤ Real.sqrt (1-(2/3:ℝ)^4) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤1-(2/3:ℝ)^4),
      Real.sqrt_nonneg (1-(2/3:ℝ)^4)]
  have hrootpos : 0 < Real.sqrt (1-(2/3:ℝ)^4) := lt_of_lt_of_le (by norm_num) hroot
  have hA : Real.sqrt E*(5/2:ℝ)^(1/4:ℝ)*(2/3)^2/
      ((2-(1/4:ℝ))*Real.sqrt (1-(2/3:ℝ)^4)) ≤ 27/80 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hrootpos)).mpr
    have hm := mul_le_mul hH quartic_outer_scale_bound (by positivity) (by norm_num)
    nlinarith
  have hB : 2*E*(5/3:ℝ)^(4*(1/4:ℝ))*(5/2:ℝ)^(-3*(1/4:ℝ))/
      (3*(1/4:ℝ)*(1-(2/3:ℝ)^4)) ≤ 49/20 := by
    norm_num only [show 4*(1/4:ℝ) = 1 by norm_num, Real.rpow_one,
      show -3*(1/4:ℝ) = -(3/4:ℝ) by norm_num]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<65/108)).mpr
    have hm := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤2))
        (by norm_num : (0:ℝ)≤5/3))
      quartic_negative_scale_bound (by positivity) (by norm_num)
    norm_num at hm
    linarith
  have hd : 0 < (2/5:ℝ)-τ := by linarith
  apply (div_le_iff₀ hd).mpr
  have hb := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤4))
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤2))) hτ
  norm_num at hb ⊢
  linarith
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem quartic_universal_energy_nonneg :
    0 ≤ mobiusUniversalBound 4/(2*Real.pi)-1 := by
  have hp := Real.pi_pos
  have hbeta := realBetaIntegral_pos (3/8) (3/8) (by norm_num) (by norm_num)
  have he : mobiusUniversalBound 4/(2*Real.pi)-1 = 4/realBetaIntegral (3/8) (3/8) := by
    rw [mobiusUniversalBound_beta 4 (by norm_num)]
    norm_num only [Nat.cast_ofNat, show (1-(4:ℝ)⁻¹)/2 = 3/8 by norm_num]
    field_simp
    ring
  rw [he]
  positivity
theorem quartic_bounded_interval_comparison (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72) :
    ((μH[1] ((F ((τ : ℂ)*I)).eval ⁻¹'
        (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Icc (-5/2) (5/2))))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Icc (-5/2) (5/2))))).toReal) -
    ((μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-5/2) (5/2)))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹' (Complex.ofReal '' Icc (-5/2) (5/2)))).toReal) ≤ 3/5 := by
  have hb := bounded_interval_relative_length_comparison 4 (by norm_num) F hF hder hcv
    (5/2) τ (by norm_num) hτ (by linarith)
  have he := quartic_bounded_error_endpoint τ hτ hsmall
  norm_num at hb he ⊢
  linarith only [hb, he]
theorem quartic_straight_tail_comparison (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72) :
    (∫ r in Ioi (5/2:ℝ), twoRayRelativeDensity (F ((τ:ℂ)*I)) r) -
      (∫ r in Ioi (5/2:ℝ), twoRayRelativeDensity (F 0) r) ≤ 9/40 := by
  have hsub : ball (0:ℂ) (2/5:ℝ) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hnorm : ‖(τ:ℂ)*I‖ = τ := by simp [abs_of_nonneg hτ]
  have hb := mobius_straight_tail_comparison 4 (by norm_num) F (2/5) (5/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩)
    (hF 0 (mem_ball_self zero_lt_one)).2.2
    (fun j β hβ => hder j β (hsub hβ)) hcv ((τ:ℂ)*I) (by rw [hnorm]; linarith)
  dsimp only at hb
  rw [hnorm] at hb
  have he := quartic_real_tail_error_endpoint τ (mobiusUniversalBound 4/(2*Real.pi)-1)
    hτ hsmall quartic_universal_energy_nonneg quartic_universal_energy_bound
  norm_num at hb he ⊢
  linarith only [hb, he]
end EHP
end
end
