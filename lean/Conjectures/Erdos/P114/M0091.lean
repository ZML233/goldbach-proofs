import Conjectures.Erdos.P114.M0010
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
section
noncomputable section
open Real Set MeasureTheory
open scoped Topology
namespace EHP
def betaGapIntegral (a : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, (1-u^2)^a / (1+u)
theorem betaGap_power_integrable (a : ℝ) (ha : -1 < a) :
    IntervalIntegrable (fun u : ℝ => (1-u^2)^a) volume 0 1 := by
  have h₁ : IntervalIntegrable (fun u : ℝ => (1-u)^a) volume 0 1 := by
    simpa using realBetaIntegral_convergent 1 (a+1) zero_lt_one (by linarith)
  have h₂ : ContinuousOn (fun u : ℝ => (1+u)^a) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    exact ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith [hu.1] : (1+u:ℝ) ≠ 0))).continuousWithinAt
  have hi := h₁.mul_continuousOn h₂
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi ⊢
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [← Real.mul_rpow (sub_nonneg.mpr hu.2.le) (by linarith [hu.1] : (0:ℝ) ≤ 1+u)]
  congr 1
  ring
theorem betaGap_quotient_integrable (a : ℝ) (ha : -1 < a) :
    IntervalIntegrable (fun u : ℝ => (1-u^2)^a/(1+u)) volume 0 1 := by
  simp only [div_eq_mul_inv]
  apply (betaGap_power_integrable a ha).mul_continuousOn
  rw [uIcc_of_le zero_le_one]
  exact (continuousOn_const.add continuousOn_id).inv₀
    (fun u hu => by change 1 + u ≠ 0; linarith [hu.1])
theorem beta_half_square_integral (a : ℝ) :
    realBetaIntegral (1/2) (1+a) = 2 * ∫ u in (0:ℝ)..1, (1-u^2)^a := by
  let g : ℝ → ℝ := fun t => t^((1/2:ℝ)-1)*(1-t)^a
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := 1) (g := g) (f := fun u : ℝ => u^2)
    (by fun_prop) (fun u _ => hd u) (fun u hu => by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
      linarith [hu.1])
  change (∫ u in (0:ℝ)..1, g (u^2) * (2*u)) = ∫ t in (0:ℝ)^2..(1:ℝ)^2, g t at he
  norm_num only [zero_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at he
  rw [realBetaIntegral, show (1:ℝ)+a-1 = a by ring]
  change (∫ t in (0:ℝ)..1, g t) = _
  rw [← he, ← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only [g]
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num, Real.rpow_neg (sq_nonneg u),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hu.1.le]
  field_simp [hu.1.ne']
theorem betaGap_integral_identity (a : ℝ) (ha : -1 < a) :
    (2*a+1) * (∫ u in (0:ℝ)..1, (1-u^2)^a) = 1+2*a*betaGapIntegral a := by
  let f : ℝ → ℝ := fun u => (1-u^2)^(a+1)/(1+u)
  have hc : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.div (g := fun u : ℝ => 1+u)
    · exact (continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const
        (fun _ _ => Or.inr (by linarith))
    · fun_prop
    · intro u hu
      change 1+u ≠ 0
      linarith [hu.1]
  have hf (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f (2*a*((1-u^2)^a/(1+u)) - (2*a+1)*(1-u^2)^a) u := by
    have hpos : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<1+u by linarith [hu.1])]
    have hden : 1+u ≠ 0 := by linarith [hu.1]
    have h₁ := ((hasDerivAt_pow 2 u).const_sub 1).rpow_const (p := a+1) (Or.inl hpos.ne')
    have h₂ := (hasDerivAt_id u).const_add 1
    convert! h₁.div h₂ hden using 1
    simp only [id_eq, add_sub_cancel_right, Real.rpow_add_one hpos.ne', Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one]
    field_simp [hden]
    ring
  have hi := betaGap_power_integrable a ha
  have hk := betaGap_quotient_integrable a ha
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hf
    ((hk.const_mul (2*a)).sub (hi.const_mul (2*a+1)))
  rw [intervalIntegral.integral_sub (hk.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  have hf₀ : f 0 = 1 := by simp [f]
  have hf₁ : f 1 = 0 := by simp [f, Real.zero_rpow (by linarith : a+1 ≠ 0)]
  rw [hf₀, hf₁] at he
  unfold betaGapIntegral
  linarith
end EHP
end
end
section
noncomputable section
namespace EHP
def betaGapValue (s : ℝ) : ℝ :=
  2*Real.pi * (Real.Gamma s / Real.Gamma ((1+s)/2)^2)
theorem betaGapValue_eq_beta (s : ℝ) (hs : -1 < s) (hs₀ : s ≠ 0) :
    betaGapValue s = (2:ℝ)^s * ((s+1)/s) * realBetaIntegral (1/2) (1+s/2) := by
  let b : ℝ := (1+s)/2
  have hb : 0<b := by dsimp [b]; linarith
  have hG := (Real.Gamma_pos_of_pos hb).ne'
  have h₂ := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) s).ne'
  have hd := Real.Gamma_mul_Gamma_add_half b
  rw [show b+1/2=1+s/2 by dsimp [b]; ring,
    show 2*b=s+1 by dsimp [b]; ring,
    show 1-(s+1) = -s by ring, Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    Real.Gamma_add_one hs₀] at hd
  have hfactor : (2:ℝ)^s * Real.Gamma (1+s/2) =
      s*Real.Gamma s*Real.sqrt Real.pi / Real.Gamma b := by
    apply (eq_div_iff hG).mpr
    calc
      _ = (Real.Gamma b * Real.Gamma (1+s/2))*(2:ℝ)^s := by ring
      _ = _ := by rw [hd]; field_simp
  rw [realBetaIntegral_eq_gamma _ _ (by norm_num) (by linarith),
    Real.Gamma_one_half_eq, show 1/2+(1+s/2)=b+1 by dsimp [b]; ring,
    Real.Gamma_add_one hb.ne']
  change 2*Real.pi*(Real.Gamma s/Real.Gamma b^2)=_
  calc
    _ = (s+1)/s * (Real.sqrt Real.pi/(b*Real.Gamma b)) *
        (s*Real.Gamma s*Real.sqrt Real.pi/Real.Gamma b) := by
      rw [show s+1=2*b by dsimp [b]; ring]
      nth_rw 1 [← Real.sq_sqrt Real.pi_pos.le]
      field_simp [hG,hs₀,hb.ne']
    _ = _ := by rw [← hfactor]; ring
end EHP
end
end
section
noncomputable section
open Set MeasureTheory
namespace EHP
theorem betaGapValue_regularized (s : ℝ) (hs : -1<s) (hs₀ : s≠0) :
    betaGapValue s = (2:ℝ)^s * (2/s + 2*betaGapIntegral (s/2)) := by
  rw [betaGapValue_eq_beta s hs hs₀, beta_half_square_integral]
  have h := betaGap_integral_identity (s/2) (by linarith)
  rw [show 2*(s/2)=s by ring] at h
  calc
    _ = (2:ℝ)^s * (2/s * ((s+1)*(∫ u in (0:ℝ)..1, (1-u^2)^(s/2)))) := by ring
    _ = _ := by rw [h]; field_simp
theorem betaGapIntegral_zero : betaGapIntegral 0 = Real.log 2 := by
  calc
    _ = ∫ u in (0:ℝ)..1, (1+u)⁻¹ := by simp only [betaGapIntegral, Real.rpow_zero, one_div]
    _ = ∫ t in (1:ℝ)..2, t⁻¹ := by
      simpa only [add_zero, one_add_one_eq_two] using
        intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1) (fun t : ℝ => t⁻¹) 1
    _ = _ := by rw [integral_inv_of_pos (by norm_num) (by norm_num), div_one]
theorem betaGapIntegral_pair_lower (x : ℝ) (hx : 0<x) (hx₁ : x<1) :
    2*Real.log 2 ≤ (2:ℝ)^x*betaGapIntegral (x/2) + (2:ℝ)^(-x)*betaGapIntegral (-x/2) := by
  rw [← betaGapIntegral_zero]
  unfold betaGapIntegral
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have h₁ := (betaGap_quotient_integrable (x/2) (by linarith)).const_mul ((2:ℝ)^x)
  have h₂ := (betaGap_quotient_integrable (-x/2) (by linarith)).const_mul ((2:ℝ)^(-x))
  rw [← intervalIntegral.integral_add h₁ h₂]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((betaGap_quotient_integrable 0 (by norm_num)).const_mul 2) (h₁.add h₂)
  intro u hu
  have hden : 0 < 1+u := by linarith [hu.1]
  have hu₂ : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) hden]
  let A : ℝ := (2:ℝ)^x*(1-u^2)^(x/2)
  have hA : 0<A := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hu₂ _)
  have hrec : (2:ℝ)^(-x)*(1-u^2)^(-x/2) = A⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_neg hu₂.le]
    simp [A, mul_comm]
  have ham : (2:ℝ) ≤ A + A⁻¹ := by
    calc
      _ ≤ (A^2+1)/A := (le_div_iff₀ hA).mpr (by nlinarith [sq_nonneg (A-1)])
      _ = _ := by field_simp
  simp only [Real.rpow_zero, ← mul_div_assoc, mul_one, ← add_div, hrec]
  exact div_le_div_of_nonneg_right ham hden.le
theorem betaGapValue_pair_gt (x : ℝ) (hx : 0<x) (hx₁ : x<1) :
    8*Real.log 2 < betaGapValue x + betaGapValue (-x) := by
  have H := Real.self_lt_sinh_iff.mpr (mul_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) hx)
  rw [Real.sinh_eq] at H
  have hm : 4*Real.log 2 < 2/x*((2:ℝ)^x - (2:ℝ)^(-x)) := by
    rw [div_mul_eq_mul_div, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_neg]
    apply (lt_div_iff₀ hx).mpr
    linarith only [H]
  have hk := betaGapIntegral_pair_lower x hx hx₁
  calc
    _ < 2/x*((2:ℝ)^x-(2:ℝ)^(-x)) +
        2*((2:ℝ)^x*betaGapIntegral (x/2) + (2:ℝ)^(-x)*betaGapIntegral (-x/2)) := by
      linarith only [hm,hk]
    _ = _ := by
      rw [betaGapValue_regularized x (by linarith) hx.ne',
        betaGapValue_regularized (-x) (by linarith) (neg_ne_zero.mpr hx.ne')]
      ring
end EHP
end
end
