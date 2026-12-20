import Conjectures.Erdos.P114.M0647
import Conjectures.Erdos.P114.M0654
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace EHP
theorem octic_curved_start_bounds (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/790) :
    25/9≤curvedRayStart τ 3 ∧ curvedRayStart τ 3≤3 := by
  have hp : 0<Real.sqrt (1+(τ*3)^2) := by positivity
  have hsq := pow_le_pow_left₀ hτ.le ht 2
  have hd : Real.sqrt (1+(τ*3)^2) ≤ 27/25 := by
    nlinarith only [Real.sq_sqrt (show 0≤1+(τ*3)^2 by positivity),hsq,Real.sqrt_nonneg (1+(τ*3)^2)]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [hd]),
    (curvedRayStart_bounds τ 3 hτ (by norm_num) (by linarith)).2.1⟩
theorem octic_bounded_error_endpoint (τ : ℝ) (hτ : 0≤τ) (ht : τ≤1/790) :
    seriesPerturbationFactor (τ*3)*
        (mobiusUniversalBound 8*(3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ))) +
      (1+(1/8:ℝ))*τ^2*(3:ℝ)^(2+(1/8:ℝ))/(2+(1/8:ℝ)) ≤ 1/8 := by
  have ht2 := pow_le_pow_left₀ hτ ht 2
  have hrad : 0≤1-(τ*3)^2 := by nlinarith only [ht2]
  have hd : 19/20 ≤ Real.sqrt (1-(τ*3)^2) := by
    nlinarith only [Real.sq_sqrt hrad,Real.sqrt_nonneg (1-(τ*3)^2),ht2]
  have he : τ*3/Real.sqrt (1-(τ*3)^2) ≤ 1/250 := by
    apply (div_le_iff₀ (by linarith only [hd])).mpr
    linarith only [hd,ht]
  have ha : 0≤τ*3/Real.sqrt (1-(τ*3)^2) := by positivity
  have hef : seriesPerturbationFactor (τ*3) ≤ 1/250+(1/250:ℝ)^2 := by
    unfold seriesPerturbationFactor
    linarith only [he,pow_le_pow_left₀ ha he 2]
  have hU : mobiusUniversalBound 8 ≤ 20 := by
    have h := (div_le_iff₀ Real.two_pi_pos).mp
      (show mobiusUniversalBound 8/(2*Real.pi) ≤ 1+21263/10000 by linarith only [octic_universal_energy])
    linarith only [h,Real.pi_lt_d4]
  have hs : (3/2:ℝ)^(1/8:ℝ) ≤ 9/8 := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
    norm_num
  have hM : mobiusUniversalBound 8*(3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ)) ≤ 26 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<1-1/8)).mpr
    have h := mul_le_mul hU hs (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3/2) _) (by norm_num)
    linarith only [h]
  have hM0 : 0≤mobiusUniversalBound 8*(3/2:ℝ)^(1/8:ℝ)/(1-(1/8:ℝ)) :=
    div_nonneg (mul_nonneg (mobiusUniversalBound_nonneg 8 (by decide)) (by positivity)) (by norm_num)
  have hfirst := mul_le_mul hef hM hM0 (by norm_num)
  have hpow : (3:ℝ)^(2+(1/8:ℝ)) ≤ 27 := by
    calc
      _ ≤ (3:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hsecond := mul_le_mul ht2 hpow (by positivity) (by positivity)
  have hsecond' := mul_le_mul_of_nonneg_left hsecond
    (by norm_num : (0:ℝ)≤(1+1/8)/(2+1/8))
  calc
    _ = seriesPerturbationFactor (τ*3)*(mobiusUniversalBound 8*(3/2:ℝ)^(1/8:ℝ)/(1-1/8)) +
      ((1+1/8)/(2+1/8):ℝ)*(τ^2*(3:ℝ)^(2+(1/8:ℝ))) := by ring
    _ ≤ _ := add_le_add hfirst hsecond'
    _ ≤ _ := by norm_num
theorem octic_straight_error_endpoint (τ E : ℝ) (hτ : 0≤τ) (ht : τ≤1/790)
    (hE : 0≤E) (hE' : E≤9/4) :
    (4*(Real.sqrt E*(3:ℝ)^(1/8:ℝ)*(1/2)^2/
          ((2-(1/8:ℝ))*Real.sqrt (1-(1/2:ℝ)^4))) +
      2*(2*E*(3/2:ℝ)^(4*(1/8:ℝ))*(3:ℝ)^(-3*(1/8:ℝ)) /
          (3*(1/8:ℝ)*(1-(1/2:ℝ)^4))))*τ/(1/3-τ) ≤ 1/8 := by
  have hroot : Real.sqrt E≤3/2 := by nlinarith only [hE',Real.sq_sqrt hE]
  have hr : 3/4≤Real.sqrt (1-(1/2:ℝ)^4) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤1-(1/2:ℝ)^4),Real.sqrt_nonneg (1-(1/2:ℝ)^4)]
  have hden : 1≤(2-(1/8:ℝ))*Real.sqrt (1-(1/2:ℝ)^4) := by linarith only [hr]
  have h3 : (3:ℝ)^(1/8:ℝ) ≤ 3/2 := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  have hA : Real.sqrt E*(3:ℝ)^(1/8:ℝ)*(1/2)^2/
      ((2-(1/8:ℝ))*Real.sqrt (1-(1/2:ℝ)^4)) ≤ 1 := by
    apply (div_le_iff₀ (by linarith only [hden])).mpr
    linarith only [mul_le_mul hroot h3 (by positivity) (by norm_num),hden]
  have h4 : (3/2:ℝ)^(4*(1/8:ℝ)) ≤ 5/4 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul (by norm_num : (0:ℝ)≤3/2)]
    norm_num
  have hneg : (3:ℝ)^(-3*(1/8:ℝ)) ≤ 3/4 := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num [Real.rpow_neg,Real.rpow_natCast]
  have hB : 2*E*(3/2:ℝ)^(4*(1/8:ℝ))*(3:ℝ)^(-3*(1/8:ℝ))/
      (3*(1/8:ℝ)*(1-(1/2:ℝ)^4)) ≤ 12 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3*(1/8:ℝ)*(1-(1/2:ℝ)^4))).mpr
    have hprod := mul_le_mul (mul_le_mul hE' h4 (by positivity) (by norm_num)) hneg
      (by positivity) (by positivity)
    linarith only [hprod]
  apply (div_le_iff₀ (by linarith only [ht] : 0<1/3-τ)).mpr
  have hs := add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤4))
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤2))
  linarith only [mul_le_mul_of_nonneg_right hs hτ,ht]
theorem octic_curved_error_endpoint (τ s h : ℝ) (hτ : 0≤τ) (ht : τ≤1/790)
    (hs : 0≤s) (hs' : s≤3) (hh : h≤3/2) :
    2*max 0 h*realBetaIntegral (1/16) (1/2)*τ^(7/8:ℝ) +
      2*τ*s^(9/8:ℝ)*((41/3)*(3/2)^2+2*(3/2)*(8/5)) ≤ 1/2 := by
  have hb : realBetaIntegral (1/16) (1/2) ≤ 18 := by
    have h := short_arc_beta_bound (1/16) (by norm_num)
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hp : τ^(7/8:ℝ) ≤ 3/1000 := by
    apply (Real.rpow_le_rpow hτ ht (by norm_num : (0:ℝ)≤7/8)).trans
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/790)]
    norm_num [Real.rpow_natCast]
  have hsp : s^(9/8:ℝ) ≤ 7/2 := by
    apply (Real.rpow_le_rpow hs hs' (by norm_num : (0:ℝ)≤9/8)).trans
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  have hm := max_le (by norm_num : (0:ℝ)≤3/2) hh
  have h1 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2))
    hb (realBetaIntegral_pos (1/16) (1/2) (by norm_num) (by norm_num)).le (by norm_num))
    hp (Real.rpow_nonneg hτ _) (by norm_num)
  have h2 := mul_le_mul ht hsp (Real.rpow_nonneg hs _) (by norm_num)
  linarith only [h1,h2]
end EHP
