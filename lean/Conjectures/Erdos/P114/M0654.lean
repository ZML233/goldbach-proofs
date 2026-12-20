import Conjectures.Erdos.P114.M0645
import Conjectures.Erdos.P114.M0077
noncomputable section
namespace EHP
theorem large_curved_start_bounds (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/1000) :
    5/2 ≤ curvedRayStart τ 3 ∧ curvedRayStart τ 3 ≤ 3 := by
  have hd₀ : 0 < Real.sqrt (1+(τ*3)^2) := by positivity
  have hd : Real.sqrt (1+(τ*3)^2) ≤ 6/5 := by
    nlinarith [Real.sq_sqrt (show 0≤1+(τ*3)^2 by positivity),
      Real.sqrt_nonneg (1+(τ*3)^2),mul_le_mul_of_nonneg_right ht hτ.le]
  refine ⟨?_,(curvedRayStart_bounds τ 3 hτ (by norm_num) (by linarith)).2.1⟩
  exact (le_div_iff₀ hd₀).mpr (by linarith)
theorem large_curved_start_power (s x : ℝ) (hs : 0≤s) (hs' : s≤3)
    (hx : 0≤x) (hx' : x≤1/6) : s^(1+x) ≤ 4 := by
  apply (Real.rpow_le_rpow hs hs' (by linarith : 0≤1+x)).trans
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (show 1+x≤7/6 by linarith)).trans
  apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num)
  rw [← Real.rpow_natCast ((3:ℝ)^(7/6:ℝ)) 6,← Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
  norm_num
theorem reciprocal_short_arc_beta (N : ℝ) (hN : 1≤N) :
    realBetaIntegral (N⁻¹/2) (1/2) ≤ 4*N := by
  have hN₀ : 0<N := by linarith
  have hh := short_arc_beta_bound (N⁻¹/2) (by positivity)
  have hrec : 1/(N⁻¹/2) = 2*N := by field_simp
  rw [hrec] at hh
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
theorem large_curved_error (N τ h s : ℝ) (hN : 6≤N) (hτ : 0≤τ)
    (hh : h≤Real.sqrt (N/3)) (hs : 0≤s) (hs' : s≤3) :
    2*max 0 h*realBetaIntegral (N⁻¹/2) (1/2)*τ^(1-N⁻¹) +
      2*τ*s^(1+N⁻¹)*(10*N*(Real.sqrt (N/3))^2+2*Real.sqrt (N/3)*(8/5)) ≤
      39*N^2*τ+8*N*Real.sqrt N*τ^(1-N⁻¹) := by
  have hN₀ : 0<N := by linarith
  have hx : N⁻¹≤1/6 := by rw [←one_div]; gcongr
  have he : 0≤N/3 := by positivity
  have hh' := (max_le (Real.sqrt_nonneg _) hh).trans
    (Real.sqrt_le_sqrt (show N/3≤N by linarith))
  have hB := reciprocal_short_arc_beta N (by linarith)
  have hB₀ := (realBetaIntegral_pos (N⁻¹/2) (1/2) (by positivity) (by norm_num)).le
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ)≤2))
      hB hB₀ (by positivity)) (Real.rpow_nonneg hτ (1-N⁻¹))
  have hroot : Real.sqrt (N/3) ≤ N := by
    nlinarith [Real.sq_sqrt he,Real.sqrt_nonneg (N/3),mul_nonneg hN₀.le (show 0≤N-1 by linarith)]
  have hsum : 10*N*(Real.sqrt (N/3))^2+2*Real.sqrt (N/3)*(8/5) ≤ (39/8)*N^2 := by
    rw [Real.sq_sqrt he]
    nlinarith only [hroot,mul_nonneg hN₀.le (show 0≤N-6 by linarith),hN₀]
  have h₂ := mul_le_mul
    (mul_le_mul_of_nonneg_left (large_curved_start_power s _ hs hs' (inv_nonneg.mpr hN₀.le) hx)
      (show 0≤2*τ by positivity)) hsum (by positivity) (by positivity)
  linarith only [h₁,h₂]
theorem large_short_arc_error_cutoff (N τ : ℝ) (hN : 6≤N) (hτ : 0<τ)
    (ht : τ≤1/(128*N^2)) : 64*N^2*τ+8*N*Real.sqrt N*τ^(1-N⁻¹) ≤ 3/4 := by
  have hN₀ : 0<N := by linarith
  have hτN := (le_div_iff₀ (show 0<128*N^2 by positivity)).mp ht
  have hbound : N^2*τ≤1/128 := by linarith only [hτN]
  have hN₂ : 1≤N^2 := by nlinarith [mul_nonneg hN₀.le (show 0≤N-1 by linarith)]
  have ht₁ : τ≤1 := by nlinarith only [hbound,mul_le_mul_of_nonneg_right hN₂ hτ.le]
  have hx : N⁻¹≤1/4 := by rw [← one_div]; gcongr; linarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge hτ ht₁ (show 3/4≤1-N⁻¹ by linarith)
  have h₄ : (τ^(3/4:ℝ))^4 = τ^3 := by
    rw [←Real.rpow_natCast (τ^(3/4:ℝ)) 4, ←Real.rpow_mul hτ.le]
    norm_num
  have hH : (Real.sqrt N)^4 = N^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hN₀.le]
  have hsmall : 8*N*Real.sqrt N*τ^(3/4:ℝ) ≤ 1/4 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    calc
      _ = 4096*(N^2*τ)^3 := by simp only [mul_pow,hH,h₄]; ring
      _ ≤ 4096*(1/128:ℝ)^3 := by gcongr
      _ ≤ _ := by norm_num
  have hcomp := mul_le_mul_of_nonneg_left hpow (show 0≤8*N*Real.sqrt N by positivity)
  linarith only [hbound,hsmall,hcomp]
end EHP
