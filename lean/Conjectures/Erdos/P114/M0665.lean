import Conjectures.Erdos.P114.M0657
import Conjectures.Erdos.P114.M0279
noncomputable section
namespace EHP
open Certificates
theorem sampled_trig_error_enclosures (k : ℕ) (hk : 2≤k)
    (hsin : 0<samplingSinLower k) (hcos : 0≤samplingCosLower k) :
    let K := (k:ℝ)
    let x := Real.pi/(2*K)
    (1/(K*Real.sin x)-2/Real.pi ≤ 1/(K*(samplingSinLower k:ℝ))-2/(samplingPiUpper:ℝ)) ∧
    (2/Real.pi-Real.cos x/(K*Real.sin x) ≤
      2/(samplingPiLower:ℝ)-(samplingCosLower k:ℝ)/(K*(samplingAngleUpper k:ℝ))) := by
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  let y := (samplingAngleUpper k:ℝ)
  let lo := (samplingPiLower:ℝ)
  let hi := (samplingPiUpper:ℝ)
  have hpiL : lo≤Real.pi := by norm_num [lo,samplingPiLower]; linarith only [Real.pi_gt_d20]
  have hpiU : Real.pi≤hi := by norm_num [hi,samplingPiUpper]; linarith only [Real.pi_lt_d20]
  have hhi : 0<hi := Real.pi_pos.trans_le hpiU
  have hlo : 0<lo := by norm_num [lo,samplingPiLower]
  have hK : 0<K := by dsimp [K]; exact_mod_cast (by omega : 0<k)
  have hden : 0<2*K := by positivity
  have hy : y=hi/(2*K) := by simp [y,hi,K,samplingAngleUpper]
  have hx : 0<x := by dsimp [x]; positivity
  have hxy : x≤y := by rw [hy]; exact div_le_div_of_nonneg_right hpiU hden.le
  have hlx : lo/(2*K)≤x := div_le_div_of_nonneg_right hpiL hden.le
  have hbot : (samplingSinLower k:ℝ)≤Real.sin x := by
    have h := Real.sin_ge_sub_cube hx.le
    have hrepr : (samplingSinLower k:ℝ)=lo/(2*K)-y^3/6 := by simp [lo,K,y,samplingSinLower]
    rw [hrepr]
    linarith only [h,hlx,pow_le_pow_left₀ hx.le hxy 3]
  have htop : Real.sin x≤y := (Real.sin_le hx.le).trans hxy
  have hc : (samplingCosLower k:ℝ)≤Real.cos x := by
    have hrepr : (samplingCosLower k:ℝ)=1-y^2/2 := by simp [y,samplingCosLower]
    rw [hrepr]
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=x),pow_le_pow_left₀ hx.le hxy 2]
  have hA := mul_pos hK ((Rat.cast_pos (K:=ℝ)).mpr hsin)
  have hlow := mul_le_mul_of_nonneg_left hbot hK.le
  have hhigh := mul_le_mul_of_nonneg_left htop hK.le
  have hAs := hA.trans_le hlow
  have hα : 1/(K*Real.sin x)-2/Real.pi ≤ 1/(K*(samplingSinLower k:ℝ))-2/hi :=
    sub_le_sub (one_div_le_one_div_of_le hA hlow)
      (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpiU)
  have hβ : 2/Real.pi-Real.cos x/(K*Real.sin x) ≤ 2/lo-(samplingCosLower k:ℝ)/(K*y) := by
    apply sub_le_sub (div_le_div_of_nonneg_left (by norm_num) hlo hpiL)
    exact (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hcos) hAs hhigh).trans
      (div_le_div_of_nonneg_right hc hAs.le)
  exact ⟨hα,hβ⟩
theorem descent_sampling_bound (n k : ℕ) (hk : 2≤k) (hkn : k<n)
    (hsin : 0<samplingSinLower k) (hcos : 0≤samplingCosLower k) :
    sampledErrorBound (n-k) k ≤ (samplingUpper n k:ℝ) := by
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  let y := (samplingAngleUpper k:ℝ)
  let lo := (samplingPiLower:ℝ)
  let hi := (samplingPiUpper:ℝ)
  have hpiU : Real.pi≤hi := by norm_num [hi,samplingPiUpper]; linarith only [Real.pi_lt_d20]
  have hhi : 0<hi := Real.pi_pos.trans_le hpiU
  obtain ⟨hα,hβ⟩ := sampled_trig_error_enclosures k hk hsin hcos
  have hn : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hD : 0≤2*(n:ℝ)-1 := by linarith
  have hβscaled := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hβ (by norm_num : (0:ℝ)≤4)) hD)
    (by positivity : 0≤(95/117:ℝ)^n)
  have hsum := add_le_add hα hβscaled
  have hα₀ := sampledSine_upper_error_nonneg k (by omega)
  have hβ₀ := sampledSine_lower_error_nonneg k (by omega)
  change 0≤1/(K*Real.sin x)-2/Real.pi at hα₀
  change 0≤2/Real.pi-Real.cos x/(K*Real.sin x) at hβ₀
  have hsum₀ := add_nonneg hα₀ (mul_nonneg (div_nonneg
    (mul_nonneg (by norm_num : (0:ℝ)≤4) hβ₀) hD) (by positivity : 0≤(95/117:ℝ)^n))
  unfold sampledErrorBound samplingUpper
  rw [Nat.sub_add_cancel hkn.le]
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpiU (by norm_num))
    (Nat.cast_nonneg _)) hsum hsum₀ (by positivity : 0≤2*hi*((n-k:ℕ):ℝ))
end EHP
