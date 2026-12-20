import Conjectures.Erdos.P114.M0639
import Conjectures.Erdos.P114.M0055
import Conjectures.Erdos.P114.M0630
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace EHP
theorem large_reciprocal_degree_bounds (n : ℕ) (hn : 6≤n) :
    0 < (n:ℝ)⁻¹ ∧ (n:ℝ)⁻¹ ≤ 1/6 := by
  have h : (6:ℝ)≤n := by exact_mod_cast hn
  exact ⟨inv_pos.mpr (by linarith), by rw [←one_div]; gcongr⟩
theorem small_arc_perturbation_bound (τ : ℝ) (hτ : 0≤τ) (ht : τ≤1/1000) :
    seriesPerturbationFactor (τ*3) ≤ 4*τ := by
  have ht₂ : τ^2 ≤ τ*(1/1000) := by nlinarith [mul_nonneg hτ (sub_nonneg.mpr ht)]
  have ha : 0 ≤ 1-(τ*3)^2 := by nlinarith
  have hl : 9/10 ≤ Real.sqrt (1-(τ*3)^2) := by
    nlinarith [Real.sq_sqrt ha,Real.sqrt_nonneg (1-(τ*3)^2)]
  have he : τ*3/Real.sqrt (1-(τ*3)^2) ≤ (10/3)*τ := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hl)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hl hτ]
  have he₂ := pow_le_pow_left₀ (show 0≤τ*3/Real.sqrt (1-(τ*3)^2) by positivity) he 2
  unfold seriesPerturbationFactor
  nlinarith only [he,he₂,ht₂,hτ]
theorem large_bounded_interval_error (n : ℕ) (hn : 6≤n) (τ : ℝ)
    (hτ : 0≤τ) (ht : τ≤1/1000) :
    seriesPerturbationFactor (τ*3)*
      (mobiusUniversalBound n*(3/2:ℝ)^(n:ℝ)⁻¹/(1-(n:ℝ)⁻¹)) +
      (1+(n:ℝ)⁻¹)*τ^2*(3:ℝ)^(2+(n:ℝ)⁻¹)/(2+(n:ℝ)⁻¹) ≤ 41*(n:ℝ)*τ := by
  let x : ℝ := (n:ℝ)⁻¹
  obtain ⟨hx₀,hx⟩ : 0<x ∧ x≤1/6 := large_reciprocal_degree_bounds n hn
  have hnR : (6:ℝ)≤n := by exact_mod_cast hn
  have hU : mobiusUniversalBound n ≤ 4*(n:ℝ) := by
    linarith [mobiusUniversalBound_le_two_pi_add n (by omega),Real.pi_lt_four]
  have hpow : (3/2:ℝ)^x ≤ 3/2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤3/2) (show x≤1 by linarith)
  have hd : 0<1-x := by linarith
  have hM : mobiusUniversalBound n*(3/2:ℝ)^x/(1-x) ≤ 8*(n:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    have hprod := mul_le_mul hU hpow (by positivity : (0:ℝ)≤(3/2:ℝ)^x)
      (by positivity : 0≤4*(n:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) n)]
  have hM₀ : 0≤mobiusUniversalBound n*(3/2:ℝ)^x/(1-x) :=
    div_nonneg (mul_nonneg (mobiusUniversalBound_nonneg n (by omega)) (by positivity)) hd.le
  have hfirst := mul_le_mul (small_arc_perturbation_bound τ hτ ht) hM hM₀ (by positivity)
  have hp : (3:ℝ)^(2+x) ≤ 27 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (show 2+x≤(3:ℝ) by linarith)
    norm_num at hh
    exact hh
  have hratio : (1+x)/(2+x) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hr₀ : 0≤(1+x)/(2+x) := by positivity
  have hsecond : (1+x)*τ^2*(3:ℝ)^(2+x)/(2+x) ≤ 27*τ^2 := by
    have hh := mul_le_mul hratio hp (by positivity : 0≤(3:ℝ)^(2+x)) zero_le_one
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg τ)
    convert hh' using 1 <;> ring
  change _ + (1+x)*τ^2*(3:ℝ)^(2+x)/(2+x) ≤ _
  change seriesPerturbationFactor (τ*3)*(mobiusUniversalBound n*(3/2:ℝ)^x/(1-x)) + _ ≤ _
  nlinarith only [hfirst,hsecond,mul_le_mul_of_nonneg_right ht hτ,
    mul_le_mul_of_nonneg_right hnR hτ,hτ]
end EHP
