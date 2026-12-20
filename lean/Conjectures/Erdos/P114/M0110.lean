import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
section
noncomputable section
open Real Finset Set
namespace EHP
def sampledSine (k : ℕ) (v : ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|)/(k : ℝ)
theorem continuous_sampledSine (k : ℕ) : Continuous (sampledSine k) := by
  unfold sampledSine
  fun_prop
theorem sampledSine_nonneg (k : ℕ) (v : ℝ) : 0 ≤ sampledSine k v := by
  unfold sampledSine
  positivity
set_option maxHeartbeats 600000 in
theorem sampledSine_periodic (k : ℕ) (hk : 0 < k) :
    Function.Periodic (sampledSine k) Real.pi := by
  intro v
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  let f (j : ℕ) : ℝ := |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))|
  have hshift (j : ℕ) :
      |Real.sin ((v+Real.pi+(j : ℝ)*Real.pi)/(k : ℝ))| = f (j+1) := by
    dsimp [f]
    push_cast
    rw [show (v+Real.pi+(j : ℝ)*Real.pi) = v+((j : ℝ)+1)*Real.pi by ring]
  have hf : f k = f 0 := by
    dsimp [f]
    rw [show (v+(k : ℝ)*Real.pi)/(k : ℝ) = v/(k : ℝ)+Real.pi by field_simp,
      Real.sin_add_pi, abs_neg]
    simp
  have hs₁ := Finset.sum_range_succ f k
  have hs₂ := Finset.sum_range_succ' f k
  rw [hf] at hs₁
  unfold sampledSine
  simp_rw [hshift]
  change (∑ j ∈ Finset.range k, f (j+1))/(k : ℝ) =
    (∑ j ∈ Finset.range k, f j)/(k : ℝ)
  exact congrArg (fun x : ℝ => x / (k : ℝ)) (by linarith : (∑ j ∈ Finset.range k, f (j+1)) = ∑ j ∈ Finset.range k, f j)
theorem sampledSine_formula (k : ℕ) (hk : 0 < k) (v : ℝ)
    (hv : v ∈ Icc (0 : ℝ) Real.pi) :
    sampledSine k v = Real.cos ((v-Real.pi/2)/(k : ℝ)) /
      ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsin : 0 < Real.sin (Real.pi/(2*(k : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · apply (div_lt_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
      nlinarith [Real.pi_pos]
  have habs (j : ℕ) (hj : j ∈ Finset.range k) :
      |Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ))| =
        Real.sin ((v+(j : ℝ)*Real.pi)/(k : ℝ)) := by
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · apply div_nonneg _ hkR.le
      have hv0 := hv.1
      positivity
    · apply (div_le_iff₀ hkR).mpr
      have hjR : (j : ℝ)+1 ≤ k := by exact_mod_cast (Finset.mem_range.mp hj)
      nlinarith [hv.2, Real.pi_pos]
  have hs := Real.sin_mul_sum_sin k (Real.pi/(k : ℝ)) (v/(k : ℝ))
  have harg (j : ℕ) : Real.pi/(k : ℝ)*(j : ℝ)+v/(k : ℝ) =
      (v+(j : ℝ)*Real.pi)/(k : ℝ) := by ring
  have harg₁ : (k : ℝ)*(Real.pi/(k : ℝ))/2 = Real.pi/2 := by field_simp
  have harg₂ : ((k : ℝ)-1)*(Real.pi/(k : ℝ))/2+v/(k : ℝ) =
      Real.pi/2+(v-Real.pi/2)/(k : ℝ) := by field_simp; ring
  simp_rw [harg] at hs
  rw [harg₁, harg₂, Real.sin_pi_div_two, one_mul] at hs
  simp only [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
    one_mul, zero_mul, add_zero] at hs
  rw [show (Real.pi/(k : ℝ))/2 = Real.pi/(2*(k : ℝ)) by ring] at hs
  unfold sampledSine
  rw [Finset.sum_congr rfl habs]
  apply (eq_div_iff (mul_ne_zero hkR.ne' hsin.ne')).mpr
  rw [← mul_assoc, div_mul_cancel₀ _ hkR.ne']
  simpa only [mul_comm] using hs
theorem sampledSine_denominator_pos (k : ℕ) (hk : 0 < k) :
    0 < (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply mul_pos hkR
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
theorem sampledSine_bounds (k : ℕ) (hk : 0 < k) (v : ℝ) :
    Real.cos (Real.pi/(2*(k : ℝ)))/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) ≤
      sampledSine k v ∧
    sampledSine k v ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ)))) := by
  obtain ⟨u,hu,he⟩ := (sampledSine_periodic k hk).exists_mem_Ico₀ Real.pi_pos v
  rw [he, sampledSine_formula k hk u ⟨hu.1,hu.2.le⟩]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : |(u-Real.pi/2)/(k : ℝ)| ≤ Real.pi/(2*(k : ℝ)) := by
    rw [abs_div, abs_of_pos hkR, show Real.pi/(2*(k : ℝ)) = (Real.pi/2)/(k : ℝ) by ring]
    apply (div_le_div_iff_of_pos_right hkR).mpr
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2]
  have hδ : Real.pi/(2*(k : ℝ)) ≤ Real.pi := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(k : ℝ))).mpr
    nlinarith [Real.pi_pos]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ((u-Real.pi/2)/(k : ℝ))) hδ ha
  rw [Real.cos_abs] at hc
  exact ⟨div_le_div_of_nonneg_right hc (sampledSine_denominator_pos k hk).le,
    div_le_div_of_nonneg_right (Real.cos_le_one _) (sampledSine_denominator_pos k hk).le⟩
set_option maxHeartbeats 600000 in
theorem integral_sampledSine (k : ℕ) (hk : 0 < k) :
    (∫ v in (0 : ℝ)..Real.pi, sampledSine k v) = 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsin : Real.sin (Real.pi/(2*(k : ℝ))) ≠ 0 := by
    intro hz
    have hpos := sampledSine_denominator_pos k hk
    rw [hz, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  let f (v : ℝ) := Real.sin ((v-Real.pi/2)/(k : ℝ))/Real.sin (Real.pi/(2*(k : ℝ)))
  let g (v : ℝ) := Real.cos ((v-Real.pi/2)/(k : ℝ))/
    ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))
  have hd (v : ℝ) : HasDerivAt f (g v) v := by
    have h := ((Real.hasDerivAt_sin ((v-Real.pi/2)/(k : ℝ))).comp v
      (((hasDerivAt_id v).sub_const (Real.pi/2)).div_const (k : ℝ))).div_const
      (Real.sin (Real.pi/(2*(k : ℝ))))
    rw [show g v = (Real.cos ((v-Real.pi/2)/(k : ℝ)) * (1 / (k : ℝ))) /
        Real.sin (Real.pi/(2*(k : ℝ))) by dsimp [g]; ring]
    exact h
  have hi : IntervalIntegrable g MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    dsimp [g]
    fun_prop
  have he : (∫ v in (0 : ℝ)..Real.pi, sampledSine k v) =
      ∫ v in (0 : ℝ)..Real.pi, g v := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact sampledSine_formula k hk v (by simpa only [uIcc_of_le Real.pi_pos.le] using hv)
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hi]
  dsimp [f]
  rw [show (Real.pi-Real.pi/2)/(k : ℝ) = Real.pi/(2*(k : ℝ)) by ring,
    show ((0 : ℝ)-Real.pi/2)/(k : ℝ) = -(Real.pi/(2*(k : ℝ))) by ring,
    Real.sin_neg, neg_div, div_self hsin]
  norm_num
end EHP
end
end
section
noncomputable section
open Real Set MeasureTheory
open scoped Real BigOperators
namespace EHP
theorem sampled_fourier_denominator_ne (k : ℕ) (hk : 0 < k) (q : ℤ) :
    (1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2 ≠ 0 := by
  by_cases hq : q = 0
  · simp [hq]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ (q : ℝ)^2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hprod : (1 : ℝ) ≤ (k : ℝ)^2*(q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (q : ℝ))]
  nlinarith
def sampledSineCircle (k : ℕ) (hk : 0 < k) : C(AddCircle Real.pi, ℂ) where
  toFun := ((sampledSine_periodic k hk).comp Complex.ofReal).lift
  continuous_toFun := continuous_coinduced_dom.mpr
    (Complex.continuous_ofReal.comp (continuous_sampledSine k))
@[simp] theorem sampledSineCircle_coe (k : ℕ) (hk : 0 < k) (v : ℝ) :
    sampledSineCircle k hk (v : AddCircle Real.pi) = (sampledSine k v : ℂ) := by
  rfl
theorem sampled_fourier_integral (k : ℕ) (hk : 0 < k) (q : ℤ) :
    (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      2/(1-4*(k : ℂ)^2*(q : ℂ)^2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdenC : (1 : ℂ)-4*(k : ℂ)^2*(q : ℂ)^2 ≠ 0 := by
    exact_mod_cast sampled_fourier_denominator_ne k hk q
  have hsR : Real.sin (Real.pi/(2*(k : ℝ))) ≠ 0 := by
    intro hz
    have hpos := sampledSine_denominator_pos k hk
    rw [hz,mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hsC : Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ))) ≠ 0 := by
    have hcast : (Real.sin (Real.pi/(2*(k : ℝ))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsR
    simpa only [Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using hcast
  let D : ℂ := (k : ℂ)*Complex.sin ((Real.pi : ℂ)/(2*(k : ℂ)))
  have hD : D ≠ 0 := mul_ne_zero hkC hsC
  let A (z : ℂ) := (z-(Real.pi : ℂ)/2)/(k : ℂ)
  let H (z : ℂ) := ((k : ℂ)*Complex.sin (A z)-
      2*Complex.I*(k : ℂ)^2*(q : ℂ)*Complex.cos (A z))*
    Complex.exp (-2*Complex.I*(q : ℂ)*z)/(D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
  let g (v : ℝ) := Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*Complex.cos (A v)/D
  have hd (z : ℂ) : HasDerivAt H
      (Complex.exp (-2*Complex.I*(q : ℂ)*z)*Complex.cos (A z)/D) z := by
    have hA : HasDerivAt A (1/(k : ℂ)) z :=
      ((hasDerivAt_id z).sub_const ((Real.pi : ℂ)/2)).div_const (k : ℂ)
    have hs := (Complex.hasDerivAt_sin (A z)).comp z hA
    have hc := (Complex.hasDerivAt_cos (A z)).comp z hA
    have he := (Complex.hasDerivAt_exp (-2*Complex.I*(q : ℂ)*z)).comp z
      ((hasDerivAt_id z).const_mul (-2*Complex.I*(q : ℂ)))
    have h := (((hs.const_mul (k : ℂ)).sub
      (hc.const_mul (2*Complex.I*(k : ℂ)^2*(q : ℂ)))).mul he).div_const
      (D*(1-4*(k : ℂ)^2*(q : ℂ)^2))
    convert h using 1
    · rfl
    · dsimp only [Function.comp_apply, Pi.sub_apply]
      apply (div_eq_div_iff hD (mul_ne_zero hD hdenC)).mpr
      field_simp [hkC]
      ring_nf
      simp [Complex.I_sq]
      ring
  have hi : IntervalIntegrable g volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    dsimp [g,A]
    fun_prop
  have hreplace : (∫ v in (0 : ℝ)..Real.pi,
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ))*(sampledSine k v : ℂ)) =
      ∫ v in (0 : ℝ)..Real.pi, g v := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [sampledSine_formula k hk v (by simpa only [uIcc_of_le Real.pi_pos.le] using hv)]
    dsimp [g,A,D]
    push_cast
    ring
  rw [hreplace, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => (hd (v : ℂ)).comp_ofReal) hi]
  have he : Complex.exp (-2*Complex.I*(q : ℂ)*(Real.pi : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-q) using 1
    push_cast
    congr 1
    ring
  dsimp [H,A]
  rw [he]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  rw [show ((Real.pi : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      (Real.pi : ℂ)/(2*(k : ℂ)) by ring,
    show ((0 : ℂ)-(Real.pi : ℂ)/2)/(k : ℂ) =
      -((Real.pi : ℂ)/(2*(k : ℂ))) by ring,
    Complex.sin_neg, Complex.cos_neg]
  dsimp [D]
  rw [← sub_div]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hkC hsC) hdenC) hdenC).mpr
  ring
end EHP
end
end
section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Real BigOperators
namespace EHP
local instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
theorem sampledSineCircle_fourierCoeff (k : ℕ) (hk : 0 < k) (q : ℤ) :
    fourierCoeff (sampledSineCircle k hk) q =
      ((2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  have hfourier (v : ℝ) : @fourier Real.pi (-q) (v : AddCircle Real.pi) =
      Complex.exp (-2*Complex.I*(q : ℂ)*(v : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  simp_rw [hfourier, sampledSineCircle_coe, smul_eq_mul]
  rw [sampled_fourier_integral k hk q]
  push_cast
  rw [Complex.real_smul]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
theorem sampled_fourier_coefficient_norm_bound (k : ℕ) (hk : 0 < k)
    (q : ℤ) (hq : q ≠ 0) :
    ‖fourierCoeff (sampledSineCircle k hk) q‖ ≤
      (2/Real.pi)*(1/(q : ℝ)^2) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ (q : ℝ)^2 := by
    have hq' : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq' with hq' | hq'
    · have : (q : ℝ) ≤ -1 := by exact_mod_cast hq'
      nlinarith
    · have : (1 : ℝ) ≤ q := by exact_mod_cast hq'
      nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ)^2 := by nlinarith
  have hprod : (q : ℝ)^2 ≤ (k : ℝ)^2*(q : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg (q : ℝ))]
  have hneg : (1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2 < 0 := by nlinarith
  rw [sampledSineCircle_fourierCoeff, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_neg hneg]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show -((1 : ℝ)-4*(k : ℝ)^2*(q : ℝ)^2)=4*(k : ℝ)^2*(q : ℝ)^2-1 by ring]
  calc
    _ = (2/Real.pi)*(1/(4*(k : ℝ)^2*(q : ℝ)^2-1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
theorem summable_sampled_fourier_coefficients (k : ℕ) (hk : 0 < k) :
    Summable (fourierCoeff (sampledSineCircle k hk)) := by
  have hs := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left
    (2/Real.pi)
  apply hs.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with q hq
  exact sampled_fourier_coefficient_norm_bound k hk q hq
theorem sampledSine_complex_fourier_series (k : ℕ) (hk : 0 < k) (v : ℝ) :
    HasSum (fun q : ℤ =>
      (((2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)) : ℝ) : ℂ)*
        Complex.exp (2*Complex.I*(q : ℂ)*(v : ℂ))))
      (sampledSine k v : ℂ) := by
  have h := has_pointwise_sum_fourier_series_of_summable
    (summable_sampled_fourier_coefficients k hk) (v : AddCircle Real.pi)
  rw [sampledSineCircle_coe] at h
  convert h using 1
  funext q
  rw [sampledSineCircle_fourierCoeff, smul_eq_mul, fourier_coe_apply]
  congr 2
  field_simp
theorem sampledSine_real_fourier_series (k : ℕ) (hk : 0 < k) (v : ℝ) :
    HasSum (fun q : ℤ =>
      (2/(Real.pi*(1-4*(k : ℝ)^2*(q : ℝ)^2)))*Real.cos (2*(q : ℝ)*v))
      (sampledSine k v) := by
  have h := Complex.hasSum_re (sampledSine_complex_fourier_series k hk v)
  convert h using 1
  funext q
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  norm_num [Complex.mul_re, Complex.mul_im]
theorem sampledSine_cosine_series (k : ℕ) (hk : 0 < k) (v : ℝ) :
    HasSum (fun q : ℕ =>
      (4/(Real.pi*(4*(k : ℝ)^2*((q : ℝ)+1)^2-1)))*
        Real.cos (2*((q : ℝ)+1)*v))
      (2/Real.pi-sampledSine k v) := by
  have h := (sampledSine_real_fourier_series k hk v).nat_add_neg
  have hs := (hasSum_nat_add_iff' 1).mpr h
  have hn := hs.neg
  convert hn using 1
  · funext q
    push_cast
    rw [show 2*(-((q : ℝ)+1))*v = -(2*((q : ℝ)+1)*v) by ring, Real.cos_neg]
    simp only [neg_sq]
    rw [show (1 : ℝ)-4*(k : ℝ)^2*((q : ℝ)+1)^2 =
      -(4*(k : ℝ)^2*((q : ℝ)+1)^2-1) by ring, mul_neg, div_neg]
    ring
  · norm_num
theorem sampledSine_cosine_coefficient_sum (k : ℕ) (hk : 0 < k) :
    HasSum (fun q : ℕ => 4/(Real.pi*(4*(k : ℝ)^2*((q : ℝ)+1)^2-1)))
      (2/Real.pi-Real.cos (Real.pi/(2*(k : ℝ)))/
        ((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))) := by
  have h := sampledSine_cosine_series k hk 0
  rw [sampledSine_formula k hk 0 ⟨le_rfl,Real.pi_pos.le⟩] at h
  rw [show ((0 : ℝ)-Real.pi/2)/(k : ℝ)=-(Real.pi/(2*(k : ℝ))) by ring,
    Real.cos_neg] at h
  simpa only [mul_zero,Real.cos_zero,mul_one] using h
end EHP
end
end
