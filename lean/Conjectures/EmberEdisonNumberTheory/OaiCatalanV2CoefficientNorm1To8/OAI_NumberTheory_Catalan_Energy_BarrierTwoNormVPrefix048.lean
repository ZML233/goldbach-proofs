import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVPrefix048.lean
-/

namespace OAI.InternalCatalan
noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_1 :
    barrierV2 1 ^ 2 / 1 < (970390452 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 1 = (-23910158 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 1 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((-23910158 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 1 +
      (4451662 / 100000000) * (-96 / 100) ^ 1 +
      (2545398 / 100000000) * (88 / 100) ^ 1 +
      (-4932634 / 100000000) * (95 / 100) ^ 1 +
      (11618157 / 100000000) * (984 / 1000) ^ 1 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 1 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 1 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 1 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 1 : ℚ) ^ 2 / 1) <
      970390452 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 1 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_2 :
    barrierV2 2 ^ 2 / 2 < (160633007 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 2 = (21152432 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 2 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((21152432 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 2 +
      (4451662 / 100000000) * (-96 / 100) ^ 2 +
      (2545398 / 100000000) * (88 / 100) ^ 2 +
      (-4932634 / 100000000) * (95 / 100) ^ 2 +
      (11618157 / 100000000) * (984 / 1000) ^ 2 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 2 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 2 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 2 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 2 : ℚ) ^ 2 / 2) <
      160633007 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 2 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_3 :
    barrierV2 3 ^ 2 / 3 < (66118369 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 3 = (-2885110 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 3 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((-2885110 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 3 +
      (4451662 / 100000000) * (-96 / 100) ^ 3 +
      (2545398 / 100000000) * (88 / 100) ^ 3 +
      (-4932634 / 100000000) * (95 / 100) ^ 3 +
      (11618157 / 100000000) * (984 / 1000) ^ 3 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 3 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 3 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 3 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 3 : ℚ) ^ 2 / 3) <
      66118369 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 3 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_4 :
    barrierV2 4 ^ 2 / 4 < (1321985 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 4 = (-11558199 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 4 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((-11558199 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 4 +
      (4451662 / 100000000) * (-96 / 100) ^ 4 +
      (2545398 / 100000000) * (88 / 100) ^ 4 +
      (-4932634 / 100000000) * (95 / 100) ^ 4 +
      (11618157 / 100000000) * (984 / 1000) ^ 4 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 4 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 4 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 4 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 4 : ℚ) ^ 2 / 4) <
      1321985 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 4 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_5 :
    barrierV2 5 ^ 2 / 5 < (22281708 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 5 = (6485289 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 5 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((6485289 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 5 +
      (4451662 / 100000000) * (-96 / 100) ^ 5 +
      (2545398 / 100000000) * (88 / 100) ^ 5 +
      (-4932634 / 100000000) * (95 / 100) ^ 5 +
      (11618157 / 100000000) * (984 / 1000) ^ 5 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 5 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 5 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 5 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 5 : ℚ) ^ 2 / 5) <
      22281708 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 5 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_6 :
    barrierV2 6 ^ 2 / 6 < (15772063 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 6 = (1456821 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 6 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((1456821 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 6 +
      (4451662 / 100000000) * (-96 / 100) ^ 6 +
      (2545398 / 100000000) * (88 / 100) ^ 6 +
      (-4932634 / 100000000) * (95 / 100) ^ 6 +
      (11618157 / 100000000) * (984 / 1000) ^ 6 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 6 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 6 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 6 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 6 : ℚ) ^ 2 / 6) <
      15772063 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 6 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_7 :
    barrierV2 7 ^ 2 / 7 < (14164646 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 7 = (-1912176 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 7 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((-1912176 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 7 +
      (4451662 / 100000000) * (-96 / 100) ^ 7 +
      (2545398 / 100000000) * (88 / 100) ^ 7 +
      (-4932634 / 100000000) * (95 / 100) ^ 7 +
      (11618157 / 100000000) * (984 / 1000) ^ 7 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 7 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 7 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 7 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 7 : ℚ) ^ 2 / 7) <
      14164646 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 7 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_8 :
    barrierV2 8 ^ 2 / 8 < (18955 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 8 = (-2263524 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 8 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((-2263524 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 8 +
      (4451662 / 100000000) * (-96 / 100) ^ 8 +
      (2545398 / 100000000) * (88 / 100) ^ 8 +
      (-4932634 / 100000000) * (95 / 100) ^ 8 +
      (11618157 / 100000000) * (984 / 1000) ^ 8 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 8 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 8 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 8 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 8 : ℚ) ^ 2 / 8) <
      18955 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 8 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_8 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (0 + k + 1) ^ 2 / ((0 + k + 1 : ℕ) : ℝ)) ≤
      (1250701185 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_1.le) barrierV2_norm_term_2.le) barrierV2_norm_term_3.le) barrierV2_norm_term_4.le) barrierV2_norm_term_5.le) barrierV2_norm_term_6.le) barrierV2_norm_term_7.le) barrierV2_norm_term_8.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end
end OAI.InternalCatalan
