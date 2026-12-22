import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock208.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_201 :
    barrierV2 201 ^ 2 / 201 < (78 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 201 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 201 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 201 +
      (4451662 / 100000000) * (-96 / 100) ^ 201 +
      (2545398 / 100000000) * (88 / 100) ^ 201 +
      (-4932634 / 100000000) * (95 / 100) ^ 201 +
      (11618157 / 100000000) * (984 / 1000) ^ 201 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 201 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 201 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 201 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 201 : ℚ) ^ 2 / 201) <
      78 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 201 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_202 :
    barrierV2 202 ^ 2 / 202 < (68 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 202 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 202 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 202 +
      (4451662 / 100000000) * (-96 / 100) ^ 202 +
      (2545398 / 100000000) * (88 / 100) ^ 202 +
      (-4932634 / 100000000) * (95 / 100) ^ 202 +
      (11618157 / 100000000) * (984 / 1000) ^ 202 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 202 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 202 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 202 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 202 : ℚ) ^ 2 / 202) <
      68 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 202 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero,
    mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_203 :
    barrierV2 203 ^ 2 / 203 < (782 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 203 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 203 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 203 +
      (4451662 / 100000000) * (-96 / 100) ^ 203 +
      (2545398 / 100000000) * (88 / 100) ^ 203 +
      (-4932634 / 100000000) * (95 / 100) ^ 203 +
      (11618157 / 100000000) * (984 / 1000) ^ 203 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 203 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 203 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 203 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 203 : ℚ) ^ 2 / 203) <
      782 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 203 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg,
    mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_204 :
    barrierV2 204 ^ 2 / 204 < (128 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 204 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 204 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 204 +
      (4451662 / 100000000) * (-96 / 100) ^ 204 +
      (2545398 / 100000000) * (88 / 100) ^ 204 +
      (-4932634 / 100000000) * (95 / 100) ^ 204 +
      (11618157 / 100000000) * (984 / 1000) ^ 204 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 204 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 204 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 204 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 204 : ℚ) ^ 2 / 204) <
      128 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 204 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_205 :
    barrierV2 205 ^ 2 / 205 < (67 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 205 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 205 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 205 +
      (4451662 / 100000000) * (-96 / 100) ^ 205 +
      (2545398 / 100000000) * (88 / 100) ^ 205 +
      (-4932634 / 100000000) * (95 / 100) ^ 205 +
      (11618157 / 100000000) * (984 / 1000) ^ 205 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 205 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 205 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 205 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 205 : ℚ) ^ 2 / 205) <
      67 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 205 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_206 :
    barrierV2 206 ^ 2 / 206 < (59 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 206 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 206 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 206 +
      (4451662 / 100000000) * (-96 / 100) ^ 206 +
      (2545398 / 100000000) * (88 / 100) ^ 206 +
      (-4932634 / 100000000) * (95 / 100) ^ 206 +
      (11618157 / 100000000) * (984 / 1000) ^ 206 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 206 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 206 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 206 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 206 : ℚ) ^ 2 / 206) <
      59 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 206 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero,
    mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_207 :
    barrierV2 207 ^ 2 / 207 < (674 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 207 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 207 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 207 +
      (4451662 / 100000000) * (-96 / 100) ^ 207 +
      (2545398 / 100000000) * (88 / 100) ^ 207 +
      (-4932634 / 100000000) * (95 / 100) ^ 207 +
      (11618157 / 100000000) * (984 / 1000) ^ 207 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 207 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 207 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 207 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 207 : ℚ) ^ 2 / 207) <
      674 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 207 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg,
    mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_208 :
    barrierV2 208 ^ 2 / 208 < (110 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 208 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 208 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 208 +
      (4451662 / 100000000) * (-96 / 100) ^ 208 +
      (2545398 / 100000000) * (88 / 100) ^ 208 +
      (-4932634 / 100000000) * (95 / 100) ^ 208 +
      (11618157 / 100000000) * (984 / 1000) ^ 208 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 208 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 208 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 208 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 208 : ℚ) ^ 2 / 208) <
      110 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 208 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_208 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (200 + k + 1) ^ 2 / ((200 + k + 1 : ℕ) : ℝ)) ≤
      (1966 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_201.le) barrierV2_norm_term_202.le) barrierV2_norm_term_203.le) barrierV2_norm_term_204.le) barrierV2_norm_term_205.le) barrierV2_norm_term_206.le) barrierV2_norm_term_207.le) barrierV2_norm_term_208.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
