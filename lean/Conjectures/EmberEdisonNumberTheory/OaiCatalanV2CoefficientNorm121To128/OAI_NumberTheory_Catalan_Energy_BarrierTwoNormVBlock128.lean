import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock128.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_121 :
    barrierV2 121 ^ 2 / 121 < (1692 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 121 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 121 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 121 +
      (4451662 / 100000000) * (-96 / 100) ^ 121 +
      (2545398 / 100000000) * (88 / 100) ^ 121 +
      (-4932634 / 100000000) * (95 / 100) ^ 121 +
      (11618157 / 100000000) * (984 / 1000) ^ 121 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 121 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 121 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 121 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 121 : ℚ) ^ 2 / 121) <
      1692 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 121 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_122 :
    barrierV2 122 ^ 2 / 122 < (1566 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 122 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 122 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 122 +
      (4451662 / 100000000) * (-96 / 100) ^ 122 +
      (2545398 / 100000000) * (88 / 100) ^ 122 +
      (-4932634 / 100000000) * (95 / 100) ^ 122 +
      (11618157 / 100000000) * (984 / 1000) ^ 122 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 122 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 122 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 122 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 122 : ℚ) ^ 2 / 122) <
      1566 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 122 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_123 :
    barrierV2 123 ^ 2 / 123 < (16499 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 123 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 123 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 123 +
      (4451662 / 100000000) * (-96 / 100) ^ 123 +
      (2545398 / 100000000) * (88 / 100) ^ 123 +
      (-4932634 / 100000000) * (95 / 100) ^ 123 +
      (11618157 / 100000000) * (984 / 1000) ^ 123 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 123 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 123 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 123 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 123 : ℚ) ^ 2 / 123) <
      16499 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 123 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_124 :
    barrierV2 124 ^ 2 / 124 < (2754 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 124 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 124 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 124 +
      (4451662 / 100000000) * (-96 / 100) ^ 124 +
      (2545398 / 100000000) * (88 / 100) ^ 124 +
      (-4932634 / 100000000) * (95 / 100) ^ 124 +
      (11618157 / 100000000) * (984 / 1000) ^ 124 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 124 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 124 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 124 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 124 : ℚ) ^ 2 / 124) <
      2754 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 124 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_125 :
    barrierV2 125 ^ 2 / 125 < (1442 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 125 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 125 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 125 +
      (4451662 / 100000000) * (-96 / 100) ^ 125 +
      (2545398 / 100000000) * (88 / 100) ^ 125 +
      (-4932634 / 100000000) * (95 / 100) ^ 125 +
      (11618157 / 100000000) * (984 / 1000) ^ 125 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 125 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 125 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 125 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 125 : ℚ) ^ 2 / 125) <
      1442 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 125 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_126 :
    barrierV2 126 ^ 2 / 126 < (1325 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 126 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 126 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 126 +
      (4451662 / 100000000) * (-96 / 100) ^ 126 +
      (2545398 / 100000000) * (88 / 100) ^ 126 +
      (-4932634 / 100000000) * (95 / 100) ^ 126 +
      (11618157 / 100000000) * (984 / 1000) ^ 126 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 126 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 126 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 126 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 126 : ℚ) ^ 2 / 126) <
      1325 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 126 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_127 :
    barrierV2 127 ^ 2 / 127 < (14099 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 127 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 127 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 127 +
      (4451662 / 100000000) * (-96 / 100) ^ 127 +
      (2545398 / 100000000) * (88 / 100) ^ 127 +
      (-4932634 / 100000000) * (95 / 100) ^ 127 +
      (11618157 / 100000000) * (984 / 1000) ^ 127 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 127 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 127 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 127 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 127 : ℚ) ^ 2 / 127) <
      14099 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 127 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_128 :
    barrierV2 128 ^ 2 / 128 < (2348 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 128 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 128 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 128 +
      (4451662 / 100000000) * (-96 / 100) ^ 128 +
      (2545398 / 100000000) * (88 / 100) ^ 128 +
      (-4932634 / 100000000) * (95 / 100) ^ 128 +
      (11618157 / 100000000) * (984 / 1000) ^ 128 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 128 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 128 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 128 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 128 : ℚ) ^ 2 / 128) <
      2348 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 128 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_128 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (120 + k + 1) ^ 2 / ((120 + k + 1 : ℕ) : ℝ)) ≤
      (41725 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_121.le) barrierV2_norm_term_122.le) barrierV2_norm_term_123.le) barrierV2_norm_term_124.le) barrierV2_norm_term_125.le) barrierV2_norm_term_126.le) barrierV2_norm_term_127.le) barrierV2_norm_term_128.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
