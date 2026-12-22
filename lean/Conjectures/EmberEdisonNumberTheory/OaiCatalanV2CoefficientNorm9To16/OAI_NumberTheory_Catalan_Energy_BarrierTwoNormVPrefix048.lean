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
theorem barrierV2_norm_term_9 :
    barrierV2 9 ^ 2 / 9 < (5065162 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 9 = (2742210 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 9 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((2742210 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 9 +
      (4451662 / 100000000) * (-96 / 100) ^ 9 +
      (2545398 / 100000000) * (88 / 100) ^ 9 +
      (-4932634 / 100000000) * (95 / 100) ^ 9 +
      (11618157 / 100000000) * (984 / 1000) ^ 9 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 9 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 9 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 9 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 9 : ℚ) ^ 2 / 9) <
      5065162 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 9 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_10 :
    barrierV2 10 ^ 2 / 10 < (4930284 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 10 = (-1162454 / 100000000 : ℝ) := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 10 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((-1162454 / 100000000) +
      (15199211 / 100000000) * (-8 / 10) ^ 10 +
      (4451662 / 100000000) * (-96 / 100) ^ 10 +
      (2545398 / 100000000) * (88 / 100) ^ 10 +
      (-4932634 / 100000000) * (95 / 100) ^ 10 +
      (11618157 / 100000000) * (984 / 1000) ^ 10 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 10 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 10 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 10 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 10 : ℚ) ^ 2 / 10) <
      4930284 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 10 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_11 :
    barrierV2 11 ^ 2 / 11 < (6326889 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 11 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 11 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 11 +
      (4451662 / 100000000) * (-96 / 100) ^ 11 +
      (2545398 / 100000000) * (88 / 100) ^ 11 +
      (-4932634 / 100000000) * (95 / 100) ^ 11 +
      (11618157 / 100000000) * (984 / 1000) ^ 11 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 11 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 11 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 11 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 11 : ℚ) ^ 2 / 11) <
      6326889 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 11 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_12 :
    barrierV2 12 ^ 2 / 12 < (21348 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 12 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 12 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 12 +
      (4451662 / 100000000) * (-96 / 100) ^ 12 +
      (2545398 / 100000000) * (88 / 100) ^ 12 +
      (-4932634 / 100000000) * (95 / 100) ^ 12 +
      (11618157 / 100000000) * (984 / 1000) ^ 12 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 12 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 12 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 12 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 12 : ℚ) ^ 2 / 12) <
      21348 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 12 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_13 :
    barrierV2 13 ^ 2 / 13 < (2053383 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 13 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 13 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 13 +
      (4451662 / 100000000) * (-96 / 100) ^ 13 +
      (2545398 / 100000000) * (88 / 100) ^ 13 +
      (-4932634 / 100000000) * (95 / 100) ^ 13 +
      (11618157 / 100000000) * (984 / 1000) ^ 13 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 13 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 13 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 13 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 13 : ℚ) ^ 2 / 13) <
      2053383 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 13 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_14 :
    barrierV2 14 ^ 2 / 14 < (2490942 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 14 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 14 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 14 +
      (4451662 / 100000000) * (-96 / 100) ^ 14 +
      (2545398 / 100000000) * (88 / 100) ^ 14 +
      (-4932634 / 100000000) * (95 / 100) ^ 14 +
      (11618157 / 100000000) * (984 / 1000) ^ 14 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 14 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 14 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 14 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 14 : ℚ) ^ 2 / 14) <
      2490942 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 14 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero,
    zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_15 :
    barrierV2 15 ^ 2 / 15 < (3369446 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 15 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 15 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 15 +
      (4451662 / 100000000) * (-96 / 100) ^ 15 +
      (2545398 / 100000000) * (88 / 100) ^ 15 +
      (-4932634 / 100000000) * (95 / 100) ^ 15 +
      (11618157 / 100000000) * (984 / 1000) ^ 15 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 15 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 15 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 15 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 15 : ℚ) ^ 2 / 15) <
      3369446 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 15 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_16 :
    barrierV2 16 ^ 2 / 16 < (54967 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 16 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 16 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 16 +
      (4451662 / 100000000) * (-96 / 100) ^ 16 +
      (2545398 / 100000000) * (88 / 100) ^ 16 +
      (-4932634 / 100000000) * (95 / 100) ^ 16 +
      (11618157 / 100000000) * (984 / 1000) ^ 16 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 16 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 16 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 16 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 16 : ℚ) ^ 2 / 16) <
      54967 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 16 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_16 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (8 + k + 1) ^ 2 / ((8 + k + 1 : ℕ) : ℝ)) ≤
      (24312421 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_9.le) barrierV2_norm_term_10.le) barrierV2_norm_term_11.le) barrierV2_norm_term_12.le) barrierV2_norm_term_13.le) barrierV2_norm_term_14.le) barrierV2_norm_term_15.le) barrierV2_norm_term_16.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end
end OAI.InternalCatalan
