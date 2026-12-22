import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock096.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_89 :
    barrierV2 89 ^ 2 / 89 < (6348 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 89 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 89 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 89 +
      (4451662 / 100000000) * (-96 / 100) ^ 89 +
      (2545398 / 100000000) * (88 / 100) ^ 89 +
      (-4932634 / 100000000) * (95 / 100) ^ 89 +
      (11618157 / 100000000) * (984 / 1000) ^ 89 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 89 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 89 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 89 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 89 : ℚ) ^ 2 / 89) <
      6348 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 89 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_90 :
    barrierV2 90 ^ 2 / 90 < (6466 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 90 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 90 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 90 +
      (4451662 / 100000000) * (-96 / 100) ^ 90 +
      (2545398 / 100000000) * (88 / 100) ^ 90 +
      (-4932634 / 100000000) * (95 / 100) ^ 90 +
      (11618157 / 100000000) * (984 / 1000) ^ 90 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 90 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 90 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 90 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 90 : ℚ) ^ 2 / 90) <
      6466 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 90 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_91 :
    barrierV2 91 ^ 2 / 91 < (59338 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 91 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 91 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 91 +
      (4451662 / 100000000) * (-96 / 100) ^ 91 +
      (2545398 / 100000000) * (88 / 100) ^ 91 +
      (-4932634 / 100000000) * (95 / 100) ^ 91 +
      (11618157 / 100000000) * (984 / 1000) ^ 91 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 91 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 91 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 91 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 91 : ℚ) ^ 2 / 91) <
      59338 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 91 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_92 :
    barrierV2 92 ^ 2 / 92 < (10190 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 92 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 92 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 92 +
      (4451662 / 100000000) * (-96 / 100) ^ 92 +
      (2545398 / 100000000) * (88 / 100) ^ 92 +
      (-4932634 / 100000000) * (95 / 100) ^ 92 +
      (11618157 / 100000000) * (984 / 1000) ^ 92 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 92 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 92 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 92 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 92 : ℚ) ^ 2 / 92) <
      10190 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 92 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_93 :
    barrierV2 93 ^ 2 / 93 < (5357 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 93 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 93 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 93 +
      (4451662 / 100000000) * (-96 / 100) ^ 93 +
      (2545398 / 100000000) * (88 / 100) ^ 93 +
      (-4932634 / 100000000) * (95 / 100) ^ 93 +
      (11618157 / 100000000) * (984 / 1000) ^ 93 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 93 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 93 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 93 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 93 : ℚ) ^ 2 / 93) <
      5357 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 93 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_94 :
    barrierV2 94 ^ 2 / 94 < (5365 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 94 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 94 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 94 +
      (4451662 / 100000000) * (-96 / 100) ^ 94 +
      (2545398 / 100000000) * (88 / 100) ^ 94 +
      (-4932634 / 100000000) * (95 / 100) ^ 94 +
      (11618157 / 100000000) * (984 / 1000) ^ 94 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 94 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 94 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 94 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 94 : ℚ) ^ 2 / 94) <
      5365 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 94 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_95 :
    barrierV2 95 ^ 2 / 95 < (50450 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 95 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 95 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 95 +
      (4451662 / 100000000) * (-96 / 100) ^ 95 +
      (2545398 / 100000000) * (88 / 100) ^ 95 +
      (-4932634 / 100000000) * (95 / 100) ^ 95 +
      (11618157 / 100000000) * (984 / 1000) ^ 95 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 95 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 95 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 95 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 95 : ℚ) ^ 2 / 95) <
      50450 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 95 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_96 :
    barrierV2 96 ^ 2 / 96 < (8626 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 96 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 96 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 96 +
      (4451662 / 100000000) * (-96 / 100) ^ 96 +
      (2545398 / 100000000) * (88 / 100) ^ 96 +
      (-4932634 / 100000000) * (95 / 100) ^ 96 +
      (11618157 / 100000000) * (984 / 1000) ^ 96 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 96 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 96 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 96 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 96 : ℚ) ^ 2 / 96) <
      8626 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 96 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_96 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (88 + k + 1) ^ 2 / ((88 + k + 1 : ℕ) : ℝ)) ≤
      (152140 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_89.le) barrierV2_norm_term_90.le) barrierV2_norm_term_91.le) barrierV2_norm_term_92.le) barrierV2_norm_term_93.le) barrierV2_norm_term_94.le) barrierV2_norm_term_95.le) barrierV2_norm_term_96.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
