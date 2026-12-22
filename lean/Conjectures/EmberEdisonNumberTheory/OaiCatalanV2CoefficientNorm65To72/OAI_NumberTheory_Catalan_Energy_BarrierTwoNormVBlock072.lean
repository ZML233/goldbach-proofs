import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock072.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_65 :
    barrierV2 65 ^ 2 / 65 < (18446 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 65 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 65 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 65 +
      (4451662 / 100000000) * (-96 / 100) ^ 65 +
      (2545398 / 100000000) * (88 / 100) ^ 65 +
      (-4932634 / 100000000) * (95 / 100) ^ 65 +
      (11618157 / 100000000) * (984 / 1000) ^ 65 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 65 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 65 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 65 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 65 : ℚ) ^ 2 / 65) <
      18446 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 65 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_66 :
    barrierV2 66 ^ 2 / 66 < (21684 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 66 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 66 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 66 +
      (4451662 / 100000000) * (-96 / 100) ^ 66 +
      (2545398 / 100000000) * (88 / 100) ^ 66 +
      (-4932634 / 100000000) * (95 / 100) ^ 66 +
      (11618157 / 100000000) * (984 / 1000) ^ 66 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 66 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 66 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 66 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 66 : ℚ) ^ 2 / 66) <
      21684 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 66 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_67 :
    barrierV2 67 ^ 2 / 67 < (159780 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 67 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 67 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 67 +
      (4451662 / 100000000) * (-96 / 100) ^ 67 +
      (2545398 / 100000000) * (88 / 100) ^ 67 +
      (-4932634 / 100000000) * (95 / 100) ^ 67 +
      (11618157 / 100000000) * (984 / 1000) ^ 67 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 67 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 67 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 67 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 67 : ℚ) ^ 2 / 67) <
      159780 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 67 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_68 :
    barrierV2 68 ^ 2 / 68 < (28167 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 68 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 68 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 68 +
      (4451662 / 100000000) * (-96 / 100) ^ 68 +
      (2545398 / 100000000) * (88 / 100) ^ 68 +
      (-4932634 / 100000000) * (95 / 100) ^ 68 +
      (11618157 / 100000000) * (984 / 1000) ^ 68 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 68 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 68 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 68 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 68 : ℚ) ^ 2 / 68) <
      28167 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 68 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_69 :
    barrierV2 69 ^ 2 / 69 < (15321 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 69 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 69 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 69 +
      (4451662 / 100000000) * (-96 / 100) ^ 69 +
      (2545398 / 100000000) * (88 / 100) ^ 69 +
      (-4932634 / 100000000) * (95 / 100) ^ 69 +
      (11618157 / 100000000) * (984 / 1000) ^ 69 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 69 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 69 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 69 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 69 : ℚ) ^ 2 / 69) <
      15321 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 69 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_70 :
    barrierV2 70 ^ 2 / 70 < (17482 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 70 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 70 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 70 +
      (4451662 / 100000000) * (-96 / 100) ^ 70 +
      (2545398 / 100000000) * (88 / 100) ^ 70 +
      (-4932634 / 100000000) * (95 / 100) ^ 70 +
      (11618157 / 100000000) * (984 / 1000) ^ 70 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 70 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 70 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 70 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 70 : ℚ) ^ 2 / 70) <
      17482 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 70 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_71 :
    barrierV2 71 ^ 2 / 71 < (135138 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 71 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 71 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 71 +
      (4451662 / 100000000) * (-96 / 100) ^ 71 +
      (2545398 / 100000000) * (88 / 100) ^ 71 +
      (-4932634 / 100000000) * (95 / 100) ^ 71 +
      (11618157 / 100000000) * (984 / 1000) ^ 71 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 71 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 71 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 71 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 71 : ℚ) ^ 2 / 71) <
      135138 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 71 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_72 :
    barrierV2 72 ^ 2 / 72 < (23745 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 72 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 72 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 72 +
      (4451662 / 100000000) * (-96 / 100) ^ 72 +
      (2545398 / 100000000) * (88 / 100) ^ 72 +
      (-4932634 / 100000000) * (95 / 100) ^ 72 +
      (11618157 / 100000000) * (984 / 1000) ^ 72 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 72 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 72 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 72 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 72 : ℚ) ^ 2 / 72) <
      23745 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 72 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_72 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (64 + k + 1) ^ 2 / ((64 + k + 1 : ℕ) : ℝ)) ≤
      (419763 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_65.le) barrierV2_norm_term_66.le) barrierV2_norm_term_67.le) barrierV2_norm_term_68.le) barrierV2_norm_term_69.le) barrierV2_norm_term_70.le) barrierV2_norm_term_71.le) barrierV2_norm_term_72.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
