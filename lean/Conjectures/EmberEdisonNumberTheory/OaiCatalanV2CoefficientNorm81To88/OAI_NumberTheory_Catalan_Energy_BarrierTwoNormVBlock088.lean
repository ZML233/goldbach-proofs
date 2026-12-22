import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock088.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_81 :
    barrierV2 81 ^ 2 / 81 < (8964 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 81 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 81 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 81 +
      (4451662 / 100000000) * (-96 / 100) ^ 81 +
      (2545398 / 100000000) * (88 / 100) ^ 81 +
      (-4932634 / 100000000) * (95 / 100) ^ 81 +
      (11618157 / 100000000) * (984 / 1000) ^ 81 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 81 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 81 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 81 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 81 : ℚ) ^ 2 / 81) <
      8964 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 81 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_82 :
    barrierV2 82 ^ 2 / 82 < (9494 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 82 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 82 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 82 +
      (4451662 / 100000000) * (-96 / 100) ^ 82 +
      (2545398 / 100000000) * (88 / 100) ^ 82 +
      (-4932634 / 100000000) * (95 / 100) ^ 82 +
      (11618157 / 100000000) * (984 / 1000) ^ 82 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 82 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 82 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 82 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 82 : ℚ) ^ 2 / 82) <
      9494 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 82 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_83 :
    barrierV2 83 ^ 2 / 83 < (82268 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 83 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 83 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 83 +
      (4451662 / 100000000) * (-96 / 100) ^ 83 +
      (2545398 / 100000000) * (88 / 100) ^ 83 +
      (-4932634 / 100000000) * (95 / 100) ^ 83 +
      (11618157 / 100000000) * (984 / 1000) ^ 83 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 83 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 83 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 83 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 83 : ℚ) ^ 2 / 83) <
      82268 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 83 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_84 :
    barrierV2 84 ^ 2 / 84 < (14261 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 84 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 84 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 84 +
      (4451662 / 100000000) * (-96 / 100) ^ 84 +
      (2545398 / 100000000) * (88 / 100) ^ 84 +
      (-4932634 / 100000000) * (95 / 100) ^ 84 +
      (11618157 / 100000000) * (984 / 1000) ^ 84 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 84 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 84 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 84 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 84 : ℚ) ^ 2 / 84) <
      14261 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 84 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_85 :
    barrierV2 85 ^ 2 / 85 < (7536 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 85 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 85 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 85 +
      (4451662 / 100000000) * (-96 / 100) ^ 85 +
      (2545398 / 100000000) * (88 / 100) ^ 85 +
      (-4932634 / 100000000) * (95 / 100) ^ 85 +
      (11618157 / 100000000) * (984 / 1000) ^ 85 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 85 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 85 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 85 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 85 : ℚ) ^ 2 / 85) <
      7536 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 85 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_86 :
    barrierV2 86 ^ 2 / 86 < (7820 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 86 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 86 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 86 +
      (4451662 / 100000000) * (-96 / 100) ^ 86 +
      (2545398 / 100000000) * (88 / 100) ^ 86 +
      (-4932634 / 100000000) * (95 / 100) ^ 86 +
      (11618157 / 100000000) * (984 / 1000) ^ 86 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 86 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 86 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 86 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 86 : ℚ) ^ 2 / 86) <
      7820 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 86 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_87 :
    barrierV2 87 ^ 2 / 87 < (69843 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 87 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 87 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 87 +
      (4451662 / 100000000) * (-96 / 100) ^ 87 +
      (2545398 / 100000000) * (88 / 100) ^ 87 +
      (-4932634 / 100000000) * (95 / 100) ^ 87 +
      (11618157 / 100000000) * (984 / 1000) ^ 87 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 87 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 87 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 87 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 87 : ℚ) ^ 2 / 87) <
      69843 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 87 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_88 :
    barrierV2 88 ^ 2 / 88 < (12050 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 88 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 88 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 88 +
      (4451662 / 100000000) * (-96 / 100) ^ 88 +
      (2545398 / 100000000) * (88 / 100) ^ 88 +
      (-4932634 / 100000000) * (95 / 100) ^ 88 +
      (11618157 / 100000000) * (984 / 1000) ^ 88 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 88 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 88 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 88 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 88 : ℚ) ^ 2 / 88) <
      12050 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 88 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_88 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (80 + k + 1) ^ 2 / ((80 + k + 1 : ℕ) : ℝ)) ≤
      (212236 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_81.le) barrierV2_norm_term_82.le) barrierV2_norm_term_83.le) barrierV2_norm_term_84.le) barrierV2_norm_term_85.le) barrierV2_norm_term_86.le) barrierV2_norm_term_87.le) barrierV2_norm_term_88.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
