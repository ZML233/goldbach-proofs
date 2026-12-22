import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock056.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_49 :
    barrierV2 49 ^ 2 / 49 < (41395 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 49 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 49 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 49 +
      (4451662 / 100000000) * (-96 / 100) ^ 49 +
      (2545398 / 100000000) * (88 / 100) ^ 49 +
      (-4932634 / 100000000) * (95 / 100) ^ 49 +
      (11618157 / 100000000) * (984 / 1000) ^ 49 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 49 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 49 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 49 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 49 : ℚ) ^ 2 / 49) <
      41395 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 49 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_50 :
    barrierV2 50 ^ 2 / 50 < (56252 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 50 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 50 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 50 +
      (4451662 / 100000000) * (-96 / 100) ^ 50 +
      (2545398 / 100000000) * (88 / 100) ^ 50 +
      (-4932634 / 100000000) * (95 / 100) ^ 50 +
      (11618157 / 100000000) * (984 / 1000) ^ 50 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 50 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 50 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 50 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 50 : ℚ) ^ 2 / 50) <
      56252 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 50 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_51 :
    barrierV2 51 ^ 2 / 51 < (317915 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 51 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 51 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 51 +
      (4451662 / 100000000) * (-96 / 100) ^ 51 +
      (2545398 / 100000000) * (88 / 100) ^ 51 +
      (-4932634 / 100000000) * (95 / 100) ^ 51 +
      (11618157 / 100000000) * (984 / 1000) ^ 51 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 51 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 51 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 51 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 51 : ℚ) ^ 2 / 51) <
      317915 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 51 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_52 :
    barrierV2 52 ^ 2 / 52 < (55307 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 52 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 52 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 52 +
      (4451662 / 100000000) * (-96 / 100) ^ 52 +
      (2545398 / 100000000) * (88 / 100) ^ 52 +
      (-4932634 / 100000000) * (95 / 100) ^ 52 +
      (11618157 / 100000000) * (984 / 1000) ^ 52 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 52 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 52 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 52 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 52 : ℚ) ^ 2 / 52) <
      55307 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 52 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_53 :
    barrierV2 53 ^ 2 / 53 < (33358 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 53 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 53 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 53 +
      (4451662 / 100000000) * (-96 / 100) ^ 53 +
      (2545398 / 100000000) * (88 / 100) ^ 53 +
      (-4932634 / 100000000) * (95 / 100) ^ 53 +
      (11618157 / 100000000) * (984 / 1000) ^ 53 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 53 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 53 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 53 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 53 : ℚ) ^ 2 / 53) <
      33358 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 53 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_54 :
    barrierV2 54 ^ 2 / 54 < (43560 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 54 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 54 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 54 +
      (4451662 / 100000000) * (-96 / 100) ^ 54 +
      (2545398 / 100000000) * (88 / 100) ^ 54 +
      (-4932634 / 100000000) * (95 / 100) ^ 54 +
      (11618157 / 100000000) * (984 / 1000) ^ 54 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 54 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 54 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 54 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 54 : ℚ) ^ 2 / 54) <
      43560 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 54 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_55 :
    barrierV2 55 ^ 2 / 55 < (266670 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 55 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 55 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 55 +
      (4451662 / 100000000) * (-96 / 100) ^ 55 +
      (2545398 / 100000000) * (88 / 100) ^ 55 +
      (-4932634 / 100000000) * (95 / 100) ^ 55 +
      (11618157 / 100000000) * (984 / 1000) ^ 55 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 55 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 55 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 55 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 55 : ℚ) ^ 2 / 55) <
      266670 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 55 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_56 :
    barrierV2 56 ^ 2 / 56 < (46867 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 56 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 56 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 56 +
      (4451662 / 100000000) * (-96 / 100) ^ 56 +
      (2545398 / 100000000) * (88 / 100) ^ 56 +
      (-4932634 / 100000000) * (95 / 100) ^ 56 +
      (11618157 / 100000000) * (984 / 1000) ^ 56 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 56 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 56 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 56 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 56 : ℚ) ^ 2 / 56) <
      46867 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 56 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_56 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (48 + k + 1) ^ 2 / ((48 + k + 1 : ℕ) : ℝ)) ≤
      (861324 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_49.le) barrierV2_norm_term_50.le) barrierV2_norm_term_51.le) barrierV2_norm_term_52.le) barrierV2_norm_term_53.le) barrierV2_norm_term_54.le) barrierV2_norm_term_55.le) barrierV2_norm_term_56.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
