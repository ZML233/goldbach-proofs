import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock064.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_57 :
    barrierV2 57 ^ 2 / 57 < (27174 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 57 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 57 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 57 +
      (4451662 / 100000000) * (-96 / 100) ^ 57 +
      (2545398 / 100000000) * (88 / 100) ^ 57 +
      (-4932634 / 100000000) * (95 / 100) ^ 57 +
      (11618157 / 100000000) * (984 / 1000) ^ 57 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 57 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 57 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 57 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 57 : ℚ) ^ 2 / 57) <
      27174 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 57 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_58 :
    barrierV2 58 ^ 2 / 58 < (34175 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 58 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 58 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 58 +
      (4451662 / 100000000) * (-96 / 100) ^ 58 +
      (2545398 / 100000000) * (88 / 100) ^ 58 +
      (-4932634 / 100000000) * (95 / 100) ^ 58 +
      (11618157 / 100000000) * (984 / 1000) ^ 58 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 58 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 58 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 58 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 58 : ℚ) ^ 2 / 58) <
      34175 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 58 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_59 :
    barrierV2 59 ^ 2 / 59 < (224355 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 59 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 59 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 59 +
      (4451662 / 100000000) * (-96 / 100) ^ 59 +
      (2545398 / 100000000) * (88 / 100) ^ 59 +
      (-4932634 / 100000000) * (95 / 100) ^ 59 +
      (11618157 / 100000000) * (984 / 1000) ^ 59 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 59 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 59 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 59 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 59 : ℚ) ^ 2 / 59) <
      224355 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 59 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_60 :
    barrierV2 60 ^ 2 / 60 < (39602 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 60 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 60 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 60 +
      (4451662 / 100000000) * (-96 / 100) ^ 60 +
      (2545398 / 100000000) * (88 / 100) ^ 60 +
      (-4932634 / 100000000) * (95 / 100) ^ 60 +
      (11618157 / 100000000) * (984 / 1000) ^ 60 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 60 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 60 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 60 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 60 : ℚ) ^ 2 / 60) <
      39602 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 60 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_61 :
    barrierV2 61 ^ 2 / 61 < (22318 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 61 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 61 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 61 +
      (4451662 / 100000000) * (-96 / 100) ^ 61 +
      (2545398 / 100000000) * (88 / 100) ^ 61 +
      (-4932634 / 100000000) * (95 / 100) ^ 61 +
      (11618157 / 100000000) * (984 / 1000) ^ 61 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 61 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 61 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 61 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 61 : ℚ) ^ 2 / 61) <
      22318 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 61 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_62 :
    barrierV2 62 ^ 2 / 62 < (27101 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 62 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 62 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 62 +
      (4451662 / 100000000) * (-96 / 100) ^ 62 +
      (2545398 / 100000000) * (88 / 100) ^ 62 +
      (-4932634 / 100000000) * (95 / 100) ^ 62 +
      (11618157 / 100000000) * (984 / 1000) ^ 62 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 62 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 62 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 62 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 62 : ℚ) ^ 2 / 62) <
      27101 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 62 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_63 :
    barrierV2 63 ^ 2 / 63 < (189173 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 63 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 63 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 63 +
      (4451662 / 100000000) * (-96 / 100) ^ 63 +
      (2545398 / 100000000) * (88 / 100) ^ 63 +
      (-4932634 / 100000000) * (95 / 100) ^ 63 +
      (11618157 / 100000000) * (984 / 1000) ^ 63 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 63 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 63 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 63 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 63 : ℚ) ^ 2 / 63) <
      189173 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 63 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_64 :
    barrierV2 64 ^ 2 / 64 < (33410 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 64 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 64 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 64 +
      (4451662 / 100000000) * (-96 / 100) ^ 64 +
      (2545398 / 100000000) * (88 / 100) ^ 64 +
      (-4932634 / 100000000) * (95 / 100) ^ 64 +
      (11618157 / 100000000) * (984 / 1000) ^ 64 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 64 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 64 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 64 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 64 : ℚ) ^ 2 / 64) <
      33410 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 64 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_64 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (56 + k + 1) ^ 2 / ((56 + k + 1 : ℕ) : ℝ)) ≤
      (597308 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_57.le) barrierV2_norm_term_58.le) barrierV2_norm_term_59.le) barrierV2_norm_term_60.le) barrierV2_norm_term_61.le) barrierV2_norm_term_62.le) barrierV2_norm_term_63.le) barrierV2_norm_term_64.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
