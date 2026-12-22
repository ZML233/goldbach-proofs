import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock080.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_73 :
    barrierV2 73 ^ 2 / 73 < (12775 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 73 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 73 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 73 +
      (4451662 / 100000000) * (-96 / 100) ^ 73 +
      (2545398 / 100000000) * (88 / 100) ^ 73 +
      (-4932634 / 100000000) * (95 / 100) ^ 73 +
      (11618157 / 100000000) * (984 / 1000) ^ 73 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 73 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 73 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 73 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 73 : ℚ) ^ 2 / 73) <
      12775 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 73 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_74 :
    barrierV2 74 ^ 2 / 74 < (14186 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 74 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 74 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 74 +
      (4451662 / 100000000) * (-96 / 100) ^ 74 +
      (2545398 / 100000000) * (88 / 100) ^ 74 +
      (-4932634 / 100000000) * (95 / 100) ^ 74 +
      (11618157 / 100000000) * (984 / 1000) ^ 74 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 74 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 74 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 74 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 74 : ℚ) ^ 2 / 74) <
      14186 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 74 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_75 :
    barrierV2 75 ^ 2 / 75 < (114425 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 75 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 75 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 75 +
      (4451662 / 100000000) * (-96 / 100) ^ 75 +
      (2545398 / 100000000) * (88 / 100) ^ 75 +
      (-4932634 / 100000000) * (95 / 100) ^ 75 +
      (11618157 / 100000000) * (984 / 1000) ^ 75 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 75 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 75 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 75 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 75 : ℚ) ^ 2 / 75) <
      114425 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 75 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_76 :
    barrierV2 76 ^ 2 / 76 < (20022 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 76 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 76 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 76 +
      (4451662 / 100000000) * (-96 / 100) ^ 76 +
      (2545398 / 100000000) * (88 / 100) ^ 76 +
      (-4932634 / 100000000) * (95 / 100) ^ 76 +
      (11618157 / 100000000) * (984 / 1000) ^ 76 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 76 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 76 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 76 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 76 : ℚ) ^ 2 / 76) <
      20022 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 76 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_77 :
    barrierV2 77 ^ 2 / 77 < (10687 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 77 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 77 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 77 +
      (4451662 / 100000000) * (-96 / 100) ^ 77 +
      (2545398 / 100000000) * (88 / 100) ^ 77 +
      (-4932634 / 100000000) * (95 / 100) ^ 77 +
      (11618157 / 100000000) * (984 / 1000) ^ 77 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 77 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 77 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 77 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 77 : ℚ) ^ 2 / 77) <
      10687 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 77 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_78 :
    barrierV2 78 ^ 2 / 78 < (11577 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 78 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 78 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 78 +
      (4451662 / 100000000) * (-96 / 100) ^ 78 +
      (2545398 / 100000000) * (88 / 100) ^ 78 +
      (-4932634 / 100000000) * (95 / 100) ^ 78 +
      (11618157 / 100000000) * (984 / 1000) ^ 78 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 78 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 78 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 78 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 78 : ℚ) ^ 2 / 78) <
      11577 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 78 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_79 :
    barrierV2 79 ^ 2 / 79 < (96981 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 79 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 79 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 79 +
      (4451662 / 100000000) * (-96 / 100) ^ 79 +
      (2545398 / 100000000) * (88 / 100) ^ 79 +
      (-4932634 / 100000000) * (95 / 100) ^ 79 +
      (11618157 / 100000000) * (984 / 1000) ^ 79 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 79 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 79 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 79 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 79 : ℚ) ^ 2 / 79) <
      96981 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 79 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_80 :
    barrierV2 80 ^ 2 / 80 < (16892 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 80 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 80 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 80 +
      (4451662 / 100000000) * (-96 / 100) ^ 80 +
      (2545398 / 100000000) * (88 / 100) ^ 80 +
      (-4932634 / 100000000) * (95 / 100) ^ 80 +
      (11618157 / 100000000) * (984 / 1000) ^ 80 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 80 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 80 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 80 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 80 : ℚ) ^ 2 / 80) <
      16892 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 80 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  have hreal := (Rat.cast_lt (K := ℝ)).mpr hq
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat] at hreal
  exact hreal

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_80 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (72 + k + 1) ^ 2 / ((72 + k + 1 : ℕ) : ℝ)) ≤
      (297545 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_73.le) barrierV2_norm_term_74.le) barrierV2_norm_term_75.le) barrierV2_norm_term_76.le) barrierV2_norm_term_77.le) barrierV2_norm_term_78.le) barrierV2_norm_term_79.le) barrierV2_norm_term_80.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
