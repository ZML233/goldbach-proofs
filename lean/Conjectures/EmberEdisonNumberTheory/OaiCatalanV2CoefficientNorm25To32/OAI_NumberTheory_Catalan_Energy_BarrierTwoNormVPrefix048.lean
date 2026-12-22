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
theorem barrierV2_norm_term_25 :
    barrierV2 25 ^ 2 / 25 < (265648 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 25 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 25 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 25 +
      (4451662 / 100000000) * (-96 / 100) ^ 25 +
      (2545398 / 100000000) * (88 / 100) ^ 25 +
      (-4932634 / 100000000) * (95 / 100) ^ 25 +
      (11618157 / 100000000) * (984 / 1000) ^ 25 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 25 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 25 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 25 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 25 : ℚ) ^ 2 / 25) <
      265648 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 25 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_26 :
    barrierV2 26 ^ 2 / 26 < (437835 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 26 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 26 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 26 +
      (4451662 / 100000000) * (-96 / 100) ^ 26 +
      (2545398 / 100000000) * (88 / 100) ^ 26 +
      (-4932634 / 100000000) * (95 / 100) ^ 26 +
      (11618157 / 100000000) * (984 / 1000) ^ 26 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 26 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 26 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 26 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 26 : ℚ) ^ 2 / 26) <
      437835 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 26 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero,
    zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_27 :
    barrierV2 27 ^ 2 / 27 < (1103608 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 27 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 27 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 27 +
      (4451662 / 100000000) * (-96 / 100) ^ 27 +
      (2545398 / 100000000) * (88 / 100) ^ 27 +
      (-4932634 / 100000000) * (95 / 100) ^ 27 +
      (11618157 / 100000000) * (984 / 1000) ^ 27 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 27 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 27 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 27 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 27 : ℚ) ^ 2 / 27) <
      1103608 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 27 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_28 :
    barrierV2 28 ^ 2 / 28 < (111715 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 28 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 28 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 28 +
      (4451662 / 100000000) * (-96 / 100) ^ 28 +
      (2545398 / 100000000) * (88 / 100) ^ 28 +
      (-4932634 / 100000000) * (95 / 100) ^ 28 +
      (11618157 / 100000000) * (984 / 1000) ^ 28 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 28 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 28 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 28 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 28 : ℚ) ^ 2 / 28) <
      111715 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 28 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_29 :
    barrierV2 29 ^ 2 / 29 < (172849 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 29 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 29 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 29 +
      (4451662 / 100000000) * (-96 / 100) ^ 29 +
      (2545398 / 100000000) * (88 / 100) ^ 29 +
      (-4932634 / 100000000) * (95 / 100) ^ 29 +
      (11618157 / 100000000) * (984 / 1000) ^ 29 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 29 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 29 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 29 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 29 : ℚ) ^ 2 / 29) <
      172849 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 29 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_30 :
    barrierV2 30 ^ 2 / 30 < (282884 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 30 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 30 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 30 +
      (4451662 / 100000000) * (-96 / 100) ^ 30 +
      (2545398 / 100000000) * (88 / 100) ^ 30 +
      (-4932634 / 100000000) * (95 / 100) ^ 30 +
      (11618157 / 100000000) * (984 / 1000) ^ 30 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 30 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 30 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 30 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 30 : ℚ) ^ 2 / 30) <
      282884 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 30 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero,
    zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_31 :
    barrierV2 31 ^ 2 / 31 < (857115 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 31 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 31 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 31 +
      (4451662 / 100000000) * (-96 / 100) ^ 31 +
      (2545398 / 100000000) * (88 / 100) ^ 31 +
      (-4932634 / 100000000) * (95 / 100) ^ 31 +
      (11618157 / 100000000) * (984 / 1000) ^ 31 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 31 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 31 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 31 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 31 : ℚ) ^ 2 / 31) <
      857115 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 31 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_32 :
    barrierV2 32 ^ 2 / 32 < (107492 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 32 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 32 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 32 +
      (4451662 / 100000000) * (-96 / 100) ^ 32 +
      (2545398 / 100000000) * (88 / 100) ^ 32 +
      (-4932634 / 100000000) * (95 / 100) ^ 32 +
      (11618157 / 100000000) * (984 / 1000) ^ 32 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 32 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 32 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 32 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 32 : ℚ) ^ 2 / 32) <
      107492 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 32 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_32 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (24 + k + 1) ^ 2 / ((24 + k + 1 : ℕ) : ℝ)) ≤
      (3339146 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_25.le) barrierV2_norm_term_26.le) barrierV2_norm_term_27.le) barrierV2_norm_term_28.le) barrierV2_norm_term_29.le) barrierV2_norm_term_30.le) barrierV2_norm_term_31.le) barrierV2_norm_term_32.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end
end OAI.InternalCatalan
