import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock112.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_105 :
    barrierV2 105 ^ 2 / 105 < (3246 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 105 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 105 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 105 +
      (4451662 / 100000000) * (-96 / 100) ^ 105 +
      (2545398 / 100000000) * (88 / 100) ^ 105 +
      (-4932634 / 100000000) * (95 / 100) ^ 105 +
      (11618157 / 100000000) * (984 / 1000) ^ 105 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 105 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 105 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 105 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 105 : ℚ) ^ 2 / 105) <
      3246 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 105 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_106 :
    barrierV2 106 ^ 2 / 106 < (3121 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 106 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 106 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 106 +
      (4451662 / 100000000) * (-96 / 100) ^ 106 +
      (2545398 / 100000000) * (88 / 100) ^ 106 +
      (-4932634 / 100000000) * (95 / 100) ^ 106 +
      (11618157 / 100000000) * (984 / 1000) ^ 106 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 106 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 106 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 106 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 106 : ℚ) ^ 2 / 106) <
      3121 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 106 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_107 :
    barrierV2 107 ^ 2 / 107 < (31130 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 107 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 107 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 107 +
      (4451662 / 100000000) * (-96 / 100) ^ 107 +
      (2545398 / 100000000) * (88 / 100) ^ 107 +
      (-4932634 / 100000000) * (95 / 100) ^ 107 +
      (11618157 / 100000000) * (984 / 1000) ^ 107 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 107 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 107 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 107 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 107 : ℚ) ^ 2 / 107) <
      31130 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 107 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_108 :
    barrierV2 108 ^ 2 / 108 < (5260 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 108 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 108 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 108 +
      (4451662 / 100000000) * (-96 / 100) ^ 108 +
      (2545398 / 100000000) * (88 / 100) ^ 108 +
      (-4932634 / 100000000) * (95 / 100) ^ 108 +
      (11618157 / 100000000) * (984 / 1000) ^ 108 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 108 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 108 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 108 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 108 : ℚ) ^ 2 / 108) <
      5260 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 108 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_109 :
    barrierV2 109 ^ 2 / 109 < (2754 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 109 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 109 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 109 +
      (4451662 / 100000000) * (-96 / 100) ^ 109 +
      (2545398 / 100000000) * (88 / 100) ^ 109 +
      (-4932634 / 100000000) * (95 / 100) ^ 109 +
      (11618157 / 100000000) * (984 / 1000) ^ 109 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 109 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 109 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 109 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 109 : ℚ) ^ 2 / 109) <
      2754 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 109 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_110 :
    barrierV2 110 ^ 2 / 110 < (2619 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 110 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 110 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 110 +
      (4451662 / 100000000) * (-96 / 100) ^ 110 +
      (2545398 / 100000000) * (88 / 100) ^ 110 +
      (-4932634 / 100000000) * (95 / 100) ^ 110 +
      (11618157 / 100000000) * (984 / 1000) ^ 110 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 110 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 110 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 110 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 110 : ℚ) ^ 2 / 110) <
      2619 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 110 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_111 :
    barrierV2 111 ^ 2 / 111 < (26537 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 111 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 111 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 111 +
      (4451662 / 100000000) * (-96 / 100) ^ 111 +
      (2545398 / 100000000) * (88 / 100) ^ 111 +
      (-4932634 / 100000000) * (95 / 100) ^ 111 +
      (11618157 / 100000000) * (984 / 1000) ^ 111 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 111 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 111 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 111 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 111 : ℚ) ^ 2 / 111) <
      26537 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 111 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_112 :
    barrierV2 112 ^ 2 / 112 < (4469 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 112 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 112 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 112 +
      (4451662 / 100000000) * (-96 / 100) ^ 112 +
      (2545398 / 100000000) * (88 / 100) ^ 112 +
      (-4932634 / 100000000) * (95 / 100) ^ 112 +
      (11618157 / 100000000) * (984 / 1000) ^ 112 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 112 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 112 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 112 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 112 : ℚ) ^ 2 / 112) <
      4469 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 112 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_112 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (104 + k + 1) ^ 2 / ((104 + k + 1 : ℕ) : ℝ)) ≤
      (79136 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_105.le) barrierV2_norm_term_106.le) barrierV2_norm_term_107.le) barrierV2_norm_term_108.le) barrierV2_norm_term_109.le) barrierV2_norm_term_110.le) barrierV2_norm_term_111.le) barrierV2_norm_term_112.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
