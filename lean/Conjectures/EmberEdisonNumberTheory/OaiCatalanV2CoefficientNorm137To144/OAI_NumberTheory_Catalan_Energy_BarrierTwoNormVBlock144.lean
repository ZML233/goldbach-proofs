import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock144.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_137 :
    barrierV2 137 ^ 2 / 137 < (895 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 137 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 137 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 137 +
      (4451662 / 100000000) * (-96 / 100) ^ 137 +
      (2545398 / 100000000) * (88 / 100) ^ 137 +
      (-4932634 / 100000000) * (95 / 100) ^ 137 +
      (11618157 / 100000000) * (984 / 1000) ^ 137 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 137 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 137 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 137 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 137 : ℚ) ^ 2 / 137) <
      895 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 137 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_138 :
    barrierV2 138 ^ 2 / 138 < (809 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 138 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 138 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 138 +
      (4451662 / 100000000) * (-96 / 100) ^ 138 +
      (2545398 / 100000000) * (88 / 100) ^ 138 +
      (-4932634 / 100000000) * (95 / 100) ^ 138 +
      (11618157 / 100000000) * (984 / 1000) ^ 138 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 138 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 138 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 138 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 138 : ℚ) ^ 2 / 138) <
      809 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 138 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_139 :
    barrierV2 139 ^ 2 / 139 < (8827 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 139 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 139 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 139 +
      (4451662 / 100000000) * (-96 / 100) ^ 139 +
      (2545398 / 100000000) * (88 / 100) ^ 139 +
      (-4932634 / 100000000) * (95 / 100) ^ 139 +
      (11618157 / 100000000) * (984 / 1000) ^ 139 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 139 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 139 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 139 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 139 : ℚ) ^ 2 / 139) <
      8827 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 139 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_140 :
    barrierV2 140 ^ 2 / 140 < (1461 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 140 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 140 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 140 +
      (4451662 / 100000000) * (-96 / 100) ^ 140 +
      (2545398 / 100000000) * (88 / 100) ^ 140 +
      (-4932634 / 100000000) * (95 / 100) ^ 140 +
      (11618157 / 100000000) * (984 / 1000) ^ 140 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 140 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 140 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 140 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 140 : ℚ) ^ 2 / 140) <
      1461 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 140 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_141 :
    barrierV2 141 ^ 2 / 141 < (765 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 141 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 141 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 141 +
      (4451662 / 100000000) * (-96 / 100) ^ 141 +
      (2545398 / 100000000) * (88 / 100) ^ 141 +
      (-4932634 / 100000000) * (95 / 100) ^ 141 +
      (11618157 / 100000000) * (984 / 1000) ^ 141 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 141 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 141 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 141 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 141 : ℚ) ^ 2 / 141) <
      765 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 141 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_142 :
    barrierV2 142 ^ 2 / 142 < (688 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 142 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 142 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 142 +
      (4451662 / 100000000) * (-96 / 100) ^ 142 +
      (2545398 / 100000000) * (88 / 100) ^ 142 +
      (-4932634 / 100000000) * (95 / 100) ^ 142 +
      (11618157 / 100000000) * (984 / 1000) ^ 142 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 142 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 142 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 142 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 142 : ℚ) ^ 2 / 142) <
      688 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 142 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_143 :
    barrierV2 143 ^ 2 / 143 < (7559 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 143 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 143 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 143 +
      (4451662 / 100000000) * (-96 / 100) ^ 143 +
      (2545398 / 100000000) * (88 / 100) ^ 143 +
      (-4932634 / 100000000) * (95 / 100) ^ 143 +
      (11618157 / 100000000) * (984 / 1000) ^ 143 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 143 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 143 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 143 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 143 : ℚ) ^ 2 / 143) <
      7559 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 143 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_144 :
    barrierV2 144 ^ 2 / 144 < (1249 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 144 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 144 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 144 +
      (4451662 / 100000000) * (-96 / 100) ^ 144 +
      (2545398 / 100000000) * (88 / 100) ^ 144 +
      (-4932634 / 100000000) * (95 / 100) ^ 144 +
      (11618157 / 100000000) * (984 / 1000) ^ 144 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 144 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 144 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 144 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 144 : ℚ) ^ 2 / 144) <
      1249 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 144 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_144 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (136 + k + 1) ^ 2 / ((136 + k + 1 : ℕ) : ℝ)) ≤
      (22253 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_137.le) barrierV2_norm_term_138.le) barrierV2_norm_term_139.le) barrierV2_norm_term_140.le) barrierV2_norm_term_141.le) barrierV2_norm_term_142.le) barrierV2_norm_term_143.le) barrierV2_norm_term_144.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
