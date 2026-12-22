import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock168.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_161 :
    barrierV2 161 ^ 2 / 161 < (352 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 161 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 161 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 161 +
      (4451662 / 100000000) * (-96 / 100) ^ 161 +
      (2545398 / 100000000) * (88 / 100) ^ 161 +
      (-4932634 / 100000000) * (95 / 100) ^ 161 +
      (11618157 / 100000000) * (984 / 1000) ^ 161 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 161 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 161 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 161 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 161 : ℚ) ^ 2 / 161) <
      352 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 161 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_162 :
    barrierV2 162 ^ 2 / 162 < (311 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 162 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 162 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 162 +
      (4451662 / 100000000) * (-96 / 100) ^ 162 +
      (2545398 / 100000000) * (88 / 100) ^ 162 +
      (-4932634 / 100000000) * (95 / 100) ^ 162 +
      (11618157 / 100000000) * (984 / 1000) ^ 162 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 162 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 162 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 162 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 162 : ℚ) ^ 2 / 162) <
      311 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 162 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_163 :
    barrierV2 163 ^ 2 / 163 < (3509 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 163 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 163 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 163 +
      (4451662 / 100000000) * (-96 / 100) ^ 163 +
      (2545398 / 100000000) * (88 / 100) ^ 163 +
      (-4932634 / 100000000) * (95 / 100) ^ 163 +
      (11618157 / 100000000) * (984 / 1000) ^ 163 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 163 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 163 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 163 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 163 : ℚ) ^ 2 / 163) <
      3509 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 163 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_164 :
    barrierV2 164 ^ 2 / 164 < (576 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 164 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 164 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 164 +
      (4451662 / 100000000) * (-96 / 100) ^ 164 +
      (2545398 / 100000000) * (88 / 100) ^ 164 +
      (-4932634 / 100000000) * (95 / 100) ^ 164 +
      (11618157 / 100000000) * (984 / 1000) ^ 164 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 164 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 164 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 164 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 164 : ℚ) ^ 2 / 164) <
      576 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 164 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_165 :
    barrierV2 165 ^ 2 / 165 < (302 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 165 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 165 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 165 +
      (4451662 / 100000000) * (-96 / 100) ^ 165 +
      (2545398 / 100000000) * (88 / 100) ^ 165 +
      (-4932634 / 100000000) * (95 / 100) ^ 165 +
      (11618157 / 100000000) * (984 / 1000) ^ 165 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 165 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 165 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 165 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 165 : ℚ) ^ 2 / 165) <
      302 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 165 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_166 :
    barrierV2 166 ^ 2 / 166 < (267 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 166 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 166 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 166 +
      (4451662 / 100000000) * (-96 / 100) ^ 166 +
      (2545398 / 100000000) * (88 / 100) ^ 166 +
      (-4932634 / 100000000) * (95 / 100) ^ 166 +
      (11618157 / 100000000) * (984 / 1000) ^ 166 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 166 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 166 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 166 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 166 : ℚ) ^ 2 / 166) <
      267 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 166 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_167 :
    barrierV2 167 ^ 2 / 167 < (3014 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 167 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 167 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 167 +
      (4451662 / 100000000) * (-96 / 100) ^ 167 +
      (2545398 / 100000000) * (88 / 100) ^ 167 +
      (-4932634 / 100000000) * (95 / 100) ^ 167 +
      (11618157 / 100000000) * (984 / 1000) ^ 167 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 167 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 167 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 167 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 167 : ℚ) ^ 2 / 167) <
      3014 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 167 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_168 :
    barrierV2 168 ^ 2 / 168 < (494 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 168 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 168 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 168 +
      (4451662 / 100000000) * (-96 / 100) ^ 168 +
      (2545398 / 100000000) * (88 / 100) ^ 168 +
      (-4932634 / 100000000) * (95 / 100) ^ 168 +
      (11618157 / 100000000) * (984 / 1000) ^ 168 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 168 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 168 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 168 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 168 : ℚ) ^ 2 / 168) <
      494 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 168 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_168 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (160 + k + 1) ^ 2 / ((160 + k + 1 : ℕ) : ℝ)) ≤
      (8825 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_161.le) barrierV2_norm_term_162.le) barrierV2_norm_term_163.le) barrierV2_norm_term_164.le) barrierV2_norm_term_165.le) barrierV2_norm_term_166.le) barrierV2_norm_term_167.le) barrierV2_norm_term_168.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
