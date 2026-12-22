import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock176.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_169 :
    barrierV2 169 ^ 2 / 169 < (260 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 169 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 169 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 169 +
      (4451662 / 100000000) * (-96 / 100) ^ 169 +
      (2545398 / 100000000) * (88 / 100) ^ 169 +
      (-4932634 / 100000000) * (95 / 100) ^ 169 +
      (11618157 / 100000000) * (984 / 1000) ^ 169 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 169 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 169 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 169 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 169 : ℚ) ^ 2 / 169) <
      260 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 169 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_170 :
    barrierV2 170 ^ 2 / 170 < (228 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 170 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 170 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 170 +
      (4451662 / 100000000) * (-96 / 100) ^ 170 +
      (2545398 / 100000000) * (88 / 100) ^ 170 +
      (-4932634 / 100000000) * (95 / 100) ^ 170 +
      (11618157 / 100000000) * (984 / 1000) ^ 170 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 170 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 170 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 170 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 170 : ℚ) ^ 2 / 170) <
      228 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 170 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_171 :
    barrierV2 171 ^ 2 / 171 < (2590 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 171 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 171 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 171 +
      (4451662 / 100000000) * (-96 / 100) ^ 171 +
      (2545398 / 100000000) * (88 / 100) ^ 171 +
      (-4932634 / 100000000) * (95 / 100) ^ 171 +
      (11618157 / 100000000) * (984 / 1000) ^ 171 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 171 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 171 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 171 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 171 : ℚ) ^ 2 / 171) <
      2590 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 171 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_172 :
    barrierV2 172 ^ 2 / 172 < (424 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 172 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 172 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 172 +
      (4451662 / 100000000) * (-96 / 100) ^ 172 +
      (2545398 / 100000000) * (88 / 100) ^ 172 +
      (-4932634 / 100000000) * (95 / 100) ^ 172 +
      (11618157 / 100000000) * (984 / 1000) ^ 172 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 172 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 172 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 172 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 172 : ℚ) ^ 2 / 172) <
      424 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 172 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_173 :
    barrierV2 173 ^ 2 / 173 < (223 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 173 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 173 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 173 +
      (4451662 / 100000000) * (-96 / 100) ^ 173 +
      (2545398 / 100000000) * (88 / 100) ^ 173 +
      (-4932634 / 100000000) * (95 / 100) ^ 173 +
      (11618157 / 100000000) * (984 / 1000) ^ 173 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 173 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 173 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 173 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 173 : ℚ) ^ 2 / 173) <
      223 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 173 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_174 :
    barrierV2 174 ^ 2 / 174 < (196 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 174 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 174 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 174 +
      (4451662 / 100000000) * (-96 / 100) ^ 174 +
      (2545398 / 100000000) * (88 / 100) ^ 174 +
      (-4932634 / 100000000) * (95 / 100) ^ 174 +
      (11618157 / 100000000) * (984 / 1000) ^ 174 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 174 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 174 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 174 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 174 : ℚ) ^ 2 / 174) <
      196 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 174 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_175 :
    barrierV2 175 ^ 2 / 175 < (2227 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 175 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 175 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 175 +
      (4451662 / 100000000) * (-96 / 100) ^ 175 +
      (2545398 / 100000000) * (88 / 100) ^ 175 +
      (-4932634 / 100000000) * (95 / 100) ^ 175 +
      (11618157 / 100000000) * (984 / 1000) ^ 175 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 175 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 175 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 175 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 175 : ℚ) ^ 2 / 175) <
      2227 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 175 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_176 :
    barrierV2 176 ^ 2 / 176 < (365 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 176 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 176 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 176 +
      (4451662 / 100000000) * (-96 / 100) ^ 176 +
      (2545398 / 100000000) * (88 / 100) ^ 176 +
      (-4932634 / 100000000) * (95 / 100) ^ 176 +
      (11618157 / 100000000) * (984 / 1000) ^ 176 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 176 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 176 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 176 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 176 : ℚ) ^ 2 / 176) <
      365 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 176 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_176 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (168 + k + 1) ^ 2 / ((168 + k + 1 : ℕ) : ℝ)) ≤
      (6513 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_169.le) barrierV2_norm_term_170.le) barrierV2_norm_term_171.le) barrierV2_norm_term_172.le) barrierV2_norm_term_173.le) barrierV2_norm_term_174.le) barrierV2_norm_term_175.le) barrierV2_norm_term_176.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
