import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock200.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_193 :
    barrierV2 193 ^ 2 / 193 < (105 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 193 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 193 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 193 +
      (4451662 / 100000000) * (-96 / 100) ^ 193 +
      (2545398 / 100000000) * (88 / 100) ^ 193 +
      (-4932634 / 100000000) * (95 / 100) ^ 193 +
      (11618157 / 100000000) * (984 / 1000) ^ 193 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 193 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 193 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 193 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 193 : ℚ) ^ 2 / 193) <
      105 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 193 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_194 :
    barrierV2 194 ^ 2 / 194 < (92 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 194 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 194 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 194 +
      (4451662 / 100000000) * (-96 / 100) ^ 194 +
      (2545398 / 100000000) * (88 / 100) ^ 194 +
      (-4932634 / 100000000) * (95 / 100) ^ 194 +
      (11618157 / 100000000) * (984 / 1000) ^ 194 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 194 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 194 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 194 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 194 : ℚ) ^ 2 / 194) <
      92 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 194 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero,
    mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_195 :
    barrierV2 195 ^ 2 / 195 < (1052 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 195 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 195 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 195 +
      (4451662 / 100000000) * (-96 / 100) ^ 195 +
      (2545398 / 100000000) * (88 / 100) ^ 195 +
      (-4932634 / 100000000) * (95 / 100) ^ 195 +
      (11618157 / 100000000) * (984 / 1000) ^ 195 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 195 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 195 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 195 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 195 : ℚ) ^ 2 / 195) <
      1052 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 195 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg,
    mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_196 :
    barrierV2 196 ^ 2 / 196 < (172 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 196 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 196 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 196 +
      (4451662 / 100000000) * (-96 / 100) ^ 196 +
      (2545398 / 100000000) * (88 / 100) ^ 196 +
      (-4932634 / 100000000) * (95 / 100) ^ 196 +
      (11618157 / 100000000) * (984 / 1000) ^ 196 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 196 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 196 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 196 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 196 : ℚ) ^ 2 / 196) <
      172 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 196 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_197 :
    barrierV2 197 ^ 2 / 197 < (91 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 197 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 197 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 197 +
      (4451662 / 100000000) * (-96 / 100) ^ 197 +
      (2545398 / 100000000) * (88 / 100) ^ 197 +
      (-4932634 / 100000000) * (95 / 100) ^ 197 +
      (11618157 / 100000000) * (984 / 1000) ^ 197 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 197 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 197 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 197 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 197 : ℚ) ^ 2 / 197) <
      91 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 197 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_198 :
    barrierV2 198 ^ 2 / 198 < (79 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 198 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 198 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 198 +
      (4451662 / 100000000) * (-96 / 100) ^ 198 +
      (2545398 / 100000000) * (88 / 100) ^ 198 +
      (-4932634 / 100000000) * (95 / 100) ^ 198 +
      (11618157 / 100000000) * (984 / 1000) ^ 198 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 198 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 198 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 198 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 198 : ℚ) ^ 2 / 198) <
      79 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 198 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero,
    mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_199 :
    barrierV2 199 ^ 2 / 199 < (907 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 199 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 199 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 199 +
      (4451662 / 100000000) * (-96 / 100) ^ 199 +
      (2545398 / 100000000) * (88 / 100) ^ 199 +
      (-4932634 / 100000000) * (95 / 100) ^ 199 +
      (11618157 / 100000000) * (984 / 1000) ^ 199 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 199 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 199 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 199 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 199 : ℚ) ^ 2 / 199) <
      907 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 199 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg,
    mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_200 :
    barrierV2 200 ^ 2 / 200 < (148 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 200 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 200 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 200 +
      (4451662 / 100000000) * (-96 / 100) ^ 200 +
      (2545398 / 100000000) * (88 / 100) ^ 200 +
      (-4932634 / 100000000) * (95 / 100) ^ 200 +
      (11618157 / 100000000) * (984 / 1000) ^ 200 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 200 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 200 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 200 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 200 : ℚ) ^ 2 / 200) <
      148 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 200 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_200 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (192 + k + 1) ^ 2 / ((192 + k + 1 : ℕ) : ℝ)) ≤
      (2646 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_193.le) barrierV2_norm_term_194.le) barrierV2_norm_term_195.le) barrierV2_norm_term_196.le) barrierV2_norm_term_197.le) barrierV2_norm_term_198.le) barrierV2_norm_term_199.le) barrierV2_norm_term_200.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
