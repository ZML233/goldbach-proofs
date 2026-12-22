import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock224.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_217 :
    barrierV2 217 ^ 2 / 217 < (43 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 217 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 217 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 217 +
      (4451662 / 100000000) * (-96 / 100) ^ 217 +
      (2545398 / 100000000) * (88 / 100) ^ 217 +
      (-4932634 / 100000000) * (95 / 100) ^ 217 +
      (11618157 / 100000000) * (984 / 1000) ^ 217 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 217 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 217 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 217 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 217 : ℚ) ^ 2 / 217) <
      43 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 217 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_218 :
    barrierV2 218 ^ 2 / 218 < (38 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 218 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 218 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 218 +
      (4451662 / 100000000) * (-96 / 100) ^ 218 +
      (2545398 / 100000000) * (88 / 100) ^ 218 +
      (-4932634 / 100000000) * (95 / 100) ^ 218 +
      (11618157 / 100000000) * (984 / 1000) ^ 218 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 218 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 218 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 218 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 218 : ℚ) ^ 2 / 218) <
      38 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 218 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero,
    mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_219 :
    barrierV2 219 ^ 2 / 219 < (433 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 219 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 219 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 219 +
      (4451662 / 100000000) * (-96 / 100) ^ 219 +
      (2545398 / 100000000) * (88 / 100) ^ 219 +
      (-4932634 / 100000000) * (95 / 100) ^ 219 +
      (11618157 / 100000000) * (984 / 1000) ^ 219 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 219 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 219 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 219 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 219 : ℚ) ^ 2 / 219) <
      433 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 219 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg,
    mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_220 :
    barrierV2 220 ^ 2 / 220 < (71 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 220 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 220 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 220 +
      (4451662 / 100000000) * (-96 / 100) ^ 220 +
      (2545398 / 100000000) * (88 / 100) ^ 220 +
      (-4932634 / 100000000) * (95 / 100) ^ 220 +
      (11618157 / 100000000) * (984 / 1000) ^ 220 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 220 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 220 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 220 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 220 : ℚ) ^ 2 / 220) <
      71 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 220 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_221 :
    barrierV2 221 ^ 2 / 221 < (38 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 221 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 221 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 221 +
      (4451662 / 100000000) * (-96 / 100) ^ 221 +
      (2545398 / 100000000) * (88 / 100) ^ 221 +
      (-4932634 / 100000000) * (95 / 100) ^ 221 +
      (11618157 / 100000000) * (984 / 1000) ^ 221 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 221 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 221 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 221 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 221 : ℚ) ^ 2 / 221) <
      38 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 221 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_222 :
    barrierV2 222 ^ 2 / 222 < (33 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 222 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 222 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 222 +
      (4451662 / 100000000) * (-96 / 100) ^ 222 +
      (2545398 / 100000000) * (88 / 100) ^ 222 +
      (-4932634 / 100000000) * (95 / 100) ^ 222 +
      (11618157 / 100000000) * (984 / 1000) ^ 222 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 222 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 222 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 222 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 222 : ℚ) ^ 2 / 222) <
      33 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 222 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero,
    mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_223 :
    barrierV2 223 ^ 2 / 223 < (374 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 223 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 223 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 223 +
      (4451662 / 100000000) * (-96 / 100) ^ 223 +
      (2545398 / 100000000) * (88 / 100) ^ 223 +
      (-4932634 / 100000000) * (95 / 100) ^ 223 +
      (11618157 / 100000000) * (984 / 1000) ^ 223 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 223 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 223 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 223 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 223 : ℚ) ^ 2 / 223) <
      374 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 223 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg,
    mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_224 :
    barrierV2 224 ^ 2 / 224 < (61 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 224 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 224 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 224 +
      (4451662 / 100000000) * (-96 / 100) ^ 224 +
      (2545398 / 100000000) * (88 / 100) ^ 224 +
      (-4932634 / 100000000) * (95 / 100) ^ 224 +
      (11618157 / 100000000) * (984 / 1000) ^ 224 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 224 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 224 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 224 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 224 : ℚ) ^ 2 / 224) <
      61 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 224 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_224 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (216 + k + 1) ^ 2 / ((216 + k + 1 : ℕ) : ℝ)) ≤
      (1091 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_217.le) barrierV2_norm_term_218.le) barrierV2_norm_term_219.le) barrierV2_norm_term_220.le) barrierV2_norm_term_221.le) barrierV2_norm_term_222.le) barrierV2_norm_term_223.le) barrierV2_norm_term_224.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
