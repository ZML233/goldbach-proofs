import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock216.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_209 :
    barrierV2 209 ^ 2 / 209 < (58 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 209 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 209 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 209 +
      (4451662 / 100000000) * (-96 / 100) ^ 209 +
      (2545398 / 100000000) * (88 / 100) ^ 209 +
      (-4932634 / 100000000) * (95 / 100) ^ 209 +
      (11618157 / 100000000) * (984 / 1000) ^ 209 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 209 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 209 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 209 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 209 : ℚ) ^ 2 / 209) <
      58 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 209 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_210 :
    barrierV2 210 ^ 2 / 210 < (51 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 210 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 210 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 210 +
      (4451662 / 100000000) * (-96 / 100) ^ 210 +
      (2545398 / 100000000) * (88 / 100) ^ 210 +
      (-4932634 / 100000000) * (95 / 100) ^ 210 +
      (11618157 / 100000000) * (984 / 1000) ^ 210 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 210 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 210 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 210 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 210 : ℚ) ^ 2 / 210) <
      51 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 210 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero,
    mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_211 :
    barrierV2 211 ^ 2 / 211 < (581 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 211 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 211 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 211 +
      (4451662 / 100000000) * (-96 / 100) ^ 211 +
      (2545398 / 100000000) * (88 / 100) ^ 211 +
      (-4932634 / 100000000) * (95 / 100) ^ 211 +
      (11618157 / 100000000) * (984 / 1000) ^ 211 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 211 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 211 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 211 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 211 : ℚ) ^ 2 / 211) <
      581 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 211 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg,
    mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_212 :
    barrierV2 212 ^ 2 / 212 < (95 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 212 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 212 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 212 +
      (4451662 / 100000000) * (-96 / 100) ^ 212 +
      (2545398 / 100000000) * (88 / 100) ^ 212 +
      (-4932634 / 100000000) * (95 / 100) ^ 212 +
      (11618157 / 100000000) * (984 / 1000) ^ 212 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 212 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 212 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 212 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 212 : ℚ) ^ 2 / 212) <
      95 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 212 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_213 :
    barrierV2 213 ^ 2 / 213 < (50 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 213 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 213 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 213 +
      (4451662 / 100000000) * (-96 / 100) ^ 213 +
      (2545398 / 100000000) * (88 / 100) ^ 213 +
      (-4932634 / 100000000) * (95 / 100) ^ 213 +
      (11618157 / 100000000) * (984 / 1000) ^ 213 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 213 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 213 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 213 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 213 : ℚ) ^ 2 / 213) <
      50 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 213 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_214 :
    barrierV2 214 ^ 2 / 214 < (44 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 214 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 214 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 214 +
      (4451662 / 100000000) * (-96 / 100) ^ 214 +
      (2545398 / 100000000) * (88 / 100) ^ 214 +
      (-4932634 / 100000000) * (95 / 100) ^ 214 +
      (11618157 / 100000000) * (984 / 1000) ^ 214 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 214 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 214 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 214 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 214 : ℚ) ^ 2 / 214) <
      44 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 214 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero,
    mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_215 :
    barrierV2 215 ^ 2 / 215 < (502 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 215 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 215 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 215 +
      (4451662 / 100000000) * (-96 / 100) ^ 215 +
      (2545398 / 100000000) * (88 / 100) ^ 215 +
      (-4932634 / 100000000) * (95 / 100) ^ 215 +
      (11618157 / 100000000) * (984 / 1000) ^ 215 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 215 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 215 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 215 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 215 : ℚ) ^ 2 / 215) <
      502 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 215 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg,
    mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_216 :
    barrierV2 216 ^ 2 / 216 < (82 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 216 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 216 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 216 +
      (4451662 / 100000000) * (-96 / 100) ^ 216 +
      (2545398 / 100000000) * (88 / 100) ^ 216 +
      (-4932634 / 100000000) * (95 / 100) ^ 216 +
      (11618157 / 100000000) * (984 / 1000) ^ 216 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 216 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 216 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 216 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 216 : ℚ) ^ 2 / 216) <
      82 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 216 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_216 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (208 + k + 1) ^ 2 / ((208 + k + 1 : ℕ) : ℝ)) ≤
      (1463 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_209.le) barrierV2_norm_term_210.le) barrierV2_norm_term_211.le) barrierV2_norm_term_212.le) barrierV2_norm_term_213.le) barrierV2_norm_term_214.le) barrierV2_norm_term_215.le) barrierV2_norm_term_216.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
