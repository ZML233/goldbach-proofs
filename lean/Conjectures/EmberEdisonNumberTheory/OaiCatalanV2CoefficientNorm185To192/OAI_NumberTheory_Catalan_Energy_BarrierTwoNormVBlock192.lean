import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock192.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_185 :
    barrierV2 185 ^ 2 / 185 < (142 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 185 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 185 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 185 +
      (4451662 / 100000000) * (-96 / 100) ^ 185 +
      (2545398 / 100000000) * (88 / 100) ^ 185 +
      (-4932634 / 100000000) * (95 / 100) ^ 185 +
      (11618157 / 100000000) * (984 / 1000) ^ 185 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 185 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 185 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 185 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 185 : ℚ) ^ 2 / 185) <
      142 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 185 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_186 :
    barrierV2 186 ^ 2 / 186 < (124 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 186 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 186 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 186 +
      (4451662 / 100000000) * (-96 / 100) ^ 186 +
      (2545398 / 100000000) * (88 / 100) ^ 186 +
      (-4932634 / 100000000) * (95 / 100) ^ 186 +
      (11618157 / 100000000) * (984 / 1000) ^ 186 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 186 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 186 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 186 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 186 : ℚ) ^ 2 / 186) <
      124 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 186 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_187 :
    barrierV2 187 ^ 2 / 187 < (1418 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 187 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 187 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 187 +
      (4451662 / 100000000) * (-96 / 100) ^ 187 +
      (2545398 / 100000000) * (88 / 100) ^ 187 +
      (-4932634 / 100000000) * (95 / 100) ^ 187 +
      (11618157 / 100000000) * (984 / 1000) ^ 187 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 187 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 187 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 187 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 187 : ℚ) ^ 2 / 187) <
      1418 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 187 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_188 :
    barrierV2 188 ^ 2 / 188 < (232 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 188 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 188 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 188 +
      (4451662 / 100000000) * (-96 / 100) ^ 188 +
      (2545398 / 100000000) * (88 / 100) ^ 188 +
      (-4932634 / 100000000) * (95 / 100) ^ 188 +
      (11618157 / 100000000) * (984 / 1000) ^ 188 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 188 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 188 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 188 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 188 : ℚ) ^ 2 / 188) <
      232 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 188 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_189 :
    barrierV2 189 ^ 2 / 189 < (122 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 189 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 189 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 189 +
      (4451662 / 100000000) * (-96 / 100) ^ 189 +
      (2545398 / 100000000) * (88 / 100) ^ 189 +
      (-4932634 / 100000000) * (95 / 100) ^ 189 +
      (11618157 / 100000000) * (984 / 1000) ^ 189 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 189 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 189 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 189 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 189 : ℚ) ^ 2 / 189) <
      122 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 189 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_190 :
    barrierV2 190 ^ 2 / 190 < (107 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 190 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 190 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 190 +
      (4451662 / 100000000) * (-96 / 100) ^ 190 +
      (2545398 / 100000000) * (88 / 100) ^ 190 +
      (-4932634 / 100000000) * (95 / 100) ^ 190 +
      (11618157 / 100000000) * (984 / 1000) ^ 190 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 190 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 190 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 190 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 190 : ℚ) ^ 2 / 190) <
      107 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 190 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_191 :
    barrierV2 191 ^ 2 / 191 < (1221 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 191 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 191 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 191 +
      (4451662 / 100000000) * (-96 / 100) ^ 191 +
      (2545398 / 100000000) * (88 / 100) ^ 191 +
      (-4932634 / 100000000) * (95 / 100) ^ 191 +
      (11618157 / 100000000) * (984 / 1000) ^ 191 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 191 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 191 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 191 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 191 : ℚ) ^ 2 / 191) <
      1221 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 191 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_192 :
    barrierV2 192 ^ 2 / 192 < (200 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 192 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 192 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 192 +
      (4451662 / 100000000) * (-96 / 100) ^ 192 +
      (2545398 / 100000000) * (88 / 100) ^ 192 +
      (-4932634 / 100000000) * (95 / 100) ^ 192 +
      (11618157 / 100000000) * (984 / 1000) ^ 192 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 192 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 192 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 192 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 192 : ℚ) ^ 2 / 192) <
      200 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 192 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_192 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (184 + k + 1) ^ 2 / ((184 + k + 1 : ℕ) : ℝ)) ≤
      (3566 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_185.le) barrierV2_norm_term_186.le) barrierV2_norm_term_187.le) barrierV2_norm_term_188.le) barrierV2_norm_term_189.le) barrierV2_norm_term_190.le) barrierV2_norm_term_191.le) barrierV2_norm_term_192.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
