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
theorem barrierV2_norm_term_17 :
    barrierV2 17 ^ 2 / 17 < (870796 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 17 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 17 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 17 +
      (4451662 / 100000000) * (-96 / 100) ^ 17 +
      (2545398 / 100000000) * (88 / 100) ^ 17 +
      (-4932634 / 100000000) * (95 / 100) ^ 17 +
      (11618157 / 100000000) * (984 / 1000) ^ 17 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 17 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 17 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 17 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 17 : ℚ) ^ 2 / 17) <
      870796 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 17 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_18 :
    barrierV2 18 ^ 2 / 18 < (1279000 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 18 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 18 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 18 +
      (4451662 / 100000000) * (-96 / 100) ^ 18 +
      (2545398 / 100000000) * (88 / 100) ^ 18 +
      (-4932634 / 100000000) * (95 / 100) ^ 18 +
      (11618157 / 100000000) * (984 / 1000) ^ 18 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 18 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 18 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 18 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 18 : ℚ) ^ 2 / 18) <
      1279000 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 18 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero,
    zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_19 :
    barrierV2 19 ^ 2 / 19 < (2122938 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 19 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 19 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 19 +
      (4451662 / 100000000) * (-96 / 100) ^ 19 +
      (2545398 / 100000000) * (88 / 100) ^ 19 +
      (-4932634 / 100000000) * (95 / 100) ^ 19 +
      (11618157 / 100000000) * (984 / 1000) ^ 19 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 19 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 19 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 19 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 19 : ℚ) ^ 2 / 19) <
      2122938 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 19 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_20 :
    barrierV2 20 ^ 2 / 20 < (87741 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 20 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 20 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 20 +
      (4451662 / 100000000) * (-96 / 100) ^ 20 +
      (2545398 / 100000000) * (88 / 100) ^ 20 +
      (-4932634 / 100000000) * (95 / 100) ^ 20 +
      (11618157 / 100000000) * (984 / 1000) ^ 20 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 20 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 20 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 20 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 20 : ℚ) ^ 2 / 20) <
      87741 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 20 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_21 :
    barrierV2 21 ^ 2 / 21 < (449313 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 21 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 21 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 21 +
      (4451662 / 100000000) * (-96 / 100) ^ 21 +
      (2545398 / 100000000) * (88 / 100) ^ 21 +
      (-4932634 / 100000000) * (95 / 100) ^ 21 +
      (11618157 / 100000000) * (984 / 1000) ^ 21 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 21 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 21 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 21 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 21 : ℚ) ^ 2 / 21) <
      449313 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 21 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_22 :
    barrierV2 22 ^ 2 / 22 < (720581 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 22 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 22 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 22 +
      (4451662 / 100000000) * (-96 / 100) ^ 22 +
      (2545398 / 100000000) * (88 / 100) ^ 22 +
      (-4932634 / 100000000) * (95 / 100) ^ 22 +
      (11618157 / 100000000) * (984 / 1000) ^ 22 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 22 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 22 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 22 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 22 : ℚ) ^ 2 / 22) <
      720581 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 22 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero,
    zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_23 :
    barrierV2 23 ^ 2 / 23 < (1481876 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 23 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 23 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 23 +
      (4451662 / 100000000) * (-96 / 100) ^ 23 +
      (2545398 / 100000000) * (88 / 100) ^ 23 +
      (-4932634 / 100000000) * (95 / 100) ^ 23 +
      (11618157 / 100000000) * (984 / 1000) ^ 23 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 23 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 23 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 23 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 23 : ℚ) ^ 2 / 23) <
      1481876 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 23 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_24 :
    barrierV2 24 ^ 2 / 24 < (106633 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 24 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 24 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 24 +
      (4451662 / 100000000) * (-96 / 100) ^ 24 +
      (2545398 / 100000000) * (88 / 100) ^ 24 +
      (-4932634 / 100000000) * (95 / 100) ^ 24 +
      (11618157 / 100000000) * (984 / 1000) ^ 24 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 24 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 24 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 24 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 24 : ℚ) ^ 2 / 24) <
      106633 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 24 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_24 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (16 + k + 1) ^ 2 / ((16 + k + 1 : ℕ) : ℝ)) ≤
      (7118878 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_17.le) barrierV2_norm_term_18.le) barrierV2_norm_term_19.le) barrierV2_norm_term_20.le) barrierV2_norm_term_21.le) barrierV2_norm_term_22.le) barrierV2_norm_term_23.le) barrierV2_norm_term_24.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end
end OAI.InternalCatalan
