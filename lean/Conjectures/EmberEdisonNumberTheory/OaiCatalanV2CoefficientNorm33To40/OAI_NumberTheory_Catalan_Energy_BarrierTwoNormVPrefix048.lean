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
theorem barrierV2_norm_term_33 :
    barrierV2 33 ^ 2 / 33 < (120428 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 33 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 33 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 33 +
      (4451662 / 100000000) * (-96 / 100) ^ 33 +
      (2545398 / 100000000) * (88 / 100) ^ 33 +
      (-4932634 / 100000000) * (95 / 100) ^ 33 +
      (11618157 / 100000000) * (984 / 1000) ^ 33 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 33 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 33 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 33 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 33 : ℚ) ^ 2 / 33) <
      120428 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 33 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_34 :
    barrierV2 34 ^ 2 / 34 < (192033 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 34 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 34 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 34 +
      (4451662 / 100000000) * (-96 / 100) ^ 34 +
      (2545398 / 100000000) * (88 / 100) ^ 34 +
      (-4932634 / 100000000) * (95 / 100) ^ 34 +
      (11618157 / 100000000) * (984 / 1000) ^ 34 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 34 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 34 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 34 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 34 : ℚ) ^ 2 / 34) <
      192033 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 34 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero,
    zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_35 :
    barrierV2 35 ^ 2 / 35 < (684331 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 35 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 35 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 35 +
      (4451662 / 100000000) * (-96 / 100) ^ 35 +
      (2545398 / 100000000) * (88 / 100) ^ 35 +
      (-4932634 / 100000000) * (95 / 100) ^ 35 +
      (11618157 / 100000000) * (984 / 1000) ^ 35 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 35 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 35 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 35 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 35 : ℚ) ^ 2 / 35) <
      684331 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 35 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_36 :
    barrierV2 36 ^ 2 / 36 < (98292 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 36 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 36 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 36 +
      (4451662 / 100000000) * (-96 / 100) ^ 36 +
      (2545398 / 100000000) * (88 / 100) ^ 36 +
      (-4932634 / 100000000) * (95 / 100) ^ 36 +
      (11618157 / 100000000) * (984 / 1000) ^ 36 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 36 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 36 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 36 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 36 : ℚ) ^ 2 / 36) <
      98292 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 36 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_37 :
    barrierV2 37 ^ 2 / 37 < (88154 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 37 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 37 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 37 +
      (4451662 / 100000000) * (-96 / 100) ^ 37 +
      (2545398 / 100000000) * (88 / 100) ^ 37 +
      (-4932634 / 100000000) * (95 / 100) ^ 37 +
      (11618157 / 100000000) * (984 / 1000) ^ 37 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 37 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 37 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 37 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 37 : ℚ) ^ 2 / 37) <
      88154 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 37 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_38 :
    barrierV2 38 ^ 2 / 38 < (135606 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 38 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 38 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 38 +
      (4451662 / 100000000) * (-96 / 100) ^ 38 +
      (2545398 / 100000000) * (88 / 100) ^ 38 +
      (-4932634 / 100000000) * (95 / 100) ^ 38 +
      (11618157 / 100000000) * (984 / 1000) ^ 38 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 38 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 38 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 38 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 38 : ℚ) ^ 2 / 38) <
      135606 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 38 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero,
    zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_39 :
    barrierV2 39 ^ 2 / 39 < (556543 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 39 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 39 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 39 +
      (4451662 / 100000000) * (-96 / 100) ^ 39 +
      (2545398 / 100000000) * (88 / 100) ^ 39 +
      (-4932634 / 100000000) * (95 / 100) ^ 39 +
      (11618157 / 100000000) * (984 / 1000) ^ 39 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 39 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 39 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 39 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 39 : ℚ) ^ 2 / 39) <
      556543 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 39 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_40 :
    barrierV2 40 ^ 2 / 40 < (87104 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 40 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 40 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 40 +
      (4451662 / 100000000) * (-96 / 100) ^ 40 +
      (2545398 / 100000000) * (88 / 100) ^ 40 +
      (-4932634 / 100000000) * (95 / 100) ^ 40 +
      (11618157 / 100000000) * (984 / 1000) ^ 40 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 40 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 40 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 40 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 40 : ℚ) ^ 2 / 40) <
      87104 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 40 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_40 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (32 + k + 1) ^ 2 / ((32 + k + 1 : ℕ) : ℝ)) ≤
      (1962491 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_33.le) barrierV2_norm_term_34.le) barrierV2_norm_term_35.le) barrierV2_norm_term_36.le) barrierV2_norm_term_37.le) barrierV2_norm_term_38.le) barrierV2_norm_term_39.le) barrierV2_norm_term_40.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end
end OAI.InternalCatalan
