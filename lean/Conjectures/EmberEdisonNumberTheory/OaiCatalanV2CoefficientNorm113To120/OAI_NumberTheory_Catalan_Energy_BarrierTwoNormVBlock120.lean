import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock120.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_113 :
    barrierV2 113 ^ 2 / 113 < (2339 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 113 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 113 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 113 +
      (4451662 / 100000000) * (-96 / 100) ^ 113 +
      (2545398 / 100000000) * (88 / 100) ^ 113 +
      (-4932634 / 100000000) * (95 / 100) ^ 113 +
      (11618157 / 100000000) * (984 / 1000) ^ 113 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 113 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 113 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 113 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 113 : ℚ) ^ 2 / 113) <
      2339 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 113 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_114 :
    barrierV2 114 ^ 2 / 114 < (2202 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 114 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 114 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 114 +
      (4451662 / 100000000) * (-96 / 100) ^ 114 +
      (2545398 / 100000000) * (88 / 100) ^ 114 +
      (-4932634 / 100000000) * (95 / 100) ^ 114 +
      (11618157 / 100000000) * (984 / 1000) ^ 114 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 114 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 114 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 114 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 114 : ℚ) ^ 2 / 114) <
      2202 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 114 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_115 :
    barrierV2 115 ^ 2 / 115 < (22636 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 115 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 115 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 115 +
      (4451662 / 100000000) * (-96 / 100) ^ 115 +
      (2545398 / 100000000) * (88 / 100) ^ 115 +
      (-4932634 / 100000000) * (95 / 100) ^ 115 +
      (11618157 / 100000000) * (984 / 1000) ^ 115 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 115 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 115 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 115 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 115 : ℚ) ^ 2 / 115) <
      22636 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 115 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_116 :
    barrierV2 116 ^ 2 / 116 < (3800 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 116 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 116 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 116 +
      (4451662 / 100000000) * (-96 / 100) ^ 116 +
      (2545398 / 100000000) * (88 / 100) ^ 116 +
      (-4932634 / 100000000) * (95 / 100) ^ 116 +
      (11618157 / 100000000) * (984 / 1000) ^ 116 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 116 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 116 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 116 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 116 : ℚ) ^ 2 / 116) <
      3800 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 116 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_117 :
    barrierV2 117 ^ 2 / 117 < (1989 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 117 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 117 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 117 +
      (4451662 / 100000000) * (-96 / 100) ^ 117 +
      (2545398 / 100000000) * (88 / 100) ^ 117 +
      (-4932634 / 100000000) * (95 / 100) ^ 117 +
      (11618157 / 100000000) * (984 / 1000) ^ 117 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 117 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 117 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 117 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 117 : ℚ) ^ 2 / 117) <
      1989 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 117 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_118 :
    barrierV2 118 ^ 2 / 118 < (1855 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 118 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 118 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 118 +
      (4451662 / 100000000) * (-96 / 100) ^ 118 +
      (2545398 / 100000000) * (88 / 100) ^ 118 +
      (-4932634 / 100000000) * (95 / 100) ^ 118 +
      (11618157 / 100000000) * (984 / 1000) ^ 118 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 118 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 118 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 118 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 118 : ℚ) ^ 2 / 118) <
      1855 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 118 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_119 :
    barrierV2 119 ^ 2 / 119 < (19320 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 119 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 119 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 119 +
      (4451662 / 100000000) * (-96 / 100) ^ 119 +
      (2545398 / 100000000) * (88 / 100) ^ 119 +
      (-4932634 / 100000000) * (95 / 100) ^ 119 +
      (11618157 / 100000000) * (984 / 1000) ^ 119 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 119 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 119 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 119 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 119 : ℚ) ^ 2 / 119) <
      19320 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 119 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_120 :
    barrierV2 120 ^ 2 / 120 < (3234 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 120 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 120 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 120 +
      (4451662 / 100000000) * (-96 / 100) ^ 120 +
      (2545398 / 100000000) * (88 / 100) ^ 120 +
      (-4932634 / 100000000) * (95 / 100) ^ 120 +
      (11618157 / 100000000) * (984 / 1000) ^ 120 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 120 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 120 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 120 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 120 : ℚ) ^ 2 / 120) <
      3234 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 120 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_120 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (112 + k + 1) ^ 2 / ((112 + k + 1 : ℕ) : ℝ)) ≤
      (57375 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_113.le) barrierV2_norm_term_114.le) barrierV2_norm_term_115.le) barrierV2_norm_term_116.le) barrierV2_norm_term_117.le) barrierV2_norm_term_118.le) barrierV2_norm_term_119.le) barrierV2_norm_term_120.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
