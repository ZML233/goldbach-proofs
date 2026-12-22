import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock136.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_129 :
    barrierV2 129 ^ 2 / 129 < (1229 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 129 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 129 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 129 +
      (4451662 / 100000000) * (-96 / 100) ^ 129 +
      (2545398 / 100000000) * (88 / 100) ^ 129 +
      (-4932634 / 100000000) * (95 / 100) ^ 129 +
      (11618157 / 100000000) * (984 / 1000) ^ 129 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 129 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 129 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 129 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 129 : ℚ) ^ 2 / 129) <
      1229 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 129 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_130 :
    barrierV2 130 ^ 2 / 130 < (1122 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 130 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 130 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 130 +
      (4451662 / 100000000) * (-96 / 100) ^ 130 +
      (2545398 / 100000000) * (88 / 100) ^ 130 +
      (-4932634 / 100000000) * (95 / 100) ^ 130 +
      (11618157 / 100000000) * (984 / 1000) ^ 130 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 130 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 130 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 130 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 130 : ℚ) ^ 2 / 130) <
      1122 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 130 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_131 :
    barrierV2 131 ^ 2 / 131 < (12054 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 131 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 131 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 131 +
      (4451662 / 100000000) * (-96 / 100) ^ 131 +
      (2545398 / 100000000) * (88 / 100) ^ 131 +
      (-4932634 / 100000000) * (95 / 100) ^ 131 +
      (11618157 / 100000000) * (984 / 1000) ^ 131 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 131 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 131 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 131 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 131 : ℚ) ^ 2 / 131) <
      12054 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 131 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_132 :
    barrierV2 132 ^ 2 / 132 < (2003 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 132 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 132 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 132 +
      (4451662 / 100000000) * (-96 / 100) ^ 132 +
      (2545398 / 100000000) * (88 / 100) ^ 132 +
      (-4932634 / 100000000) * (95 / 100) ^ 132 +
      (11618157 / 100000000) * (984 / 1000) ^ 132 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 132 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 132 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 132 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 132 : ℚ) ^ 2 / 132) <
      2003 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 132 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_133 :
    barrierV2 133 ^ 2 / 133 < (1049 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 133 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 133 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 133 +
      (4451662 / 100000000) * (-96 / 100) ^ 133 +
      (2545398 / 100000000) * (88 / 100) ^ 133 +
      (-4932634 / 100000000) * (95 / 100) ^ 133 +
      (11618157 / 100000000) * (984 / 1000) ^ 133 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 133 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 133 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 133 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 133 : ℚ) ^ 2 / 133) <
      1049 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 133 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_134 :
    barrierV2 134 ^ 2 / 134 < (952 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 134 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 134 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 134 +
      (4451662 / 100000000) * (-96 / 100) ^ 134 +
      (2545398 / 100000000) * (88 / 100) ^ 134 +
      (-4932634 / 100000000) * (95 / 100) ^ 134 +
      (11618157 / 100000000) * (984 / 1000) ^ 134 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 134 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 134 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 134 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 134 : ℚ) ^ 2 / 134) <
      952 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 134 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_135 :
    barrierV2 135 ^ 2 / 135 < (10312 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 135 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 135 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 135 +
      (4451662 / 100000000) * (-96 / 100) ^ 135 +
      (2545398 / 100000000) * (88 / 100) ^ 135 +
      (-4932634 / 100000000) * (95 / 100) ^ 135 +
      (11618157 / 100000000) * (984 / 1000) ^ 135 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 135 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 135 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 135 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 135 : ℚ) ^ 2 / 135) <
      10312 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 135 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_136 :
    barrierV2 136 ^ 2 / 136 < (1710 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 136 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 136 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 136 +
      (4451662 / 100000000) * (-96 / 100) ^ 136 +
      (2545398 / 100000000) * (88 / 100) ^ 136 +
      (-4932634 / 100000000) * (95 / 100) ^ 136 +
      (11618157 / 100000000) * (984 / 1000) ^ 136 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 136 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 136 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 136 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 136 : ℚ) ^ 2 / 136) <
      1710 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 136 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_136 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (128 + k + 1) ^ 2 / ((128 + k + 1 : ℕ) : ℝ)) ≤
      (30431 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_129.le) barrierV2_norm_term_130.le) barrierV2_norm_term_131.le) barrierV2_norm_term_132.le) barrierV2_norm_term_133.le) barrierV2_norm_term_134.le) barrierV2_norm_term_135.le) barrierV2_norm_term_136.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
