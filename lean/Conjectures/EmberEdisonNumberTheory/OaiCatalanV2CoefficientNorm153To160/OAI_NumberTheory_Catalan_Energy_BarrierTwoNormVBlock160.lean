import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock160.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_153 :
    barrierV2 153 ^ 2 / 153 < (480 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 153 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 153 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 153 +
      (4451662 / 100000000) * (-96 / 100) ^ 153 +
      (2545398 / 100000000) * (88 / 100) ^ 153 +
      (-4932634 / 100000000) * (95 / 100) ^ 153 +
      (11618157 / 100000000) * (984 / 1000) ^ 153 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 153 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 153 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 153 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 153 : ℚ) ^ 2 / 153) <
      480 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 153 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_154 :
    barrierV2 154 ^ 2 / 154 < (426 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 154 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 154 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 154 +
      (4451662 / 100000000) * (-96 / 100) ^ 154 +
      (2545398 / 100000000) * (88 / 100) ^ 154 +
      (-4932634 / 100000000) * (95 / 100) ^ 154 +
      (11618157 / 100000000) * (984 / 1000) ^ 154 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 154 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 154 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 154 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 154 : ℚ) ^ 2 / 154) <
      426 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 154 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_155 :
    barrierV2 155 ^ 2 / 155 < (4763 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 155 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 155 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 155 +
      (4451662 / 100000000) * (-96 / 100) ^ 155 +
      (2545398 / 100000000) * (88 / 100) ^ 155 +
      (-4932634 / 100000000) * (95 / 100) ^ 155 +
      (11618157 / 100000000) * (984 / 1000) ^ 155 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 155 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 155 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 155 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 155 : ℚ) ^ 2 / 155) <
      4763 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 155 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_156 :
    barrierV2 156 ^ 2 / 156 < (784 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 156 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 156 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 156 +
      (4451662 / 100000000) * (-96 / 100) ^ 156 +
      (2545398 / 100000000) * (88 / 100) ^ 156 +
      (-4932634 / 100000000) * (95 / 100) ^ 156 +
      (11618157 / 100000000) * (984 / 1000) ^ 156 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 156 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 156 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 156 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 156 : ℚ) ^ 2 / 156) <
      784 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 156 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_157 :
    barrierV2 157 ^ 2 / 157 < (411 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 157 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 157 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 157 +
      (4451662 / 100000000) * (-96 / 100) ^ 157 +
      (2545398 / 100000000) * (88 / 100) ^ 157 +
      (-4932634 / 100000000) * (95 / 100) ^ 157 +
      (11618157 / 100000000) * (984 / 1000) ^ 157 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 157 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 157 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 157 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 157 : ℚ) ^ 2 / 157) <
      411 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 157 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_158 :
    barrierV2 158 ^ 2 / 158 < (364 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 158 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 158 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 158 +
      (4451662 / 100000000) * (-96 / 100) ^ 158 +
      (2545398 / 100000000) * (88 / 100) ^ 158 +
      (-4932634 / 100000000) * (95 / 100) ^ 158 +
      (11618157 / 100000000) * (984 / 1000) ^ 158 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 158 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 158 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 158 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 158 : ℚ) ^ 2 / 158) <
      364 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 158 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_159 :
    barrierV2 159 ^ 2 / 159 < (4087 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 159 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 159 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 159 +
      (4451662 / 100000000) * (-96 / 100) ^ 159 +
      (2545398 / 100000000) * (88 / 100) ^ 159 +
      (-4932634 / 100000000) * (95 / 100) ^ 159 +
      (11618157 / 100000000) * (984 / 1000) ^ 159 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 159 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 159 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 159 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 159 : ℚ) ^ 2 / 159) <
      4087 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 159 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_160 :
    barrierV2 160 ^ 2 / 160 < (672 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 160 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 160 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 160 +
      (4451662 / 100000000) * (-96 / 100) ^ 160 +
      (2545398 / 100000000) * (88 / 100) ^ 160 +
      (-4932634 / 100000000) * (95 / 100) ^ 160 +
      (11618157 / 100000000) * (984 / 1000) ^ 160 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 160 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 160 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 160 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 160 : ℚ) ^ 2 / 160) <
      672 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 160 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_160 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (152 + k + 1) ^ 2 / ((152 + k + 1 : ℕ) : ℝ)) ≤
      (11987 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_153.le) barrierV2_norm_term_154.le) barrierV2_norm_term_155.le) barrierV2_norm_term_156.le) barrierV2_norm_term_157.le) barrierV2_norm_term_158.le) barrierV2_norm_term_159.le) barrierV2_norm_term_160.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
