import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock152.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_145 :
    barrierV2 145 ^ 2 / 145 < (654 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 145 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 145 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 145 +
      (4451662 / 100000000) * (-96 / 100) ^ 145 +
      (2545398 / 100000000) * (88 / 100) ^ 145 +
      (-4932634 / 100000000) * (95 / 100) ^ 145 +
      (11618157 / 100000000) * (984 / 1000) ^ 145 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 145 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 145 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 145 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 145 : ℚ) ^ 2 / 145) <
      654 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 145 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_146 :
    barrierV2 146 ^ 2 / 146 < (586 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 146 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 146 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 146 +
      (4451662 / 100000000) * (-96 / 100) ^ 146 +
      (2545398 / 100000000) * (88 / 100) ^ 146 +
      (-4932634 / 100000000) * (95 / 100) ^ 146 +
      (11618157 / 100000000) * (984 / 1000) ^ 146 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 146 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 146 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 146 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 146 : ℚ) ^ 2 / 146) <
      586 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 146 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_147 :
    barrierV2 147 ^ 2 / 147 < (6477 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 147 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 147 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 147 +
      (4451662 / 100000000) * (-96 / 100) ^ 147 +
      (2545398 / 100000000) * (88 / 100) ^ 147 +
      (-4932634 / 100000000) * (95 / 100) ^ 147 +
      (11618157 / 100000000) * (984 / 1000) ^ 147 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 147 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 147 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 147 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 147 : ℚ) ^ 2 / 147) <
      6477 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 147 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_148 :
    barrierV2 148 ^ 2 / 148 < (1068 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 148 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 148 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 148 +
      (4451662 / 100000000) * (-96 / 100) ^ 148 +
      (2545398 / 100000000) * (88 / 100) ^ 148 +
      (-4932634 / 100000000) * (95 / 100) ^ 148 +
      (11618157 / 100000000) * (984 / 1000) ^ 148 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 148 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 148 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 148 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 148 : ℚ) ^ 2 / 148) <
      1068 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 148 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_149 :
    barrierV2 149 ^ 2 / 149 < (560 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 149 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 149 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 149 +
      (4451662 / 100000000) * (-96 / 100) ^ 149 +
      (2545398 / 100000000) * (88 / 100) ^ 149 +
      (-4932634 / 100000000) * (95 / 100) ^ 149 +
      (11618157 / 100000000) * (984 / 1000) ^ 149 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 149 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 149 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 149 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 149 : ℚ) ^ 2 / 149) <
      560 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 149 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_150 :
    barrierV2 150 ^ 2 / 150 < (499 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 150 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 150 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 150 +
      (4451662 / 100000000) * (-96 / 100) ^ 150 +
      (2545398 / 100000000) * (88 / 100) ^ 150 +
      (-4932634 / 100000000) * (95 / 100) ^ 150 +
      (11618157 / 100000000) * (984 / 1000) ^ 150 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 150 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 150 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 150 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 150 : ℚ) ^ 2 / 150) <
      499 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 150 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_151 :
    barrierV2 151 ^ 2 / 151 < (5553 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 151 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 151 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 151 +
      (4451662 / 100000000) * (-96 / 100) ^ 151 +
      (2545398 / 100000000) * (88 / 100) ^ 151 +
      (-4932634 / 100000000) * (95 / 100) ^ 151 +
      (11618157 / 100000000) * (984 / 1000) ^ 151 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 151 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 151 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 151 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 151 : ℚ) ^ 2 / 151) <
      5553 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 151 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_152 :
    barrierV2 152 ^ 2 / 152 < (915 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 152 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 152 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 152 +
      (4451662 / 100000000) * (-96 / 100) ^ 152 +
      (2545398 / 100000000) * (88 / 100) ^ 152 +
      (-4932634 / 100000000) * (95 / 100) ^ 152 +
      (11618157 / 100000000) * (984 / 1000) ^ 152 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 152 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 152 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 152 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 152 : ℚ) ^ 2 / 152) <
      915 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 152 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_152 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (144 + k + 1) ^ 2 / ((144 + k + 1 : ℕ) : ℝ)) ≤
      (16312 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_145.le) barrierV2_norm_term_146.le) barrierV2_norm_term_147.le) barrierV2_norm_term_148.le) barrierV2_norm_term_149.le) barrierV2_norm_term_150.le) barrierV2_norm_term_151.le) barrierV2_norm_term_152.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
