import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock184.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_177 :
    barrierV2 177 ^ 2 / 177 < (192 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 177 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 177 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 177 +
      (4451662 / 100000000) * (-96 / 100) ^ 177 +
      (2545398 / 100000000) * (88 / 100) ^ 177 +
      (-4932634 / 100000000) * (95 / 100) ^ 177 +
      (11618157 / 100000000) * (984 / 1000) ^ 177 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 177 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 177 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 177 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 177 : ℚ) ^ 2 / 177) <
      192 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 177 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_178 :
    barrierV2 178 ^ 2 / 178 < (168 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 178 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 178 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 178 +
      (4451662 / 100000000) * (-96 / 100) ^ 178 +
      (2545398 / 100000000) * (88 / 100) ^ 178 +
      (-4932634 / 100000000) * (95 / 100) ^ 178 +
      (11618157 / 100000000) * (984 / 1000) ^ 178 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 178 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 178 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 178 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 178 : ℚ) ^ 2 / 178) <
      168 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 178 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_179 :
    barrierV2 179 ^ 2 / 179 < (1915 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 179 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 179 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 179 +
      (4451662 / 100000000) * (-96 / 100) ^ 179 +
      (2545398 / 100000000) * (88 / 100) ^ 179 +
      (-4932634 / 100000000) * (95 / 100) ^ 179 +
      (11618157 / 100000000) * (984 / 1000) ^ 179 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 179 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 179 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 179 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 179 : ℚ) ^ 2 / 179) <
      1915 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 179 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_180 :
    barrierV2 180 ^ 2 / 180 < (313 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 180 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 180 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 180 +
      (4451662 / 100000000) * (-96 / 100) ^ 180 +
      (2545398 / 100000000) * (88 / 100) ^ 180 +
      (-4932634 / 100000000) * (95 / 100) ^ 180 +
      (11618157 / 100000000) * (984 / 1000) ^ 180 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 180 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 180 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 180 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 180 : ℚ) ^ 2 / 180) <
      313 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 180 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_181 :
    barrierV2 181 ^ 2 / 181 < (165 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 181 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 181 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 181 +
      (4451662 / 100000000) * (-96 / 100) ^ 181 +
      (2545398 / 100000000) * (88 / 100) ^ 181 +
      (-4932634 / 100000000) * (95 / 100) ^ 181 +
      (11618157 / 100000000) * (984 / 1000) ^ 181 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 181 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 181 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 181 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 181 : ℚ) ^ 2 / 181) <
      165 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 181 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_182 :
    barrierV2 182 ^ 2 / 182 < (144 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 182 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 182 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 182 +
      (4451662 / 100000000) * (-96 / 100) ^ 182 +
      (2545398 / 100000000) * (88 / 100) ^ 182 +
      (-4932634 / 100000000) * (95 / 100) ^ 182 +
      (11618157 / 100000000) * (984 / 1000) ^ 182 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 182 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 182 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 182 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 182 : ℚ) ^ 2 / 182) <
      144 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 182 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_183 :
    barrierV2 183 ^ 2 / 183 < (1648 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 183 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 183 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 183 +
      (4451662 / 100000000) * (-96 / 100) ^ 183 +
      (2545398 / 100000000) * (88 / 100) ^ 183 +
      (-4932634 / 100000000) * (95 / 100) ^ 183 +
      (11618157 / 100000000) * (984 / 1000) ^ 183 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 183 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 183 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 183 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 183 : ℚ) ^ 2 / 183) <
      1648 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 183 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_184 :
    barrierV2 184 ^ 2 / 184 < (270 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 184 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 184 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 184 +
      (4451662 / 100000000) * (-96 / 100) ^ 184 +
      (2545398 / 100000000) * (88 / 100) ^ 184 +
      (-4932634 / 100000000) * (95 / 100) ^ 184 +
      (11618157 / 100000000) * (984 / 1000) ^ 184 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 184 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 184 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 184 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 184 : ℚ) ^ 2 / 184) <
      270 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 184 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re, Complex.one_im,
    mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_184 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (176 + k + 1) ^ 2 / ((176 + k + 1 : ℕ) : ℝ)) ≤
      (4815 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_177.le) barrierV2_norm_term_178.le) barrierV2_norm_term_179.le) barrierV2_norm_term_180.le) barrierV2_norm_term_181.le) barrierV2_norm_term_182.le) barrierV2_norm_term_183.le) barrierV2_norm_term_184.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
