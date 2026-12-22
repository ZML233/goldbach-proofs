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
theorem barrierV2_norm_term_41 :
    barrierV2 41 ^ 2 / 41 < (66892 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 41 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 41 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 41 +
      (4451662 / 100000000) * (-96 / 100) ^ 41 +
      (2545398 / 100000000) * (88 / 100) ^ 41 +
      (-4932634 / 100000000) * (95 / 100) ^ 41 +
      (11618157 / 100000000) * (984 / 1000) ^ 41 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 41 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 41 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 41 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 41 : ℚ) ^ 2 / 41) <
      66892 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 41 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_42 :
    barrierV2 42 ^ 2 / 42 < (98809 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 42 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 42 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 42 +
      (4451662 / 100000000) * (-96 / 100) ^ 42 +
      (2545398 / 100000000) * (88 / 100) ^ 42 +
      (-4932634 / 100000000) * (95 / 100) ^ 42 +
      (11618157 / 100000000) * (984 / 1000) ^ 42 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 42 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 42 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 42 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 42 : ℚ) ^ 2 / 42) <
      98809 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 42 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero,
    zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_43 :
    barrierV2 43 ^ 2 / 43 < (458279 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 43 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 43 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 43 +
      (4451662 / 100000000) * (-96 / 100) ^ 43 +
      (2545398 / 100000000) * (88 / 100) ^ 43 +
      (-4932634 / 100000000) * (95 / 100) ^ 43 +
      (11618157 / 100000000) * (984 / 1000) ^ 43 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 43 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 43 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 43 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 43 : ℚ) ^ 2 / 43) <
      458279 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 43 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_44 :
    barrierV2 44 ^ 2 / 44 < (75686 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 44 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 44 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 44 +
      (4451662 / 100000000) * (-96 / 100) ^ 44 +
      (2545398 / 100000000) * (88 / 100) ^ 44 +
      (-4932634 / 100000000) * (95 / 100) ^ 44 +
      (11618157 / 100000000) * (984 / 1000) ^ 44 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 44 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 44 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 44 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 44 : ℚ) ^ 2 / 44) <
      75686 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 44 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_45 :
    barrierV2 45 ^ 2 / 45 < (52113 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 45 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 45 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 45 +
      (4451662 / 100000000) * (-96 / 100) ^ 45 +
      (2545398 / 100000000) * (88 / 100) ^ 45 +
      (-4932634 / 100000000) * (95 / 100) ^ 45 +
      (11618157 / 100000000) * (984 / 1000) ^ 45 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 45 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 45 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 45 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 45 : ℚ) ^ 2 / 45) <
      52113 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 45 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_46 :
    barrierV2 46 ^ 2 / 46 < (73815 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 46 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 46 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 46 +
      (4451662 / 100000000) * (-96 / 100) ^ 46 +
      (2545398 / 100000000) * (88 / 100) ^ 46 +
      (-4932634 / 100000000) * (95 / 100) ^ 46 +
      (11618157 / 100000000) * (984 / 1000) ^ 46 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 46 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 46 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 46 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 46 : ℚ) ^ 2 / 46) <
      73815 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 46 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one, sub_zero,
    zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_47 :
    barrierV2 47 ^ 2 / 47 < (380579 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 47 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 47 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 47 +
      (4451662 / 100000000) * (-96 / 100) ^ 47 +
      (2545398 / 100000000) * (88 / 100) ^ 47 +
      (-4932634 / 100000000) * (95 / 100) ^ 47 +
      (11618157 / 100000000) * (984 / 1000) ^ 47 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 47 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 47 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 47 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 47 : ℚ) ^ 2 / 47) <
      380579 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 47 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero, mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_48 :
    barrierV2 48 ^ 2 / 48 < (64952 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 48 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 48 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 48 +
      (4451662 / 100000000) * (-96 / 100) ^ 48 +
      (2545398 / 100000000) * (88 / 100) ^ 48 +
      (-4932634 / 100000000) * (95 / 100) ^ 48 +
      (11618157 / 100000000) * (984 / 1000) ^ 48 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 48 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 48 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 48 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 48 : ℚ) ^ 2 / 48) <
      64952 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 48 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_48 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (40 + k + 1) ^ 2 / ((40 + k + 1 : ℕ) : ℝ)) ≤
      (1271125 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_41.le) barrierV2_norm_term_42.le) barrierV2_norm_term_43.le) barrierV2_norm_term_44.le) barrierV2_norm_term_45.le) barrierV2_norm_term_46.le) barrierV2_norm_term_47.le) barrierV2_norm_term_48.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end
end OAI.InternalCatalan
