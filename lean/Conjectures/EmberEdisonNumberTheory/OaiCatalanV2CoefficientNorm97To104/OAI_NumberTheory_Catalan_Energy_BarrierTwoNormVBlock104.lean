import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock104.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_97 :
    barrierV2 97 ^ 2 / 97 < (4527 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 97 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 97 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 97 +
      (4451662 / 100000000) * (-96 / 100) ^ 97 +
      (2545398 / 100000000) * (88 / 100) ^ 97 +
      (-4932634 / 100000000) * (95 / 100) ^ 97 +
      (11618157 / 100000000) * (984 / 1000) ^ 97 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 97 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 97 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 97 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 97 : ℚ) ^ 2 / 97) <
      4527 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 97 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_98 :
    barrierV2 98 ^ 2 / 98 < (4466 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 98 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 98 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 98 +
      (4451662 / 100000000) * (-96 / 100) ^ 98 +
      (2545398 / 100000000) * (88 / 100) ^ 98 +
      (-4932634 / 100000000) * (95 / 100) ^ 98 +
      (11618157 / 100000000) * (984 / 1000) ^ 98 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 98 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 98 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 98 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 98 : ℚ) ^ 2 / 98) <
      4466 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 98 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_99 :
    barrierV2 99 ^ 2 / 99 < (42922 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 99 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 99 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 99 +
      (4451662 / 100000000) * (-96 / 100) ^ 99 +
      (2545398 / 100000000) * (88 / 100) ^ 99 +
      (-4932634 / 100000000) * (95 / 100) ^ 99 +
      (11618157 / 100000000) * (984 / 1000) ^ 99 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 99 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 99 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 99 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 99 : ℚ) ^ 2 / 99) <
      42922 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 99 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_100 :
    barrierV2 100 ^ 2 / 100 < (7308 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 100 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 100 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 100 +
      (4451662 / 100000000) * (-96 / 100) ^ 100 +
      (2545398 / 100000000) * (88 / 100) ^ 100 +
      (-4932634 / 100000000) * (95 / 100) ^ 100 +
      (11618157 / 100000000) * (984 / 1000) ^ 100 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 100 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 100 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 100 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 100 : ℚ) ^ 2 / 100) <
      7308 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 100 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_101 :
    barrierV2 101 ^ 2 / 101 < (3831 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 101 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 101 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 101 +
      (4451662 / 100000000) * (-96 / 100) ^ 101 +
      (2545398 / 100000000) * (88 / 100) ^ 101 +
      (-4932634 / 100000000) * (95 / 100) ^ 101 +
      (11618157 / 100000000) * (984 / 1000) ^ 101 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 101 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 101 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 101 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 101 : ℚ) ^ 2 / 101) <
      3831 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 101 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_102 :
    barrierV2 102 ^ 2 / 102 < (3729 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 102 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 102 = (-1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 102 +
      (4451662 / 100000000) * (-96 / 100) ^ 102 +
      (2545398 / 100000000) * (88 / 100) ^ 102 +
      (-4932634 / 100000000) * (95 / 100) ^ 102 +
      (11618157 / 100000000) * (984 / 1000) ^ 102 +
      2 * (-(27238714 / 200000000)) * (78 / 100) ^ 102 +
      2 * (-(-31341084 / 200000000)) * (9 / 10) ^ 102 +
      2 * (-(-6693542 / 200000000)) * (955 / 1000) ^ 102 +
      2 * (-(2055213 / 200000000)) * (984 / 1000) ^ 102 : ℚ) ^ 2 / 102) <
      3729 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 102 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, neg_zero, mul_zero, mul_neg_one,
    sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_103 :
    barrierV2 103 ^ 2 / 103 < (36542 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 103 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 103 = -Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 103 +
      (4451662 / 100000000) * (-96 / 100) ^ 103 +
      (2545398 / 100000000) * (88 / 100) ^ 103 +
      (-4932634 / 100000000) * (95 / 100) ^ 103 +
      (11618157 / 100000000) * (984 / 1000) ^ 103 +
      2 * (38447936 / 200000000) * (78 / 100) ^ 103 +
      2 * (30188786 / 200000000) * (9 / 10) ^ 103 +
      2 * (-11912254 / 200000000) * (955 / 1000) ^ 103 +
      2 * (21715849 / 200000000) * (984 / 1000) ^ 103 : ℚ) ^ 2 / 103) <
      36542 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 103 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, neg_neg, mul_zero,
    mul_neg_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_104 :
    barrierV2 104 ^ 2 / 104 < (6197 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 104 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 104 = (1 : ℂ) := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 104 +
      (4451662 / 100000000) * (-96 / 100) ^ 104 +
      (2545398 / 100000000) * (88 / 100) ^ 104 +
      (-4932634 / 100000000) * (95 / 100) ^ 104 +
      (11618157 / 100000000) * (984 / 1000) ^ 104 +
      2 * (27238714 / 200000000) * (78 / 100) ^ 104 +
      2 * (-31341084 / 200000000) * (9 / 10) ^ 104 +
      2 * (-6693542 / 200000000) * (955 / 1000) ^ 104 +
      2 * (2055213 / 200000000) * (984 / 1000) ^ 104 : ℚ) ^ 2 / 104) <
      6197 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 104 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi, Complex.one_re,
    Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_104 :
    (∑ k ∈ Finset.range 8,
      barrierV2 (96 + k + 1) ^ 2 / ((96 + k + 1 : ℕ) : ℝ)) ≤
      (109522 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_97.le) barrierV2_norm_term_98.le) barrierV2_norm_term_99.le) barrierV2_norm_term_100.le) barrierV2_norm_term_101.le) barrierV2_norm_term_102.le) barrierV2_norm_term_103.le) barrierV2_norm_term_104.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
