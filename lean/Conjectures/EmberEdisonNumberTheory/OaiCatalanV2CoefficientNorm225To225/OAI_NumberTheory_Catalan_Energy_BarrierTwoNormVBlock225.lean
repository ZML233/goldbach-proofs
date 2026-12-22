import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock225.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierV2_norm_term_225 :
    barrierV2 225 ^ 2 / 225 < (32 / 1000000000 : ℝ) := by
  have hf : barrierFiniteCoeff barrierV2Finite 225 = 0 := by
    norm_num [barrierFiniteCoeff, barrierV2Finite]
  have hi : Complex.I ^ 225 = Complex.I := by
    rw [Complex.I_pow_eq_pow_mod]
    norm_num
  have hq : (((15199211 / 100000000) * (-8 / 10) ^ 225 +
      (4451662 / 100000000) * (-96 / 100) ^ 225 +
      (2545398 / 100000000) * (88 / 100) ^ 225 +
      (-4932634 / 100000000) * (95 / 100) ^ 225 +
      (11618157 / 100000000) * (984 / 1000) ^ 225 +
      2 * (-(38447936 / 200000000)) * (78 / 100) ^ 225 +
      2 * (-(30188786 / 200000000)) * (9 / 10) ^ 225 +
      2 * (-(-11912254 / 200000000)) * (955 / 1000) ^ 225 +
      2 * (-(21715849 / 200000000)) * (984 / 1000) ^ 225 : ℚ) ^ 2 / 225) <
      32 / 1000000000 := by decide +kernel
  rw [barrierV2_eq_coefficientFormula 225 (by norm_num)]
  simp only [barrierV2CoefficientFormula, hf, barrierAxisPhase, hi,
    Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_ofNat, Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).mpr hq)

set_option maxRecDepth 4096 in
theorem barrierV2_norm_block_225 :
    (∑ k ∈ Finset.range 1,
      barrierV2 (224 + k + 1) ^ 2 / ((224 + k + 1 : ℕ) : ℝ)) ≤
      (32 / 1000000000 : ℝ) := by
  have h := (add_le_add (le_refl (0 : ℝ)) barrierV2_norm_term_225.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
