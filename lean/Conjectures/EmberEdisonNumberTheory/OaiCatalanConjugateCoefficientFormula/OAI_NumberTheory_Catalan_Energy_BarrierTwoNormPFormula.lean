import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormPFormula.lean
-/

namespace OAI

noncomputable section

namespace InternalCatalan

def barrierP2MainBase : ℂ := barrierComplex (92 / 1000) (92 / 100)

theorem barrierConjugatePair_neg_star_power_re (z r : ℂ) (k : ℕ) :
    ((barrierConjugatePair (-star z) r).map
      (fun zr : ℂ × ℂ => zr.2 * zr.1 ^ k)).sum.re =
      2 * (-1 : ℝ) ^ k * (r.re * (z ^ k).re + r.im * (z ^ k).im) := by
  rw [barrierConjugatePair_power_re]
  have hp : (-star z) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) * star (z ^ k) := by
    rw [Complex.ofReal_pow, neg_pow]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, star_pow]
  rw [hp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

def barrierP2CoefficientFormula (k : ℕ) (x y : ℝ) : ℝ :=
  barrierFiniteCoeff barrierP2Finite k +
  (-9338452 / 100000000) * (85 / 100) ^ k +
  (-2141509 / 100000000) * (94 / 100) ^ k +
  2 * barrierAxisPhase (-66277922 / 200000000) (31907569 / 200000000) k * (7 / 10) ^ k +
  2 * barrierAxisPhase (-1231651 / 200000000) (-6002645 / 200000000) k * (85 / 100) ^ k +
  2 * ((-3225918 / 200000000) * x - (-8928234 / 200000000) * y) +
  2 * (-1) ^ k * ((-2105536 / 200000000) * x + (9091287 / 200000000) * y)

theorem barrierP2_eq_coefficientFormula (k : ℕ) (hk : k ≠ 0) :
    barrierP2 k = barrierP2CoefficientFormula k
      (barrierP2MainBase ^ k).re (barrierP2MainBase ^ k).im := by
  have ho : barrierComplex (-92 / 1000) (92 / 100) = -star barrierP2MainBase := by
    apply Complex.ext <;> norm_num [barrierP2MainBase, barrierComplex, Complex.star_def]
  simp only [barrierP2, barrierTrial, ite_eq_right hk, barrierP2Tail,
    List.map_append, List.sum_append, Complex.add_re]
  rw [ho]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [barrierConjugatePair_neg_star_power_re]
  simp only [barrierConjugatePair_imaginary_power_re]
  simp only [barrierConjugatePair_power_re, barrierComplex_real_pow]
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  change _ = barrierP2CoefficientFormula k
    ((barrierComplex (92 / 1000) (92 / 100)) ^ k).re
    ((barrierComplex (92 / 1000) (92 / 100)) ^ k).im
  norm_num [barrierP2CoefficientFormula, barrierP2MainBase, barrierComplex]
  ring

open scoped BigOperators

theorem barrierP2_power_of_gaussian (n : ℕ) (x y : ℤ)
    (h : (⟨23, 230⟩ : GaussianInt) ^ n = ⟨x, y⟩) :
    barrierP2MainBase ^ n = barrierComplex ((x : ℚ) / 250 ^ n) ((y : ℚ) / 250 ^ n) := by
  have hbase : barrierP2MainBase = (250 : ℝ)⁻¹ • GaussianInt.toComplex ⟨23, 230⟩ := by
    change _ = (250 : ℝ)⁻¹ • ((⟨23, 230⟩ : GaussianInt) : ℂ)
    rw [GaussianInt.toComplex_def₂]
    apply Complex.ext <;> norm_num [barrierP2MainBase, barrierComplex]
  rw [hbase, smul_pow, inv_pow, ← GaussianInt.toComplex.map_pow, h]
  change (250 ^ n : ℝ)⁻¹ • ((⟨x, y⟩ : GaussianInt) : ℂ) = _
  rw [GaussianInt.toComplex_def₂]
  apply Complex.ext <;>
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, barrierComplex,
      Rat.cast_div, Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, Rat.cast_intCast,
      Rat.cast_ofNat, div_eq_mul_inv] <;> ring

end InternalCatalan

end

end OAI
