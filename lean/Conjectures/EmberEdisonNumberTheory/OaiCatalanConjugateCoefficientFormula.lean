import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPFormula

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormPFormula.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula : (∀ (z r : ℂ) (k : ℕ),
      (([r * (-(star z)) ^ k, star r * (star (-(star z))) ^ k] : List ℂ).sum).re =
        2 * (-1 : ℝ) ^ k * (r.re * (z ^ k).re + r.im * (z ^ k).im)) := by
  intro z r k
  exact OAI.InternalCatalan.barrierConjugatePair_neg_star_power_re z r k
