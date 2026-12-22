import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanGeometricSquareTail.OAI_NumberTheory_Catalan_Energy_BarrierFinitePotentialRat

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierFinitePotentialRat.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanGeometricSquareTail : (∀ (u : ℕ → ℝ) (K : ℕ) (r B : ℝ),
      Summable (fun k : ℕ => u (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) →
      0 ≤ r → r < 1 → 0 ≤ B →
      (∀ j : ℕ, |u (j + K + 1)| ≤ B * r ^ j) →
      (∑' k : ℕ, u (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
        (Finset.range K).sum (fun k => u (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) +
          B ^ 2 / (((K + 1 : ℕ) : ℝ) * (1 - r ^ 2))) := by
  intro u K r B hs hr0 hr1 hB htail
  exact OAI.InternalCatalan.barrierTrialNormSq_le_prefix_add_geometric_tail u K r B hs hr0 hr1 hB htail
