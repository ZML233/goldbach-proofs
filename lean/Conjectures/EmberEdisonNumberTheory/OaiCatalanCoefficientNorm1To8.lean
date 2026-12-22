import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPFormula
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm1To8.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPBlock008

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormPBlock008.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm1To8 : ((Finset.range 8).sum (fun k =>
      OAI.InternalCatalan.barrierP2 (0 + k + 1) ^ 2 /
        ((0 + k + 1 : ℕ) : ℝ)) ≤ (63955376 / 1000000000 : ℝ)) := by
  exact OAI.InternalCatalan.barrierP2_norm_block_8
