import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm41To48.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormVPrefix048

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVPrefix048.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm41To48 : ((Finset.range 8).sum (fun k =>
      OAI.InternalCatalan.barrierV2 (40 + k + 1) ^ 2 /
        ((40 + k + 1 : ℕ) : ℝ)) ≤ (1271125 / 1000000000 : ℝ)) := by
  exact OAI.InternalCatalan.barrierV2_norm_block_48
