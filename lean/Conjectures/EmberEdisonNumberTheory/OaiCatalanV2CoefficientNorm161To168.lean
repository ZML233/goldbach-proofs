import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm161To168.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormVBlock168

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock168.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm161To168 : ((Finset.range 8).sum (fun k =>
      OAI.InternalCatalan.barrierV2 (160 + k + 1) ^ 2 /
        ((160 + k + 1 : ℕ) : ℝ)) ≤ (8825 / 1000000000 : ℝ)) := by
  exact OAI.InternalCatalan.barrierV2_norm_block_168
