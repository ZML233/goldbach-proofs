import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational
import Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm81To88.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormVBlock088

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormVBlock088.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanV2CoefficientNorm81To88 : ((Finset.range 8).sum (fun k =>
      OAI.InternalCatalan.barrierV2 (80 + k + 1) ^ 2 /
        ((80 + k + 1 : ℕ) : ℝ)) ≤ (212236 / 1000000000 : ℝ)) := by
  exact OAI.InternalCatalan.barrierV2_norm_block_88
