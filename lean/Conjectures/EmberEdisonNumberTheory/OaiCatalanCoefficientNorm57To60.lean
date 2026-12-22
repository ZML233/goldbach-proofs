import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPFormula
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm57To60.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPBlock060

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormPBlock060.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanCoefficientNorm57To60 : ((Finset.range 4).sum (fun k =>
      OAI.InternalCatalan.barrierP2 (56 + k + 1) ^ 2 /
        ((56 + k + 1 : ℕ) : ℝ)) ≤ (37 / 1000000000 : ℝ)) := by
  exact OAI.InternalCatalan.barrierP2_norm_block_60
