import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCase2WeightedSquareBound.OAI_NumberTheory_Catalan_SecondBarrier_BarrierCaseTwoNorm

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/SecondBarrier/BarrierCaseTwoNorm.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanCase2WeightedSquareBound : (2 * (∑' k : ℕ, OAI.InternalCatalan.barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) +
      (1 / 2 : ℝ) * (∑' k : ℕ, OAI.InternalCatalan.barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ≤
      (48651467 / 62500000 : ℝ)) := by
  exact OAI.InternalCatalan.barrier_case2_norm_rational_upper
