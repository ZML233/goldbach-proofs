import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational
import Conjectures.EmberEdisonNumberTheory.OaiCatalanCase1WeightedSquareBound.FiniteSquareNorm

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierFinitePotentialRat.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanCase1WeightedSquareBound : ((∑' k : ℕ, OAI.InternalCatalan.barrierP1 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) +
      (1 / 2 : ℝ) * (∑' k : ℕ, OAI.InternalCatalan.barrierV1 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) <
      (931985203901 / 1000000000000 : ℝ)) := by
  exact OAI.InternalCatalan.barrier_case1_norm_sharp_upper
