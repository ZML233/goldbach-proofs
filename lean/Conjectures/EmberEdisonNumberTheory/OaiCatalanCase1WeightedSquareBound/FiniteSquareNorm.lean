import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanGeometricSquareTail.OAI_NumberTheory_Catalan_Energy_BarrierFinitePotentialRat

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierFinitePotentialRat.lean
-/

namespace OAI.InternalCatalan
noncomputable section
open scoped BigOperators

theorem barrierTrialNormSq_nil_eq_sum (cs : List ℤ) :
    barrierTrialNormSq (barrierTrial cs []) =
      ∑ k ∈ Finset.range cs.length,
        ((cs.getD k 0 : ℝ) / 100000000) ^ 2 / ((k + 1 : ℕ) : ℝ) := by
  unfold barrierTrialNormSq
  have heq (k : ℕ) : barrierTrial cs [] (k + 1) =
      (cs.getD k 0 : ℝ) / 100000000 := by
    simp [barrierTrial, barrierFiniteCoeff]
  simp_rw [heq]
  apply tsum_eq_sum
  intro k hk
  have hlen : cs.length ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
  rw [List.getD_eq_default cs 0 hlen]
  norm_num

theorem barrier_case1_norm_sharp_upper :
    barrierTrialNormSq barrierP1 + (1 / 2 : ℝ) * barrierTrialNormSq barrierV1 <
      (931985203901 / 1000000000000 : ℝ) := by
  change barrierTrialNormSq (barrierTrial barrierP1Finite []) +
      (1 / 2 : ℝ) * barrierTrialNormSq (barrierTrial barrierV1Finite []) < _
  rw [barrierTrialNormSq_nil_eq_sum, barrierTrialNormSq_nil_eq_sum]
  norm_num [barrierP1Finite, barrierV1Finite, Finset.sum_range_succ]

theorem barrier_case1_norm_coarse_upper :
    barrierTrialNormSq barrierP1 + (1 / 2 : ℝ) * barrierTrialNormSq barrierV1 <
      (9321 / 10000 : ℝ) := by
  exact barrier_case1_norm_sharp_upper.trans (by norm_num)


end
end OAI.InternalCatalan
