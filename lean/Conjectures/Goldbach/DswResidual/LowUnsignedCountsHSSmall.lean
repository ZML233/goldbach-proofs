import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Copy of OddtwinLowUnsignedCounts.HSSmall by zcxiaobao; module and space names changed only (HalfSelected to HalfSelectedLow).
/- SPDX-License-Identifier: Apache-2.0
Source: CGandGameEngineLearner/goldbach-proofs, OddtwinHalfSelectedSwitch (PR #13068,
a399d7a2791003b33ef914a740fd632ef1fedd6a), contributor kanfanle233.
Adapted for this proof with local module references and names. -/

namespace HalfSelectedLow
open Filter Topology

lemma small : ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ N : ℕ, (8:ℝ)^N ≤ (((κ^512)⁻¹ ^ 516)^8) → κ*(N:ℝ) ≤ 1/100 := by
  have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun κ : ℝ => Real.log κ * κ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have he : ∀ᶠ κ : ℝ in 𝓝[>] 0, -(Real.log 8 / (100*8*516*512)) < Real.log κ * κ :=
    ht.eventually (lt_mem_nhds (neg_neg_of_pos (by positivity)))
  obtain ⟨k, hk, hk'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨k, hk, fun κ hκ hκk N hN => ?_⟩
  have hlog : -(Real.log 8 / (100*8*516*512)) < Real.log κ * κ := hk' ⟨hκ, hκk⟩
  have h := Real.log_le_log (by positivity) hN
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_pow] at h
  push_cast at h
  apply le_of_mul_le_mul_right _ h8
  linarith only [hlog, mul_le_mul_of_nonneg_right h hκ.le]

end HalfSelectedLow
