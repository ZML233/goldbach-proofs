import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTailPairRational

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierFinitePotentialRat.lean
-/

namespace OAI.InternalCatalan
noncomputable section
open scoped BigOperators

private theorem barrierTail_norm_le (tail : List (ℂ × ℂ)) (k : ℕ) :
    (∀ zr ∈ tail, ‖zr.1‖ ≤ (99 / 100 : ℝ) ∧ ‖zr.2‖ ≤ 1) →
      ‖(tail.map (fun zr : ℂ × ℂ => zr.2 * zr.1 ^ k)).sum‖ ≤
        (tail.length : ℝ) * (99 / 100 : ℝ) ^ k := by
  induction tail with
  | nil => simp
  | cons zr tail ih =>
    intro hb
    have hz := hb zr (List.mem_cons_self)
    have ht := ih (fun w hw => hb w (List.mem_cons_of_mem _ hw))
    have hone : ‖zr.2 * zr.1 ^ k‖ ≤ (99 / 100 : ℝ) ^ k := by
      rw [norm_mul, norm_pow]
      calc
        _ ≤ 1 * (99 / 100 : ℝ) ^ k := by
          gcongr
          · exact hz.2
          · exact hz.1
        _ = _ := one_mul _
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ‖zr.2 * zr.1 ^ k‖ + ‖(tail.map (fun w : ℂ × ℂ => w.2 * w.1 ^ k)).sum‖ :=
        norm_add_le _ _
      _ ≤ (99 / 100 : ℝ) ^ k + (tail.length : ℝ) * (99 / 100 : ℝ) ^ k :=
        (add_le_add hone ht)
      _ = _ := by ring

private theorem barrierTrial_abs_le (cs : List ℤ) (tail : List (ℂ × ℂ))
    (hc : cs.length ≤ 10)
    (ha : ∀ a ∈ cs, |(a : ℝ) / 100000000| < 1)
    (ht : tail.length ≤ 13)
    (hb : ∀ zr ∈ tail, ‖zr.1‖ ≤ (99 / 100 : ℝ) ∧ ‖zr.2‖ ≤ 1) (k : ℕ) :
    |barrierTrial cs tail k| ≤ 15 * (99 / 100 : ℝ) ^ k := by
  by_cases hk : k = 0
  · simp [barrierTrial, hk]
  have htail : |(tail.map (fun zr : ℂ × ℂ => zr.2 * zr.1 ^ k)).sum.re| ≤
      13 * (99 / 100 : ℝ) ^ k := by
    exact (Complex.abs_re_le_norm _).trans ((barrierTail_norm_le tail k hb).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)))
  simp only [barrierTrial, ite_eq_right hk]
  calc
    _ ≤ |barrierFiniteCoeff cs k| +
        |(tail.map (fun zr : ℂ × ℂ => zr.2 * zr.1 ^ k)).sum.re| := by
      simpa only [Real.norm_eq_abs] using norm_add_le (barrierFiniteCoeff cs k)
        ((tail.map (fun zr : ℂ × ℂ => zr.2 * zr.1 ^ k)).sum.re)
    _ ≤ 2 * (99 / 100 : ℝ) ^ k + 13 * (99 / 100 : ℝ) ^ k :=
      (add_le_add (barrierFiniteCoeff_abs_le cs hc ha k) htail)
    _ = _ := by ring

theorem barrier_trials_abs_le (k : ℕ) :
    |barrierP2 k| ≤ 15 * (99 / 100 : ℝ) ^ k ∧
    |barrierV2 k| ≤ 15 * (99 / 100 : ℝ) ^ k ∧
    |barrierP1 k| ≤ 15 * (99 / 100 : ℝ) ^ k ∧
    |barrierV1 k| ≤ 15 * (99 / 100 : ℝ) ^ k := by
  have hp : ∀ zr ∈ barrierP2Tail, ‖zr.1‖ ≤ (99 / 100 : ℝ) ∧ ‖zr.2‖ ≤ 1 := by
    intro zr hz
    have h := barrierP2_tail_norm_bounds zr hz
    exact ⟨h.1.trans (by norm_num), h.2.le⟩
  have hv : ∀ zr ∈ barrierV2Tail, ‖zr.1‖ ≤ (99 / 100 : ℝ) ∧ ‖zr.2‖ ≤ 1 := by
    intro zr hz
    have h := barrierV2_tail_norm_bounds zr hz
    exact ⟨h.1.trans (by norm_num), h.2.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact barrierTrial_abs_le barrierP2Finite barrierP2Tail
      barrier_finite_lengths.1.le barrierP2_finite_abs_lt_one
      (barrier_tail_lengths.1.le.trans (by norm_num)) hp k
  · exact barrierTrial_abs_le barrierV2Finite barrierV2Tail
      barrier_finite_lengths.2.1.le barrierV2_finite_abs_lt_one
      barrier_tail_lengths.2.le hv k
  · exact barrierTrial_abs_le barrierP1Finite []
      (barrier_finite_lengths.2.2.1.le.trans (by norm_num)) barrierP1_finite_abs_lt_one
      (by simp) (by simp) k
  · exact barrierTrial_abs_le barrierV1Finite []
      (barrier_finite_lengths.2.2.2.le.trans (by norm_num)) barrierV1_finite_abs_lt_one
      (by simp) (by simp) k

theorem barrier_trials_abs_summable :
    Summable (fun k => |barrierP2 k|) ∧ Summable (fun k => |barrierV2 k|) ∧
    Summable (fun k => |barrierP1 k|) ∧ Summable (fun k => |barrierV1 k|) := by
  have hg : Summable (fun k : ℕ => (15 : ℝ) * (99 / 100 : ℝ) ^ k) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(99 / 100 : ℝ)‖ < 1)).mul_left 15
  refine ⟨hg.of_norm_bounded (by intro k; simpa using (barrier_trials_abs_le k).1),
    hg.of_norm_bounded (by intro k; simpa using (barrier_trials_abs_le k).2.1),
    hg.of_norm_bounded (by intro k; simpa using (barrier_trials_abs_le k).2.2.1),
    hg.of_norm_bounded (by intro k; simpa using (barrier_trials_abs_le k).2.2.2)⟩

def barrierTrialNormSq (u : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, u (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)

private theorem summable_barrier_weighted_square (u : ℕ → ℝ)
    (hu : ∀ k, |u k| ≤ 15 * (99 / 100 : ℝ) ^ k)
    (hs : Summable (fun k => |u k|)) :
    Summable (fun k : ℕ => u (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) := by
  have ht : Summable (fun k : ℕ => |u (k + 1)|) :=
    (summable_nat_add_iff 1).mpr hs
  apply (ht.mul_left 15).of_norm_bounded
  intro k
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
  have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hk
  have h15 : |u (k + 1)| ≤ 15 := by
    have hp : (99 / 100 : ℝ) ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hh := (hu (k + 1)).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    simpa only [mul_one] using hh
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hkp]
  calc
    _ ≤ |u (k + 1)| ^ 2 := div_le_self (sq_nonneg _) hk
    _ ≤ 15 * |u (k + 1)| := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right h15 (abs_nonneg (u (k + 1)))

theorem barrier_trials_norm_summable :
    Summable (fun k : ℕ => barrierP2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ∧
    Summable (fun k : ℕ => barrierV2 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ∧
    Summable (fun k : ℕ => barrierP1 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ∧
    Summable (fun k : ℕ => barrierV1 (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) := by
  exact ⟨summable_barrier_weighted_square barrierP2
      (fun k => (barrier_trials_abs_le k).1) barrier_trials_abs_summable.1,
    summable_barrier_weighted_square barrierV2
      (fun k => (barrier_trials_abs_le k).2.1) barrier_trials_abs_summable.2.1,
    summable_barrier_weighted_square barrierP1
      (fun k => (barrier_trials_abs_le k).2.2.1) barrier_trials_abs_summable.2.2.1,
    summable_barrier_weighted_square barrierV1
      (fun k => (barrier_trials_abs_le k).2.2.2) barrier_trials_abs_summable.2.2.2⟩

theorem barrierTrialNormSq_nonneg (u : ℕ → ℝ) : 0 ≤ barrierTrialNormSq u := by
  exact tsum_nonneg (fun k => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem barrierTrialNormSq_le_prefix_add_geometric_tail
    (u : ℕ → ℝ) (K : ℕ) (r B : ℝ)
    (hs : Summable (fun k : ℕ => u (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)))
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : 0 ≤ B)
    (htail : ∀ j : ℕ, |u (j + K + 1)| ≤ B * r ^ j) :
    barrierTrialNormSq u ≤
      (∑ k ∈ Finset.range K, u (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) +
        B ^ 2 / (((K + 1 : ℕ) : ℝ) * (1 - r ^ 2)) := by
  have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hr2 : r ^ 2 < 1 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1.le)]
  have hshift : Summable (fun j : ℕ =>
      u (j + K + 1) ^ 2 / ((j + K + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff K).mpr hs
  have hpoint (j : ℕ) :
      u (j + K + 1) ^ 2 / ((j + K + 1 : ℕ) : ℝ) ≤
        (B ^ 2 / ((K + 1 : ℕ) : ℝ)) * (r ^ 2) ^ j := by
    have hb : 0 ≤ B * r ^ j := mul_nonneg hB (pow_nonneg hr0 j)
    have hu : u (j + K + 1) ^ 2 ≤ (B * r ^ j) ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg (u (j + K + 1))) hb).mpr (htail j)
    have hd : ((K + 1 : ℕ) : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
    have hpow : (r ^ j) ^ 2 = (r ^ 2) ^ j := by
      simp only [← pow_mul, Nat.mul_comm]
    calc
      _ ≤ (B * r ^ j) ^ 2 / ((j + K + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)
      _ ≤ (B * r ^ j) ^ 2 / ((K + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hK hd
      _ = _ := by rw [mul_pow, hpow]; ring
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg r) hr2).mul_left
    (B ^ 2 / ((K + 1 : ℕ) : ℝ))
  have hbound := hasSum_le hpoint hshift.hasSum hgeom
  have hsplit := Summable.sum_add_tsum_nat_add K hs
  unfold barrierTrialNormSq
  calc
    _ = (∑ k ∈ Finset.range K, u (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) +
        ∑' j : ℕ, u (j + K + 1) ^ 2 / ((j + K + 1 : ℕ) : ℝ) := hsplit.symm
    _ ≤ (∑ k ∈ Finset.range K, u (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) +
        (B ^ 2 / ((K + 1 : ℕ) : ℝ)) * (1 - r ^ 2)⁻¹ :=
      (add_le_add le_rfl hbound)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

end
end OAI.InternalCatalan
