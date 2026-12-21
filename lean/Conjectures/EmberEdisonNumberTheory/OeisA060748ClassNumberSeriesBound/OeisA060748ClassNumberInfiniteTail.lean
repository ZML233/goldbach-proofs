import Conjectures.EmberEdisonNumberTheory.OeisA060748ClassNumberSeriesBound.OeisA060748ClassNumberTail
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

open MeasureTheory

namespace Oeis.A060748

noncomputable def classNumberWeight (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(a * n)) / (a * n) + ∫ t : ℝ in Set.Ioi (a * n), Real.exp (-t) / t

theorem class_number_absolute_tail_le {a : ℝ} (ha : 0 < a) (c : ℕ → ℝ)
    (hc : ∀ n, |c n| ≤ n.divisors.card) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun k : ℕ => |c (M + 1 + k)| * classNumberWeight a (M + 1 + k)) ∧
      (∑' k : ℕ, |c (M + 1 + k)| * classNumberWeight a (M + 1 + k)) ≤
        (2 / a) * Real.exp (-(a * M)) * (1 + Real.log M + (2 + Real.log M) / (a * M)) := by
  let f (k : ℕ) := |c (M + 1 + k)| * classNumberWeight a (M + 1 + k)
  let B := (2 / a) * Real.exp (-(a * M)) * (1 + Real.log M + (2 + Real.log M) / (a * M))
  change Summable f ∧ tsum f ≤ B
  have hf (k : ℕ) : 0 ≤ f k := by
    unfold f classNumberWeight
    have hindex : (0 : ℝ) ≤ ↑(M + 1 + k) := Nat.cast_nonneg _
    have hx := mul_nonneg ha.le hindex
    refine mul_nonneg (abs_nonneg _) (add_nonneg (div_nonneg (Real.exp_pos _).le hx) ?_)
    refine setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_)
    exact div_nonneg (Real.exp_pos _).le (hx.trans (Set.mem_Ioi.mp ht).le)
  have hsum (k : ℕ) : ∑ j ∈ Finset.range k, f j ≤ B := by
    have h := class_number_partial_tail_le ha c hc hM (show M ≤ M + k by omega)
    have hrange : Finset.Ioc M (M + k) = Finset.Ico (M + 1) (M + k + 1) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    have hlen : M + k + 1 - (M + 1) = k := by omega
    rw [hrange, Finset.sum_Ico_eq_sum_range, hlen] at h
    simpa only [f, B, classNumberWeight, add_comm] using h
  have hS := summable_of_sum_range_le hf hsum
  exact ⟨hS, hS.tsum_le_of_sum_range_le hsum⟩

end Oeis.A060748
