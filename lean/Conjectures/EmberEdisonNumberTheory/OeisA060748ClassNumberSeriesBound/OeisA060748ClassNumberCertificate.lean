import Conjectures.EmberEdisonNumberTheory.OeisA060748ClassNumberSeriesBound.OeisA060748ClassGroupCertificate
import Conjectures.EmberEdisonNumberTheory.OeisA060748ClassNumberSeriesBound.OeisA060748ClassNumberInfiniteTail
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace Oeis.A060748

private theorem classNumberWeight_nonneg {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 ≤ classNumberWeight a n := by
  have h : 0 ≤ a * (n : ℝ) := mul_nonneg ha.le (Nat.cast_nonneg _)
  unfold classNumberWeight
  refine add_nonneg (div_nonneg (Real.exp_pos _).le h) ?_
  refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  exact div_nonneg (Real.exp_pos _).le (h.trans (Set.mem_Ioi.mp ht).le)

theorem class_number_series_le {a : ℝ} (ha : 0 < a) (c : ℕ → ℝ)
    (hc : ∀ n, |c n| ≤ n.divisors.card) {M : ℕ} (hM : 1 ≤ M) {prefixUpper : ℝ}
    (hPrefix : (∑ k ∈ Finset.range M, c (k + 1) * classNumberWeight a (k + 1)) ≤ prefixUpper) :
    (∑' k : ℕ, c (k + 1) * classNumberWeight a (k + 1)) ≤ prefixUpper +
      (2 / a) * Real.exp (-(a * M)) * (1 + Real.log M + (2 + Real.log M) / (a * M)) := by
  let term (k : ℕ) := c (k + 1) * classNumberWeight a (k + 1)
  obtain ⟨hSummable, hTail⟩ := class_number_absolute_tail_le ha c hc hM
  have hNorm (k : ℕ) : ‖term (k + M)‖ ≤
      |c (M + 1 + k)| * classNumberWeight a (M + 1 + k) := by
    change ‖c (k + M + 1) * classNumberWeight a (k + M + 1)‖ ≤ _
    rw [show k + M + 1 = M + 1 + k by omega, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (classNumberWeight_nonneg ha (M + 1 + k))]
  have hSigned : Summable (fun k : ℕ => term (k + M)) := hSummable.of_norm_bounded hNorm
  have hSplit : (∑' k : ℕ, term k) = (∑ k ∈ Finset.range M, term k) +
      (∑' k : ℕ, term (k + M)) := (hSigned.hasSum.sum_range_add (f := term) (k := M)).tsum_eq
  have hSignedBound := (le_abs_self _).trans
    ((by simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded hSummable.hasSum hNorm :
      |∑' k : ℕ, term (k + M)| ≤ ∑' k : ℕ, |c (M + 1 + k)| * classNumberWeight a (M + 1 + k)).trans
      hTail)
  change (∑' k : ℕ, term k) ≤ _
  rw [hSplit]
  exact add_le_add hPrefix hSignedBound

theorem class_group_bijective_of_dirichlet_certificate {A G : Type*}
    [Group A] [Finite A] [Group G] [Finite G] (f : A →* G)
    (htest : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → ∀ x : A, orderOf x = p → f x ≠ 1)
    {regulator a : ℝ} (hRegulator : 0 < regulator) (ha : 0 < a) (c : ℕ → ℝ)
    (hc : ∀ n, |c n| ≤ n.divisors.card) {M : ℕ} (hM : 1 ≤ M) {prefixUpper : ℝ}
    (hFormula : (Nat.card G : ℝ) * regulator =
      ∑' k : ℕ, c (k + 1) * classNumberWeight a (k + 1))
    (hPrefix : (∑ k ∈ Finset.range M, c (k + 1) * classNumberWeight a (k + 1)) ≤ prefixUpper)
    (hCert : prefixUpper +
      (2 / a) * Real.exp (-(a * M)) * (1 + Real.log M + (2 + Real.log M) / (a * M)) <
        2 * (Nat.card A : ℝ) * regulator) : Function.Bijective f := by
  have hUpper := class_number_series_le ha c hc hM hPrefix
  rw [← hFormula] at hUpper
  exact class_group_bijective_of_regulator_bound f htest hRegulator hUpper hCert

end Oeis.A060748
