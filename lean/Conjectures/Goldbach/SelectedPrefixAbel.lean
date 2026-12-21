import Mathlib

/-! Discrete Abel summation and a simultaneous prefixSum-error contraction.
This is a finite theorem, not an assertion of distribution for rough fibers. -/
namespace Round32PrefixAbel
noncomputable section
open Finset

def prefixSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), a i

theorem abel_identity (a w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), w i * a i) =
      w n * prefixSum a n +
        ∑ i ∈ range n, (w i-w (i+1))*prefixSum a i := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have hp : prefixSum a (n+1) = prefixSum a n + a (n+1) := by
      simp only [prefixSum, sum_range_succ]
    rw [hp]
    ring

theorem abel_abs_bound (a w : ℕ → ℝ) (n : ℕ) (B : ℝ) (v : ℕ → ℝ)
    (hB : 0 ≤ B) (hw : |w n| ≤ B)
    (hv : ∀ i ∈ range n, |w i-w (i+1)| ≤ v i) :
    |∑ i ∈ range (n+1), w i*a i| ≤
      B*|prefixSum a n| + ∑ i ∈ range n, v i*|prefixSum a i| := by
  rw [abel_identity]
  calc
    _ ≤ |w n*prefixSum a n| + |∑ i ∈ range n, (w i-w (i+1))*prefixSum a i| := abs_add_le _ _
    _ ≤ B*|prefixSum a n| + ∑ i ∈ range n, v i*|prefixSum a i| := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (by
          intro i hi
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hv i hi) (abs_nonneg _)))

/-- Uniformity in the selector is preserved. The analytic premise is an absolute
sum of prefixSum errors at each index, rather than separate per-modulus bounds. -/
theorem selected_prefixSum_contraction (K E : Finset ℕ) (a w : ℕ → ℕ → ℝ)
    (n : ℕ) (B R : ℝ) (v : ℕ → ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hv0 : ∀ i ∈ range n, 0 ≤ v i)
    (hw : ∀ k ∈ K, |w k n| ≤ B)
    (hv : ∀ k ∈ K, ∀ i ∈ range n, |w k i-w k (i+1)| ≤ v i)
    (herr : ∀ i ≤ n, (∑ k ∈ K, |prefixSum (a k) i|) ≤ R) :
    |∑ k ∈ K, if k.minFac ∈ E then
        (∑ i ∈ range (n+1), w k i*a k i) else 0| ≤
      (B + ∑ i ∈ range n, v i)*R := by
  calc
    _ ≤ ∑ k ∈ K, |if k.minFac ∈ E then
        (∑ i ∈ range (n+1), w k i*a k i) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ K, (B*|prefixSum (a k) n| +
        ∑ i ∈ range n, v i*|prefixSum (a k) i|) := by
      apply Finset.sum_le_sum
      intro k hk
      split_ifs
      · exact abel_abs_bound (a k) (w k) n B v hB (hw k hk) (hv k hk)
      · simp only [abs_zero]
        exact add_nonneg (mul_nonneg hB (abs_nonneg _))
          (Finset.sum_nonneg (by intro i hi; exact mul_nonneg (hv0 i hi) (abs_nonneg _)))
    _ = B*(∑ k ∈ K, |prefixSum (a k) n|) +
        ∑ i ∈ range n, v i*(∑ k ∈ K, |prefixSum (a k) i|) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ B*R + ∑ i ∈ range n, v i*R := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (herr n le_rfl) hB
      · apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (herr i (Nat.le_of_lt (mem_range.mp hi))) (hv0 i hi)
    _ = (B + ∑ i ∈ range n, v i)*R := by
      rw [add_mul, Finset.sum_mul]

end
end Round32PrefixAbel

theorem Conjectures.Goldbach.SelectedPrefixAbel :
    (by
  classical
  exact ∀ (K E : Finset ℕ) (a w : ℕ → ℕ → ℝ) (n : ℕ) (B R : ℝ) (v : ℕ → ℝ),
    0 ≤ B → 0 ≤ R → (∀ i ∈ Finset.range n, 0 ≤ v i) →
    (∀ k ∈ K, |w k n| ≤ B) →
    (∀ k ∈ K, ∀ i ∈ Finset.range n, |w k i - w k (i+1)| ≤ v i) →
    (∀ i ≤ n, (∑ k ∈ K, |∑ j ∈ Finset.range (i+1), a k j|) ≤ R) →
    |∑ k ∈ K, if k.minFac ∈ E then (∑ i ∈ Finset.range (n+1), w k i * a k i) else 0| ≤
      (B + ∑ i ∈ Finset.range n, v i) * R) := by
  intro K E a w n B R v hB hR hv0 hw hv herr
  have herr' : ∀ i ≤ n, (∑ k ∈ K, |Round32PrefixAbel.prefixSum (a k) i|) ≤ R := by
    intro i hi
    simpa only [Round32PrefixAbel.prefixSum] using herr i hi
  exact Round32PrefixAbel.selected_prefixSum_contraction K E a w n B R v hB hR hv0 hw hv herr'
