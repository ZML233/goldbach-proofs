import Mathlib

theorem Conjectures.Goldbach.SelectedCoeffMassBudget :
    (by
      classical
      exact ∀ (K E : Finset ℕ) (c : ℕ → ℝ) (C : ℝ), 0 ≤ C → (∀ d, |c d| ≤ C) →
        (∑ d ∈ K, |(if d.minFac ∈ E then c d else 0)|) ≤ (K.card : ℝ) * C) := by
  intro K E c C hC hc
  calc
    (∑ d ∈ K, |(if d.minFac ∈ E then c d else 0)|) ≤ ∑ _d ∈ K, C := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs with hs
      · exact hc d
      · simpa using hC
    _ = (K.card : ℝ) * C := by
      simp [nsmul_eq_mul]
