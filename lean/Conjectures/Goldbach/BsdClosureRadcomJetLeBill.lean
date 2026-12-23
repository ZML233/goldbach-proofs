import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomJetLeBill : (by classical exact ∀ {ι : Type*} [Fintype ι] {b : ι → ℝ}, (∀ i, 0 ≤ b i) → ∀ {y : ι → ℝ}, (∀ i, 0 ≤ y i) → ∀ i : ι, b i * y i ≤ ∑ j, b j * y j) := by
  intro ι _ b hb y hy i
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := {i}) (t := Finset.univ)
    (f := fun j => b j * y j) (Finset.subset_univ _)
    (by intro x hx1 hx2; exact mul_nonneg (hb x) (hy x))
  simpa using hle
