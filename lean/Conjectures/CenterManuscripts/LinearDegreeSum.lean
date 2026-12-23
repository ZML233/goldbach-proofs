import Mathlib

theorem Conjectures.CenterManuscripts.LinearDegreeSum : (by
  classical
  exact ∀ (I : Finset ℕ) (d n : ℕ → ℕ) (D : ℕ), (∑ i ∈ I, d i) ≤ D → (∀ i ∈ I, 3 * n i ≤ 16 * d i) → 3 * (∑ i ∈ I, n i) ≤ 16 * D) := by
  classical
  intro I d n D hD h
  calc 3 * (∑ i ∈ I, n i) = ∑ i ∈ I, 3 * n i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ I, 16 * d i := Finset.sum_le_sum h
    _ = 16 * (∑ i ∈ I, d i) := by rw [Finset.mul_sum]
    _ ≤ 16 * D := Nat.mul_le_mul_left 16 hD
