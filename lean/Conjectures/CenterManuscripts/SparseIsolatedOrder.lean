import Mathlib

theorem Conjectures.CenterManuscripts.SparseIsolatedOrder :
    (by
  classical
  exact ∀ (I : Type) (s : Finset I) (i : I) (e v : I → ℤ), i ∈ s → v i = 1 →
    (∀ j ∈ s, j ≠ i → v j = 0) → (∑ j ∈ s, e j * v j) = e i) := by
  classical
  intro I s i e v hi hvi hzero
  rw [Finset.sum_eq_single i]
  · simp [hvi]
  · intro j hj hji
    simp [hzero j hj hji]
  · intro hi'
    exact (hi' hi).elim
