import Mathlib

theorem Conjectures.Goldbach.Hpw23mOrbitWeight : (by
  classical
  exact
    ∀ (n m : ℕ) (A : Fin n → Fin m → Fin n → ℚ),
      0 < m → (∀ i a j, 0 ≤ A i a j) →
      ∀ z : ℕ → Fin n → ℚ, (∀ i, z 0 i = 1) →
      (∀ t i, (∀ a, (∑ j, A i a j * z t j) ≤ z (t+1) i) ∧
        ∃ a, (∑ j, A i a j * z t j) = z (t+1) i) →
      ∀ N : ℕ, 0 < N → (∀ i, z N i < 1) →
      let w := fun i => ∑ t ∈ Finset.range N, z t i
      ∀ i, 0 < w i ∧ ∀ a, (∑ j, A i a j * w j) ≤ w i - 1 + z N i) := by
  classical
  intro n m A _ hA z hz0 hzstep N hN _ w i
  have hz_nonneg : ∀ t i, 0 ≤ z t i := by
    intro t
    induction t with
    | zero =>
      intro j
      rw [hz0 j]
      exact zero_le_one
    | succ t ih =>
      intro j
      obtain ⟨a, ha⟩ := (hzstep t j).2
      rw [← ha]
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (hA j a k) (ih k)
  constructor
  · have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    have hsplit : w i = z 0 i + ∑ t ∈ (Finset.range N).erase 0, z t i := by
      dsimp only [w]
      exact (Finset.add_sum_erase (Finset.range N) (fun t => z t i) h0).symm
    have hrest : 0 ≤ ∑ t ∈ (Finset.range N).erase 0, z t i := by
      apply Finset.sum_nonneg
      intro t _
      exact hz_nonneg t i
    linarith [hz0 i]
  · intro a
    have hcomm : ∑ j, A i a j * w j = ∑ t ∈ Finset.range N, ∑ j, A i a j * z t j := by
      dsimp only [w]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hle : ∑ t ∈ Finset.range N, ∑ j, A i a j * z t j ≤ ∑ t ∈ Finset.range N, z (t + 1) i := by
      apply Finset.sum_le_sum
      intro t _
      exact (hzstep t i).1 a
    have htele : ∑ t ∈ Finset.range N, z (t + 1) i = w i - 1 + z N i := by
      cases N with
      | zero => exact absurd hN (lt_irrefl 0)
      | succ M =>
        have h1 : ∑ t ∈ Finset.range (M + 1), z (t + 1) i =
            (∑ t ∈ Finset.range M, z (t + 1) i) + z (M + 1) i :=
          Finset.sum_range_succ (fun t => z (t + 1) i) M
        have h2 : w i = z 0 i + ∑ t ∈ Finset.range M, z (t + 1) i := by
          dsimp only [w]
          exact (Finset.sum_range_succ' (fun t => z t i) M).trans (add_comm _ _)
        linarith [hz0 i]
    linarith
