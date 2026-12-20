import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem Conjectures.Goldbach.Hpz39vQuantile : (by
  classical
  exact
    ∀ (S : Finset ℕ) (V U : ℕ → ℕ) (B c : ℕ),
      (∑ s ∈ S.filter (fun s => c < V s), U s) ≤ B →
      B ≤ (∑ s ∈ S.filter (fun s => c ≤ V s), U s) →
      ∀ d : ℕ, c * B + (∑ s ∈ S, U s * (V s - c)) ≤
        d * B + (∑ s ∈ S, U s * (V s - d))) := by
  classical
  intro S V U B c hhi hlo d
  rcases Nat.le_total c d with hcd | hdc
  · have hpt : ∀ s ∈ S,
        U s * (V s - c) ≤ U s * (V s - d) + (if c < V s then U s * (d - c) else 0) := by
      intro s _
      by_cases h : c < V s
      · simp only [h, ↓reduceIte]
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left (U s) (by omega)
      · simp only [h, ↓reduceIte, add_zero]
        have h0 : V s - c = 0 := by omega
        rw [h0, Nat.mul_zero]
        exact Nat.zero_le _
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul] at hsum
    have hB : (∑ s ∈ S.filter (fun s => c < V s), U s) * (d - c) ≤ B * (d - c) :=
      Nat.mul_le_mul_right (d - c) hhi
    have hcdB : c * B + B * (d - c) = d * B := by
      rw [Nat.mul_comm B (d - c), ← Nat.add_mul, Nat.add_sub_of_le hcd]
    omega
  · have hpt : ∀ s ∈ S,
        U s * (V s - c) + (if c ≤ V s then U s * (c - d) else 0) ≤ U s * (V s - d) := by
      intro s _
      by_cases h : c ≤ V s
      · simp only [h, ↓reduceIte]
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left (U s) (by omega)
      · simp only [h, ↓reduceIte, add_zero]
        have h0 : V s - c = 0 := by omega
        rw [h0, Nat.mul_zero]
        exact Nat.zero_le _
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul] at hsum
    have hB : B * (c - d) ≤ (∑ s ∈ S.filter (fun s => c ≤ V s), U s) * (c - d) :=
      Nat.mul_le_mul_right (c - d) hlo
    have hdcB : d * B + B * (c - d) = c * B := by
      rw [Nat.mul_comm B (c - d), ← Nat.add_mul, Nat.add_sub_of_le hdc]
    omega
