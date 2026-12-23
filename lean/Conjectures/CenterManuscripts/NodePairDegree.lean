import Mathlib

theorem Conjectures.CenterManuscripts.NodePairDegree : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → 2 * ((n - 1).choose 2 - 1) = n * (n - 3) ∧ 2 ≤ (n - 1).choose 2 - 1) := by
  intro n hn
  have H (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
      cases k <;> simp <;> ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := H (4+k-1)
  rw [show 4+k-1 = k+3 by omega, show k+3-1 = k+2 by omega] at h
  rw [show 4+k-1 = k+3 by omega, show 4+k-3 = k+1 by omega]
  have h' : (k+3)*(k+2) = (4+k)*(k+1)+2 := by ring
  have hl : 4 ≤ (4+k)*(k+1) := by nlinarith
  omega
