import Mathlib

theorem Conjectures.CenterManuscripts.TorsionIndexInduction :
    (by
  classical
  exact let J := fun n : ℕ => n^2 * Nat.factorial (n^2);
    ∀ n : ℕ, 2 ≤ n → n * J (n-1) ≤ J n) := by
  classical
  dsimp only
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  let A := m ^ 2
  change (m + 1) * (A * A.factorial) ≤
    (m + 1) ^ 2 * ((m + 1) ^ 2).factorial
  have hAle : A ≤ (m + 1) ^ 2 := by
    dsimp [A]
    nlinarith [hm]
  have hAn : A + (m + 1) ≤ (m + 1) ^ 2 := by
    dsimp [A]
    nlinarith [hm]
  have hn_le : m + 1 ≤ A + 1 := by
    dsimp [A]
    nlinarith [hm]
  have hfac1 : (m + 1) * A.factorial ≤ (A + 1).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ hn_le
  have hfac2 : (A + 1).factorial ≤ (A + (m + 1)).factorial :=
    Nat.factorial_le (by omega)
  have hfac3 : (A + (m + 1)).factorial ≤ ((m + 1) ^ 2).factorial :=
    Nat.factorial_le hAn
  have hm : (m + 1) * A.factorial ≤ ((m + 1) ^ 2).factorial :=
    le_trans (le_trans hfac1 hfac2) hfac3
  have hEq : (m + 1) * (A * A.factorial) =
      A * ((m + 1) * A.factorial) := by ring
  have h2 : A * ((m + 1) * A.factorial) ≤
      A * ((m + 1) ^ 2).factorial := Nat.mul_le_mul_left A hm
  have h3 : A * ((m + 1) ^ 2).factorial ≤
      (m + 1) ^ 2 * ((m + 1) ^ 2).factorial :=
    Nat.mul_le_mul_right _ hAle
  rw [hEq]
  exact le_trans h2 h3
