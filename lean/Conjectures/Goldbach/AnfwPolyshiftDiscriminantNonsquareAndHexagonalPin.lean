import Mathlib

theorem Conjectures.Goldbach.AnfwPolyshiftDiscriminantNonsquareAndHexagonalPin : (by
  classical
  exact
    (∀ n s : ℕ, 1 ≤ n → s ^ 2 ≠ 4 * n - 1) ∧
    (∀ n k s : ℕ, k ≤ n → s ^ 2 ≠ 8 * (n - k) + 5) ∧
    (∀ p m n : ℕ, p.Prime → (2 * n) % 3 = 1 →
      p + (3 * m ^ 2 + 3 * m + 1) = 2 * n → p = 3 ∧ 2 * n = 3 * m ^ 2 + 3 * m + 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n s hn h
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h' : s ^ 2 = 4 * k + 3 := by
      generalize s ^ 2 = X at h ⊢
      omega
    have key : ∀ x y : ZMod 4, x ^ 2 ≠ 4 * y + 3 := by decide
    have hc := congrArg (Nat.cast : ℕ → ZMod 4) h'
    push_cast at hc
    exact key _ _ hc
  · intro n k s hk h
    generalize n - k = j at h
    have key : ∀ x y : ZMod 8, x ^ 2 ≠ 8 * y + 5 := by decide
    have hc := congrArg (Nat.cast : ℕ → ZMod 8) h
    push_cast at hc
    exact key _ _ hc
  · intro p m n hp hmod h
    generalize m ^ 2 = M at h ⊢
    have h3 : 3 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 3 h3 with h' | h'
    · omega
    · subst h'
      omega
