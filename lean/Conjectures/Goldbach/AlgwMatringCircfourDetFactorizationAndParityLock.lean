import Mathlib

theorem Conjectures.Goldbach.AlgwMatringCircfourDetFactorizationAndParityLock : (by
  classical
  exact
    let det4 (a b c d : ℤ) : ℤ :=
      (a + b + c + d) * (a - b + c - d) * ((a - c) ^ 2 + (b - d) ^ 2)
    (∀ a b c d : ℤ, Even ((a + b + c + d) - (a - b + c - d))) ∧
    (∀ a b c d : ℤ, (det4 a b c d).natAbs.Prime →
      ((a + b + c + d).natAbs = 1 ∧ (a - b + c - d).natAbs = 1 ∧ ((a - c) ^ 2 + (b - d) ^ 2).natAbs.Prime) ∨
      ((a - c) ^ 2 + (b - d) ^ 2 = 1 ∧
        (((a + b + c + d).natAbs = 1 ∧ (a - b + c - d).natAbs.Prime) ∨
         ((a - b + c - d).natAbs = 1 ∧ (a + b + c + d).natAbs.Prime))))) := by
  classical
  dsimp only
  constructor
  · intro a b c d
    exact ⟨b + d, by ring⟩
  · intro a b c d hp
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.prime_mul_iff] at hp
    rcases hp with ⟨hp, he⟩ | ⟨hp, he⟩
    · right
      have hn : 0 ≤ (a - c) ^ 2 + (b - d) ^ 2 := by positivity
      refine ⟨by omega, ?_⟩
      rcases Nat.prime_mul_iff.mp hp with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inr ⟨hb, ha⟩
      · exact Or.inl ⟨ha, hb⟩
    · exact Or.inl ⟨Nat.eq_one_of_mul_eq_one_right he, Nat.eq_one_of_mul_eq_one_left he, hp⟩
