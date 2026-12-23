import Mathlib
import Conjectures.CenterManuscripts.FractionClassification

theorem Conjectures.CenterManuscripts.FractionInfiniteCriterion : (by
  classical
  exact let S := fun n m : ℕ => 0 < m ∧ ¬10 ∣ m ∧ ∃ X k : ℕ, 10^k ≤ X ∧ ¬10 ∣ X ∧ n*X = m*10^k ∧ (Nat.digits 10 X).Perm (Nat.digits 10 m ++ Nat.digits 10 n); ∀ n : ℕ, 0 < n → ¬10 ∣ n → (Set.Infinite {m | S n m} ↔ n % 3 ≠ 1 ∧ ∃ p : ℕ, (p=2 ∨ p=5) ∧ p^(2*(Nat.digits 10 n).length-1) ∣ n)) := by
  exact Conjectures.CenterManuscripts.FractionClassification
