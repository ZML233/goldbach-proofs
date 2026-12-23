import Mathlib

theorem Conjectures.Collatz.BurstMod4Parity : (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; ∀ x : ℕ, x % 4 = 1 → T x % 2 = 0) := by
  dsimp only
  intro x h
  have hnot : ¬ x % 2 = 0 := by omega
  simp only [hnot, ite_false]
  omega
