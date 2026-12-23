import Mathlib

theorem Conjectures.Collatz.EvenStepStrictDescent : (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; ∀ x : ℕ, x > 0 → x % 2 = 0 → T x < x) := by
  intro T x hx he
  dsimp only [T]
  rw [ite_eq_left he]
  omega
