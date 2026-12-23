import Mathlib

theorem Conjectures.Collatz.FastMapBaseCases : (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; T 1 = 2 ∧ T (T 1) = 1) := by
  decide
