import Mathlib

theorem Conjectures.Collatz.SyracuseTrivialCycleClosure : (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec x (fun _ y => T y) k; ∀ k : ℕ, Tn k 1 = 1 ∨ Tn k 1 = 2) := by
  intro T Tn k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have hs : Tn (k + 1) 1 = T (Tn k 1) := rfl
    rw [hs]
    rcases ih with h | h <;> rw [h] <;> first | exact Or.inl rfl | exact Or.inr rfl
