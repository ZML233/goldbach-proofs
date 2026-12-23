import Mathlib

theorem Conjectures.Collatz.SyracuseIterateSucc : (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec x (fun _ y => T y) k; ∀ k x : ℕ, Tn (k + 1) x = T (Tn k x)) := by
  intro T Tn k x
  rfl
