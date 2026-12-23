import Mathlib

-- Affine orbit method of Polson and Sokolov, CollatzProved.lean.
-- Independent symbolic calculation for arbitrary q.
theorem Conjectures.Collatz.DyadicDescent0000Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 3+16*q; F 4 n = 2+9*q ∧ F 4 n < n ∧ (∀ i : Nat, i < 4 → n ≤ F i n)) := by
  intro T F q n
  have h0 : F 0 n = 3 + 16*q := rfl
  have h1 : F 1 n = 5 + 24*q := by
    rw [show F 1 n = T (F 0 n) from rfl,h0]
    unfold T
    split <;> omega
  have h2 : F 2 n = 8 + 36*q := by
    rw [show F 2 n = T (F 1 n) from rfl,h1]
    unfold T
    split <;> omega
  have h3 : F 3 n = 4 + 18*q := by
    rw [show F 3 n = T (F 2 n) from rfl,h2]
    unfold T
    split <;> omega
  have h4 : F 4 n = 2 + 9*q := by
    rw [show F 4 n = T (F 3 n) from rfl,h3]
    unfold T
    split <;> omega
  have hn : n = 3 + 16*q := rfl
  refine ⟨h4, by omega, ?_⟩
  intro i hi
  interval_cases i <;> omega
