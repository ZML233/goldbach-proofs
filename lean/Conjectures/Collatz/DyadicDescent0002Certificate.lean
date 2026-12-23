import Mathlib

-- Affine orbit method of Polson and Sokolov, CollatzProved.lean.
-- Independent symbolic calculation for arbitrary q.
theorem Conjectures.Collatz.DyadicDescent0002Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 23+32*q; F 5 n = 20+27*q ∧ F 5 n < n ∧ (∀ i : Nat, i < 5 → n ≤ F i n)) := by
  intro T F q n
  have h0 : F 0 n = 23 + 32*q := rfl
  have h1 : F 1 n = 35 + 48*q := by
    rw [show F 1 n = T (F 0 n) from rfl,h0]
    unfold T
    split <;> omega
  have h2 : F 2 n = 53 + 72*q := by
    rw [show F 2 n = T (F 1 n) from rfl,h1]
    unfold T
    split <;> omega
  have h3 : F 3 n = 80 + 108*q := by
    rw [show F 3 n = T (F 2 n) from rfl,h2]
    unfold T
    split <;> omega
  have h4 : F 4 n = 40 + 54*q := by
    rw [show F 4 n = T (F 3 n) from rfl,h3]
    unfold T
    split <;> omega
  have h5 : F 5 n = 20 + 27*q := by
    rw [show F 5 n = T (F 4 n) from rfl,h4]
    unfold T
    split <;> omega
  have hn : n = 23 + 32*q := rfl
  refine ⟨h5, by omega, ?_⟩
  intro i hi
  interval_cases i <;> omega
