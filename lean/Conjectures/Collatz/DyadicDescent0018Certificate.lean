import Mathlib

-- Affine orbit method of Polson and Sokolov, CollatzProved.lean.
-- Independent symbolic calculation for arbitrary q.
theorem Conjectures.Collatz.DyadicDescent0018Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 575+1024*q; F 10 n = 410+729*q ∧ F 10 n < n ∧ (∀ i : Nat, i < 10 → n ≤ F i n)) := by
  intro T F q n
  have h0 : F 0 n = 575 + 1024*q := rfl
  have h1 : F 1 n = 863 + 1536*q := by
    rw [show F 1 n = T (F 0 n) from rfl,h0]
    unfold T
    split <;> omega
  have h2 : F 2 n = 1295 + 2304*q := by
    rw [show F 2 n = T (F 1 n) from rfl,h1]
    unfold T
    split <;> omega
  have h3 : F 3 n = 1943 + 3456*q := by
    rw [show F 3 n = T (F 2 n) from rfl,h2]
    unfold T
    split <;> omega
  have h4 : F 4 n = 2915 + 5184*q := by
    rw [show F 4 n = T (F 3 n) from rfl,h3]
    unfold T
    split <;> omega
  have h5 : F 5 n = 4373 + 7776*q := by
    rw [show F 5 n = T (F 4 n) from rfl,h4]
    unfold T
    split <;> omega
  have h6 : F 6 n = 6560 + 11664*q := by
    rw [show F 6 n = T (F 5 n) from rfl,h5]
    unfold T
    split <;> omega
  have h7 : F 7 n = 3280 + 5832*q := by
    rw [show F 7 n = T (F 6 n) from rfl,h6]
    unfold T
    split <;> omega
  have h8 : F 8 n = 1640 + 2916*q := by
    rw [show F 8 n = T (F 7 n) from rfl,h7]
    unfold T
    split <;> omega
  have h9 : F 9 n = 820 + 1458*q := by
    rw [show F 9 n = T (F 8 n) from rfl,h8]
    unfold T
    split <;> omega
  have h10 : F 10 n = 410 + 729*q := by
    rw [show F 10 n = T (F 9 n) from rfl,h9]
    unfold T
    split <;> omega
  have hn : n = 575 + 1024*q := rfl
  refine ⟨h10, by omega, ?_⟩
  intro i hi
  interval_cases i <;> omega
