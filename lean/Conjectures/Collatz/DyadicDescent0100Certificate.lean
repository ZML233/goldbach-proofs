import Mathlib

private def T' (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
private def F' (k x : Nat) : Nat := Nat.rec x (fun _ y => T' y) k

private theorem aux_0100 : ∀ q : Nat, let n := 4455+8192*q; F' 13 n = 3569+6561*q ∧ F' 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F' i n) := by
  intro q
  have h0 : F' 0 (4455+8192*q) = 4455+8192*q := rfl
  have h1 : F' 1 (4455+8192*q) = 12288*q + 6683 := by
    show T' (F' 0 (4455+8192*q)) = 12288*q + 6683
    rw [h0]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h2 : F' 2 (4455+8192*q) = 18432*q + 10025 := by
    show T' (F' 1 (4455+8192*q)) = 18432*q + 10025
    rw [h1]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h3 : F' 3 (4455+8192*q) = 27648*q + 15038 := by
    show T' (F' 2 (4455+8192*q)) = 27648*q + 15038
    rw [h2]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h4 : F' 4 (4455+8192*q) = 13824*q + 7519 := by
    show T' (F' 3 (4455+8192*q)) = 13824*q + 7519
    rw [h3]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h5 : F' 5 (4455+8192*q) = 20736*q + 11279 := by
    show T' (F' 4 (4455+8192*q)) = 20736*q + 11279
    rw [h4]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h6 : F' 6 (4455+8192*q) = 31104*q + 16919 := by
    show T' (F' 5 (4455+8192*q)) = 31104*q + 16919
    rw [h5]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h7 : F' 7 (4455+8192*q) = 46656*q + 25379 := by
    show T' (F' 6 (4455+8192*q)) = 46656*q + 25379
    rw [h6]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h8 : F' 8 (4455+8192*q) = 69984*q + 38069 := by
    show T' (F' 7 (4455+8192*q)) = 69984*q + 38069
    rw [h7]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h9 : F' 9 (4455+8192*q) = 104976*q + 57104 := by
    show T' (F' 8 (4455+8192*q)) = 104976*q + 57104
    rw [h8]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h10 : F' 10 (4455+8192*q) = 52488*q + 28552 := by
    show T' (F' 9 (4455+8192*q)) = 52488*q + 28552
    rw [h9]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h11 : F' 11 (4455+8192*q) = 26244*q + 14276 := by
    show T' (F' 10 (4455+8192*q)) = 26244*q + 14276
    rw [h10]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h12 : F' 12 (4455+8192*q) = 13122*q + 7138 := by
    show T' (F' 11 (4455+8192*q)) = 13122*q + 7138
    rw [h11]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h13 : F' 13 (4455+8192*q) = 6561*q + 3569 := by
    show T' (F' 12 (4455+8192*q)) = 6561*q + 3569
    rw [h12]
    dsimp only [T']
    split_ifs with hh <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h13]; omega
  · rw [h13]; omega
  · intro i hi
    interval_cases i <;> (first | rfl | omega | (rw [h1]; omega) | (rw [h2]; omega) | (rw [h3]; omega) | (rw [h4]; omega) | (rw [h5]; omega) | (rw [h6]; omega) | (rw [h7]; omega) | (rw [h8]; omega) | (rw [h9]; omega) | (rw [h10]; omega) | (rw [h11]; omega) | (rw [h12]; omega))

theorem Conjectures.Collatz.DyadicDescent0100Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 4455+8192*q; F 13 n = 3569+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  dsimp only
  intro q
  exact aux_0100 q
