import Mathlib

private def T' (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
private def F' (k x : Nat) : Nat := Nat.rec x (fun _ y => T' y) k

private theorem aux0091 : ∀ q : Nat, let n := 3835+8192*q; F' 13 n = 3073+6561*q ∧ F' 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F' i n) := by
  intro q
  have h0 : F' 0 (3835+8192*q) = 3835+8192*q := rfl
  have h1 : F' 1 (3835+8192*q) = 12288*q + 5753 := by
    show T' (F' 0 (3835+8192*q)) = 12288*q + 5753
    rw [h0]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h2 : F' 2 (3835+8192*q) = 18432*q + 8630 := by
    show T' (F' 1 (3835+8192*q)) = 18432*q + 8630
    rw [h1]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h3 : F' 3 (3835+8192*q) = 9216*q + 4315 := by
    show T' (F' 2 (3835+8192*q)) = 9216*q + 4315
    rw [h2]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h4 : F' 4 (3835+8192*q) = 13824*q + 6473 := by
    show T' (F' 3 (3835+8192*q)) = 13824*q + 6473
    rw [h3]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h5 : F' 5 (3835+8192*q) = 20736*q + 9710 := by
    show T' (F' 4 (3835+8192*q)) = 20736*q + 9710
    rw [h4]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h6 : F' 6 (3835+8192*q) = 10368*q + 4855 := by
    show T' (F' 5 (3835+8192*q)) = 10368*q + 4855
    rw [h5]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h7 : F' 7 (3835+8192*q) = 15552*q + 7283 := by
    show T' (F' 6 (3835+8192*q)) = 15552*q + 7283
    rw [h6]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h8 : F' 8 (3835+8192*q) = 23328*q + 10925 := by
    show T' (F' 7 (3835+8192*q)) = 23328*q + 10925
    rw [h7]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h9 : F' 9 (3835+8192*q) = 34992*q + 16388 := by
    show T' (F' 8 (3835+8192*q)) = 34992*q + 16388
    rw [h8]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h10 : F' 10 (3835+8192*q) = 17496*q + 8194 := by
    show T' (F' 9 (3835+8192*q)) = 17496*q + 8194
    rw [h9]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h11 : F' 11 (3835+8192*q) = 8748*q + 4097 := by
    show T' (F' 10 (3835+8192*q)) = 8748*q + 4097
    rw [h10]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h12 : F' 12 (3835+8192*q) = 13122*q + 6146 := by
    show T' (F' 11 (3835+8192*q)) = 13122*q + 6146
    rw [h11]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h13 : F' 13 (3835+8192*q) = 6561*q + 3073 := by
    show T' (F' 12 (3835+8192*q)) = 6561*q + 3073
    rw [h12]
    dsimp only [T']
    split_ifs with hh <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h13]; omega
  · rw [h13]; omega
  · intro i hi
    interval_cases i <;> (first | rfl | omega | (rw [h1]; omega) | (rw [h2]; omega) | (rw [h3]; omega) | (rw [h4]; omega) | (rw [h5]; omega) | (rw [h6]; omega) | (rw [h7]; omega) | (rw [h8]; omega) | (rw [h9]; omega) | (rw [h10]; omega) | (rw [h11]; omega) | (rw [h12]; omega))

theorem Conjectures.Collatz.DyadicDescent0091Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 3835+8192*q; F 13 n = 3073+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  dsimp only
  intro q
  exact aux0091 q
