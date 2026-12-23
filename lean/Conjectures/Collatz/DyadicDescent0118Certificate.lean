import Mathlib

private def T' (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
private def F' (k x : Nat) : Nat := Nat.rec x (fun _ y => T' y) k

private theorem aux_0118 : ∀ q : Nat, let n := 6047+8192*q; F' 13 n = 4844+6561*q ∧ F' 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F' i n) := by
  intro q
  have h0 : F' 0 (6047+8192*q) = 6047+8192*q := rfl
  have h1 : F' 1 (6047+8192*q) = 12288*q + 9071 := by
    show T' (F' 0 (6047+8192*q)) = 12288*q + 9071
    rw [h0]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h2 : F' 2 (6047+8192*q) = 18432*q + 13607 := by
    show T' (F' 1 (6047+8192*q)) = 18432*q + 13607
    rw [h1]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h3 : F' 3 (6047+8192*q) = 27648*q + 20411 := by
    show T' (F' 2 (6047+8192*q)) = 27648*q + 20411
    rw [h2]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h4 : F' 4 (6047+8192*q) = 41472*q + 30617 := by
    show T' (F' 3 (6047+8192*q)) = 41472*q + 30617
    rw [h3]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h5 : F' 5 (6047+8192*q) = 62208*q + 45926 := by
    show T' (F' 4 (6047+8192*q)) = 62208*q + 45926
    rw [h4]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h6 : F' 6 (6047+8192*q) = 31104*q + 22963 := by
    show T' (F' 5 (6047+8192*q)) = 31104*q + 22963
    rw [h5]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h7 : F' 7 (6047+8192*q) = 46656*q + 34445 := by
    show T' (F' 6 (6047+8192*q)) = 46656*q + 34445
    rw [h6]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h8 : F' 8 (6047+8192*q) = 69984*q + 51668 := by
    show T' (F' 7 (6047+8192*q)) = 69984*q + 51668
    rw [h7]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h9 : F' 9 (6047+8192*q) = 34992*q + 25834 := by
    show T' (F' 8 (6047+8192*q)) = 34992*q + 25834
    rw [h8]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h10 : F' 10 (6047+8192*q) = 17496*q + 12917 := by
    show T' (F' 9 (6047+8192*q)) = 17496*q + 12917
    rw [h9]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h11 : F' 11 (6047+8192*q) = 26244*q + 19376 := by
    show T' (F' 10 (6047+8192*q)) = 26244*q + 19376
    rw [h10]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h12 : F' 12 (6047+8192*q) = 13122*q + 9688 := by
    show T' (F' 11 (6047+8192*q)) = 13122*q + 9688
    rw [h11]
    dsimp only [T']
    split_ifs with hh <;> omega
  have h13 : F' 13 (6047+8192*q) = 6561*q + 4844 := by
    show T' (F' 12 (6047+8192*q)) = 6561*q + 4844
    rw [h12]
    dsimp only [T']
    split_ifs with hh <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h13]; omega
  · rw [h13]; omega
  · intro i hi
    interval_cases i <;> (first | rfl | omega | (rw [h1]; omega) | (rw [h2]; omega) | (rw [h3]; omega) | (rw [h4]; omega) | (rw [h5]; omega) | (rw [h6]; omega) | (rw [h7]; omega) | (rw [h8]; omega) | (rw [h9]; omega) | (rw [h10]; omega) | (rw [h11]; omega) | (rw [h12]; omega))

theorem Conjectures.Collatz.DyadicDescent0118Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 6047+8192*q; F 13 n = 4844+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  dsimp only
  intro q
  exact aux_0118 q
