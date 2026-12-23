import Mathlib

theorem Conjectures.Collatz.WordFibers0009Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 9))) k; let xs := ws 2 15; let ys := xs.eraseDups; ys.length = 6 ∧ xs.count 5 = 3 ∧ (∀ a : Nat, xs.count a ≤ 3) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 10) := by
  dsimp only
  have hX : (Nat.rec (motive := fun x => ℕ → List ℕ) (fun s => if s = 0 then [0] else [])
      (fun j prev s =>
        List.flatMap (fun i => List.map (fun a => (2 ^ (i + 1) * a + 3 ^ j) % 9) (prev (s - (i + 1))))
          (List.range s)) 2 15) = [5,7,2,1,8,4,5,7,2,1,8,4,5,7] := by decide
  rw [hX]
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro a
  by_cases h : a ∈ [5,7,2,1,8,4,5,7,2,1,8,4,5,7]
  · have hd : a = 5 ∨ a = 7 ∨ a = 2 ∨ a = 1 ∨ a = 8 ∨ a = 4 ∨ a = 5 ∨ a = 7 ∨ a = 2 ∨ a = 1 ∨ a = 8 ∨ a = 4 ∨ a = 5 ∨ a = 7 := by simpa using h
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hc : List.count a [5,7,2,1,8,4,5,7,2,1,8,4,5,7] = 0 := List.count_eq_zero_of_not_mem h
    rw [hc]
    omega
