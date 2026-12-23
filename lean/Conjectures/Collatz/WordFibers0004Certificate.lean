import Mathlib

theorem Conjectures.Collatz.WordFibers0004Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 3))) k; let xs := ws 2 13; let ys := xs.eraseDups; ys.length = 2 ∧ xs.count 1 = 6 ∧ (∀ a : Nat, xs.count a ≤ 6) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 30) := by
  dsimp only
  have hX : (Nat.rec (motive := fun x => ℕ → List ℕ) (fun s => if s = 0 then [0] else [])
      (fun j prev s =>
        List.flatMap (fun i => List.map (fun a => (2 ^ (i + 1) * a + 3 ^ j) % 3) (prev (s - (i + 1))))
          (List.range s)) 2 13) = [2,1,2,1,2,1,2,1,2,1,2,1] := by decide
  rw [hX]
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro a
  by_cases h : a ∈ [2,1,2,1,2,1,2,1,2,1,2,1]
  · have hd : a = 2 ∨ a = 1 ∨ a = 2 ∨ a = 1 ∨ a = 2 ∨ a = 1 ∨ a = 2 ∨ a = 1 ∨ a = 2 ∨ a = 1 ∨ a = 2 ∨ a = 1 := by simpa using h
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hc : List.count a [2,1,2,1,2,1,2,1,2,1,2,1] = 0 := List.count_eq_zero_of_not_mem h
    rw [hc]
    omega
