import Mathlib

/-! Frozen word-fiber data: https://github.com/neljaouh/uniform-syracuse-atoms-lean.
The finite support argument follows Conjectures.Collatz.WordFibers0130Certificate. -/

theorem Conjectures.Collatz.WordFibers0147Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 81))) k; let xs := ws 5 15; let ys := xs.eraseDups; ys.length = 54 ∧ xs.count 16 = 29 ∧ (∀ a : Nat, xs.count a ≤ 29) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 9819) := by
  intro ws xs ys
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [ys, xs, ws]
    decide +kernel
  · dsimp only [xs, ws]
    decide +kernel
  · have hall : ys.all (fun a => decide (xs.count a ≤ 29)) = true := by
      dsimp only [ys, xs, ws]
      decide +kernel
    intro a
    by_cases ha : a ∈ xs
    · exact of_decide_eq_true (List.all_eq_true.mp hall a (List.mem_eraseDups.mpr ha))
    · rw [List.count_eq_zero_of_not_mem ha]
      decide
  · dsimp only [ys, xs, ws]
    decide +kernel
