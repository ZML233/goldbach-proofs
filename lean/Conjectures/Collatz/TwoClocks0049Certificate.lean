import Mathlib

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem Conjectures.Collatz.TwoClocks0049Certificate : (
by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (8195+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 91); let u := fun i : Nat => decide ((w i).2.2 ≤ 26); let xs := List.range 256; (∀ i : Nat, i < 256 → (w i).1 = 1) ∧ (xs.filter h).length = 138 ∧ (xs.filter u).length = 129 ∧ (xs.filter (fun i => h i && u i)).length = 129) := by
  dsimp only
  decide
