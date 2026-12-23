import Mathlib

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem Conjectures.Collatz.TwoClocks0046Certificate : (
by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (4125+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 84); let u := fun i : Nat => decide ((w i).2.2 ≤ 24); let xs := List.range 128; (∀ i : Nat, i < 128 → (w i).1 = 1) ∧ (xs.filter h).length = 59 ∧ (xs.filter u).length = 56 ∧ (xs.filter (fun i => h i && u i)).length = 56) := by
  dsimp only
  decide
