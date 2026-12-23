import Mathlib

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
theorem Conjectures.Collatz.TwoClocks0005Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (1035+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 70); let u := fun i : Nat => decide ((w i).2.2 ≤ 20); let xs := List.range 32; (∀ i : Nat, i < 32 → (w i).1 = 1) ∧ (xs.filter h).length = 14 ∧ (xs.filter u).length = 12 ∧ (xs.filter (fun i => h i && u i)).length = 12) := by
  intro step run w h u xs
  constructor
  · have key : ∀ i ∈ Finset.range 32, (w i).1 = 1 := by decide
    intro i hi
    exact key i (by simp [hi])
  constructor
  · decide
  constructor
  · decide
  · decide
