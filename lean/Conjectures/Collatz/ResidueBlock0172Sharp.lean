import Mathlib

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem Conjectures.Collatz.ResidueBlock0172Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 704633 = (1, 99, 50) ∧ (run 704623).2.1 = 316 ∧
        (∀ n : Nat, 704513 ≤ n → n ≤ 708608 → (run n).1 = 1 ∧ (run n).2.1 ≤ 316 ∧ 2 ^ (run n).2.1 * (3 ^ 50 * 704633) ≤ 2 ^ 99 * (3 ^ (run n).2.2 * n))) := by
  decide
