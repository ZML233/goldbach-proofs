import Mathlib

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem Conjectures.Collatz.ResidueBlock0165Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 678016 = (1, 72, 33) ∧ (run 675969).2.1 = 243 ∧
        (∀ n : Nat, 675841 ≤ n → n ≤ 679936 → (run n).1 = 1 ∧ (run n).2.1 ≤ 243 ∧ 2 ^ (run n).2.1 * (3 ^ 33 * 678016) ≤ 2 ^ 72 * (3 ^ (run n).2.2 * n))) := by
  decide
