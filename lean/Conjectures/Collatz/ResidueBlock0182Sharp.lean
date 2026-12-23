import Mathlib

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem Conjectures.Collatz.ResidueBlock0182Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 745473 = (1, 107, 55) ∧ (run 749227).2.1 = 248 ∧
        (∀ n : Nat, 745473 ≤ n → n ≤ 749568 → (run n).1 = 1 ∧ (run n).2.1 ≤ 248 ∧ 2 ^ (run n).2.1 * (3 ^ 55 * 745473) ≤ 2 ^ 107 * (3 ^ (run n).2.2 * n))) := by
  decide
