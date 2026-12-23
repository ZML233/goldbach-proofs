import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0052Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 217065 = (1, 129, 70) ∧ (run 216367).2.1 = 243 ∧
        (∀ n : Nat, 212993 ≤ n → n ≤ 217088 → (run n).1 = 1 ∧ (run n).2.1 ≤ 243 ∧ 2 ^ (run n).2.1 * (3 ^ 70 * 217065) ≤ 2 ^ 129 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 217065 129 70 216367 243 212993 217088 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 217065 129 70 243 12 212993 (by decide +kernel))
