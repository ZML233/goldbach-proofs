import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0055Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 225984 = (1, 72, 34) ∧ (run 226587).2.1 = 232 ∧
        (∀ n : Nat, 225281 ≤ n → n ≤ 229376 → (run n).1 = 1 ∧ (run n).2.1 ≤ 232 ∧ 2 ^ (run n).2.1 * (3 ^ 34 * 225984) ≤ 2 ^ 72 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 225984 72 34 226587 232 225281 229376 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 225984 72 34 232 12 225281 (by decide +kernel))
