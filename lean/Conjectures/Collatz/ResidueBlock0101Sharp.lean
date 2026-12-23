import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0101Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 417561 = (1, 103, 53) ∧ (run 416423).2.1 = 244 ∧
        (∀ n : Nat, 413697 ≤ n → n ≤ 417792 → (run n).1 = 1 ∧ (run n).2.1 ≤ 244 ∧ 2 ^ (run n).2.1 * (3 ^ 53 * 417561) ≤ 2 ^ 103 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 417561 103 53 416423 244 413697 417792 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 417561 103 53 244 12 413697 (by decide +kernel))
