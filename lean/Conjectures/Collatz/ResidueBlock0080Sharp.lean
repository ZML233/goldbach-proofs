import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0080Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 329998 = (1, 109, 57) ∧ (run 329151).2.1 = 223 ∧
        (∀ n : Nat, 327681 ≤ n → n ≤ 331776 → (run n).1 = 1 ∧ (run n).2.1 ≤ 223 ∧ 2 ^ (run n).2.1 * (3 ^ 57 * 329998) ≤ 2 ^ 109 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 329998 109 57 329151 223 327681 331776 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 329998 109 57 223 12 327681 (by decide +kernel))
