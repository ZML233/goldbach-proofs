import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0102Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 417904 = (1, 103, 53) ∧ (run 418431).2.1 = 217 ∧
        (∀ n : Nat, 417793 ≤ n → n ≤ 421888 → (run n).1 = 1 ∧ (run n).2.1 ≤ 217 ∧ 2 ^ (run n).2.1 * (3 ^ 53 * 417904) ≤ 2 ^ 103 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 417904 103 53 418431 217 417793 421888 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 417904 103 53 217 12 417793 (by decide +kernel))
