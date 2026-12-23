import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0075Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 309023 = (1, 120, 64) ∧ (run 308071).2.1 = 234 ∧
        (∀ n : Nat, 307201 ≤ n → n ≤ 311296 → (run n).1 = 1 ∧ (run n).2.1 ≤ 234 ∧ 2 ^ (run n).2.1 * (3 ^ 64 * 309023) ≤ 2 ^ 120 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 309023 120 64 308071 234 307201 311296 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 309023 120 64 234 12 307201 (by decide +kernel))
