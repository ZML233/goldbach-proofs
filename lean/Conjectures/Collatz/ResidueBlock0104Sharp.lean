import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0104Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 428139 = (1, 149, 82) ∧ (run 427762).2.1 = 236 ∧
        (∀ n : Nat, 425985 ≤ n → n ≤ 430080 → (run n).1 = 1 ∧ (run n).2.1 ≤ 236 ∧ 2 ^ (run n).2.1 * (3 ^ 82 * 428139) ≤ 2 ^ 149 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 428139 149 82 427762 236 425985 430080 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 428139 149 82 236 12 425985 (by decide +kernel))
