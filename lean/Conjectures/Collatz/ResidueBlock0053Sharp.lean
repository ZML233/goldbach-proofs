import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0053Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 219998 = (1, 110, 58) ∧ (run 219899).2.1 = 224 ∧
        (∀ n : Nat, 217089 ≤ n → n ≤ 221184 → (run n).1 = 1 ∧ (run n).2.1 ≤ 224 ∧ 2 ^ (run n).2.1 * (3 ^ 58 * 219998) ≤ 2 ^ 110 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 219998 110 58 219899 224 217089 221184 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 219998 110 58 224 12 217089 (by decide +kernel))
