import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0051Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 211628 = (1, 83, 41) ∧ (run 211051).2.1 = 224 ∧
        (∀ n : Nat, 208897 ≤ n → n ≤ 212992 → (run n).1 = 1 ∧ (run n).2.1 ≤ 224 ∧ 2 ^ (run n).2.1 * (3 ^ 41 * 211628) ≤ 2 ^ 83 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 211628 83 41 211051 224 208897 212992 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 211628 83 41 224 12 208897 (by decide +kernel))
