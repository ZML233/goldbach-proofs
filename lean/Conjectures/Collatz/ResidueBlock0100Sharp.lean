import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0100Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 412030 = (1, 122, 65) ∧ (run 410011).2.1 = 282 ∧
        (∀ n : Nat, 409601 ≤ n → n ≤ 413696 → (run n).1 = 1 ∧ (run n).2.1 ≤ 282 ∧ 2 ^ (run n).2.1 * (3 ^ 65 * 412030) ≤ 2 ^ 122 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 412030 122 65 410011 282 409601 413696 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 412030 122 65 282 12 409601 (by decide +kernel))
