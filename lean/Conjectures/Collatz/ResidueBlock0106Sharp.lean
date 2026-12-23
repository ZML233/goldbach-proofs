import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0106Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 434274 = (1, 130, 70) ∧ (run 437247).2.1 = 244 ∧
        (∀ n : Nat, 434177 ≤ n → n ≤ 438272 → (run n).1 = 1 ∧ (run n).2.1 ≤ 244 ∧ 2 ^ (run n).2.1 * (3 ^ 70 * 434274) ≤ 2 ^ 130 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 434274 130 70 437247 244 434177 438272 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 434274 130 70 244 12 434177 (by decide +kernel))
