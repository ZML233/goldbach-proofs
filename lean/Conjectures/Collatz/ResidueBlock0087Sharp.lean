import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0087Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 356379 = (1, 163, 91) ∧ (run 360361).2.1 = 258 ∧
        (∀ n : Nat, 356353 ≤ n → n ≤ 360448 → (run n).1 = 1 ∧ (run n).2.1 ≤ 258 ∧ 2 ^ (run n).2.1 * (3 ^ 91 * 356379) ≤ 2 ^ 163 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 356379 163 91 360361 258 356353 360448 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 356379 163 91 258 12 356353 (by decide +kernel))
