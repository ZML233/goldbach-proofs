import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0103Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 423256 = (1, 84, 41) ∧ (run 423679).2.1 = 263 ∧
        (∀ n : Nat, 421889 ≤ n → n ≤ 425984 → (run n).1 = 1 ∧ (run n).2.1 ≤ 263 ∧ 2 ^ (run n).2.1 * (3 ^ 41 * 423256) ≤ 2 ^ 84 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 423256 84 41 423679 263 421889 425984 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 423256 84 41 263 12 421889 (by decide +kernel))
