import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0054Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 222951 = (1, 91, 46) ∧ (run 225023).2.1 = 232 ∧
        (∀ n : Nat, 221185 ≤ n → n ≤ 225280 → (run n).1 = 1 ∧ (run n).2.1 ≤ 232 ∧ 2 ^ (run n).2.1 * (3 ^ 46 * 222951) ≤ 2 ^ 91 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 222951 91 46 225023 232 221185 225280 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 222951 91 46 232 12 221185 (by decide +kernel))
