import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0050Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 206015 = (1, 121, 65) ∧ (run 206847).2.1 = 235 ∧
        (∀ n : Nat, 204801 ≤ n → n ≤ 208896 → (run n).1 = 1 ∧ (run n).2.1 ≤ 235 ∧ 2 ^ (run n).2.1 * (3 ^ 65 * 206015) ≤ 2 ^ 121 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 206015 121 65 206847 235 204801 208896 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 206015 121 65 235 12 204801 (by decide +kernel))
