import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0046Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 190720 = (1, 67, 31) ∧ (run 189855).2.1 = 227 ∧
        (∀ n : Nat, 188417 ≤ n → n ≤ 192512 → (run n).1 = 1 ∧ (run n).2.1 ≤ 227 ∧ 2 ^ (run n).2.1 * (3 ^ 31 * 190720) ≤ 2 ^ 67 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 190720 67 31 189855 227 188417 192512 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 190720 67 31 227 12 188417 (by decide +kernel))
