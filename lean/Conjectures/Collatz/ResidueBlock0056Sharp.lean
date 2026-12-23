import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0056Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 231798 = (1, 118, 63) ∧ (run 230631).2.1 = 278 ∧
        (∀ n : Nat, 229377 ≤ n → n ≤ 233472 → (run n).1 = 1 ∧ (run n).2.1 ≤ 278 ∧ 2 ^ (run n).2.1 * (3 ^ 63 * 231798) ≤ 2 ^ 118 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 231798 118 63 230631 278 229377 233472 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 231798 118 63 278 12 229377 (by decide +kernel))
