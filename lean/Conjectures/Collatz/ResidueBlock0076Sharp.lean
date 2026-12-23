import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0076Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 313170 = (1, 101, 52) ∧ (run 312318).2.1 = 242 ∧
        (∀ n : Nat, 311297 ≤ n → n ≤ 315392 → (run n).1 = 1 ∧ (run n).2.1 ≤ 242 ∧ 2 ^ (run n).2.1 * (3 ^ 52 * 313170) ≤ 2 ^ 101 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 313170 101 52 312318 242 311297 315392 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 313170 101 52 242 12 311297 (by decide +kernel))
