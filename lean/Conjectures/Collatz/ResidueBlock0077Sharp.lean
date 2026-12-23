import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0077Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 317442 = (1, 82, 40) ∧ (run 316577).2.1 = 223 ∧
        (∀ n : Nat, 315393 ≤ n → n ≤ 319488 → (run n).1 = 1 ∧ (run n).2.1 ≤ 223 ∧ 2 ^ (run n).2.1 * (3 ^ 40 * 317442) ≤ 2 ^ 82 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 317442 82 40 316577 223 315393 319488 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 317442 82 40 223 12 315393 (by decide +kernel))
