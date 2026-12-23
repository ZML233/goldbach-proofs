import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0072Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 297289 = (1, 93, 47) ∧ (run 298843).2.1 = 234 ∧
        (∀ n : Nat, 294913 ≤ n → n ≤ 299008 → (run n).1 = 1 ∧ (run n).2.1 ≤ 234 ∧ 2 ^ (run n).2.1 * (3 ^ 47 * 297289) ≤ 2 ^ 93 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 297289 93 47 298843 234 294913 299008 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 297289 93 47 234 12 294913 (by decide +kernel))
