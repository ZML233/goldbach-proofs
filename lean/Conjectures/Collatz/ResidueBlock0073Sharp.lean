import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0073Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 301328 = (1, 74, 35) ∧ (run 300030).2.1 = 234 ∧
        (∀ n : Nat, 299009 ≤ n → n ≤ 303104 → (run n).1 = 1 ∧ (run n).2.1 ≤ 234 ∧ 2 ^ (run n).2.1 * (3 ^ 35 * 301328) ≤ 2 ^ 74 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 301328 74 35 300030 234 299009 303104 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 301328 74 35 234 12 299009 (by decide +kernel))
