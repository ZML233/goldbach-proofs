import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0074Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 304799 = (1, 139, 76) ∧ (run 303707).2.1 = 215 ∧
        (∀ n : Nat, 303105 ≤ n → n ≤ 307200 → (run n).1 = 1 ∧ (run n).2.1 ≤ 215 ∧ 2 ^ (run n).2.1 * (3 ^ 76 * 304799) ≤ 2 ^ 139 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 304799 139 76 303707 215 303105 307200 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 304799 139 76 215 12 303105 (by decide +kernel))
