import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0095Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 391106 = (1, 114, 60) ∧ (run 389191).2.1 = 274 ∧
        (∀ n : Nat, 389121 ≤ n → n ≤ 393216 → (run n).1 = 1 ∧ (run n).2.1 ≤ 274 ∧ 2 ^ (run n).2.1 * (3 ^ 60 * 391106) ≤ 2 ^ 114 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 391106 114 60 389191 274 389121 393216 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 391106 114 60 274 12 389121 (by decide +kernel))
