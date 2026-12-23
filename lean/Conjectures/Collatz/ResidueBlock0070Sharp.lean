import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0070Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 289422 = (1, 131, 71) ∧ (run 288489).2.1 = 245 ∧
        (∀ n : Nat, 286721 ≤ n → n ≤ 290816 → (run n).1 = 1 ∧ (run n).2.1 ≤ 245 ∧ 2 ^ (run n).2.1 * (3 ^ 71 * 289422) ≤ 2 ^ 131 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 289422 131 71 288489 245 286721 290816 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 289422 131 71 245 12 286721 (by decide +kernel))
