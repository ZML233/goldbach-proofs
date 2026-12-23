import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0084Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 347649 = (1, 117, 62) ∧ (run 345947).2.1 = 277 ∧
        (∀ n : Nat, 344065 ≤ n → n ≤ 348160 → (run n).1 = 1 ∧ (run n).2.1 ≤ 277 ∧ 2 ^ (run n).2.1 * (3 ^ 62 * 347649) ≤ 2 ^ 117 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 347649 117 62 345947 277 344065 348160 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 347649 117 62 277 12 344065 (by decide +kernel))
