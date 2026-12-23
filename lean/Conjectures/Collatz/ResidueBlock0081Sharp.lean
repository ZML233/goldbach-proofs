import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0081Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 334422 = (1, 90, 45) ∧ (run 332022).2.1 = 223 ∧
        (∀ n : Nat, 331777 ≤ n → n ≤ 335872 → (run n).1 = 1 ∧ (run n).2.1 ≤ 223 ∧ 2 ^ (run n).2.1 * (3 ^ 45 * 334422) ≤ 2 ^ 90 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 334422 90 45 332022 223 331777 335872 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 334422 90 45 223 12 331777 (by decide +kernel))
