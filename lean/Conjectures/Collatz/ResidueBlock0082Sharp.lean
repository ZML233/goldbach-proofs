import Conjectures.Collatz.ResidueBlock0071Sharp

theorem Conjectures.Collatz.ResidueBlock0082Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 339008 = (1, 71, 33) ∧ (run 336199).2.1 = 231 ∧
        (∀ n : Nat, 335873 ≤ n → n ≤ 339968 → (run n).1 = 1 ∧ (run n).2.1 ≤ 231 ∧ 2 ^ (run n).2.1 * (3 ^ 33 * 339008) ≤ 2 ^ 71 * (3 ^ (run n).2.2 * n))) := by
  exact CollatzBlocks.certify 339008 71 33 336199 231 335873 339968 4096
    rfl (by decide +kernel) (by decide +kernel)
    (CollatzBlocks.tree_covers 339008 71 33 231 12 335873 (by decide +kernel))
