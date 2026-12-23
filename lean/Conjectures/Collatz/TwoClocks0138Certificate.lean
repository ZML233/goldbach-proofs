import Mathlib
import Conjectures.Collatz.TwoClocks0149Certificate

-- Use the verified dyadic counting theorem from Conjectures.Collatz.TwoClocks0149Certificate.
-- SHA256 cc95d475cbfc1d4d4753ef044834efdf132a0e653a038813f0a011e2c1b71dca

theorem Conjectures.Collatz.TwoClocks0138Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (262165+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 126); let u := fun i : Nat => decide ((w i).2.2 ≤ 36); let xs := List.range 8192; (∀ i : Nat, i < 8192 → (w i).1 = 1) ∧ (xs.filter h).length = 5046 ∧ (xs.filter u).length = 4566 ∧ (xs.filter (fun i => h i && u i)).length = 4566) := by
  refine CollatzClock.check 500 18 262165 32 8192 126 36 5046 4566 (by decide) (by decide) rfl rfl ?_
  exact CollatzClock.block 126 36 32 13 262165 5046 4566 (by decide +kernel)
