import Mathlib
import Conjectures.Collatz.TwoClocks0149Certificate

-- SPDX-License-Identifier: Apache-2.0
-- Two-clock question adapted from Rahil Banthia, collatz-density-local,
-- Challenge.lean (map conventions from Kenny Lau, Axiom Math).
-- The 16384 starts end at 1048575 < 2^20. On this range e ≤ 19 + 2*u,
-- so u ≤ 38 implies e + u ≤ 133. The block checks arrival and both counts.

theorem Conjectures.Collatz.TwoClocks0159Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (524319+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 133); let u := fun i : Nat => decide ((w i).2.2 ≤ 38); let xs := List.range 16384; (∀ i : Nat, i < 16384 → (w i).1 = 1) ∧ (xs.filter h).length = 5205 ∧ (xs.filter u).length = 3802 ∧ (xs.filter (fun i => h i && u i)).length = 3802) := by
  exact CollatzClock.check 500 19 524319 32 16384 133 38 5205 3802
    (by decide) (by decide) rfl rfl
    (CollatzClock.block 133 38 32 14 524319 5205 3802 (by decide +kernel))
