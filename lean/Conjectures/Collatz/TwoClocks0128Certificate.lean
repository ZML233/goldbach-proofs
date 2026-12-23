import Mathlib
import Conjectures.Collatz.TwoClocks0149Certificate

-- SPDX-License-Identifier: Apache-2.0
-- Two-clock question adapted from Rahil Banthia, collatz-density-local,
-- Challenge.lean (map conventions from Kenny Lau, Axiom Math).
-- The 8192 starts end at 524257 < 2^19. On this range e ≤ 18 + 2*u,
-- so u ≤ 36 implies e + u ≤ 126. The block checks arrival and both counts.

theorem Conjectures.Collatz.TwoClocks0128Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (262145+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 126); let u := fun i : Nat => decide ((w i).2.2 ≤ 36); let xs := List.range 8192; (∀ i : Nat, i < 8192 → (w i).1 = 1) ∧ (xs.filter h).length = 3817 ∧ (xs.filter u).length = 3212 ∧ (xs.filter (fun i => h i && u i)).length = 3212) := by
  exact CollatzClock.check 500 18 262145 32 8192 126 36 3817 3212
    (by decide) (by decide) rfl rfl
    (CollatzClock.block 126 36 32 13 262145 3817 3212 (by decide +kernel))
