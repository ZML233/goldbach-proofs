import Mathlib
import Conjectures.Collatz.TwoClocks0149Certificate

-- SPDX-License-Identifier: Apache-2.0
-- Two-clock question adapted from Rahil Banthia, collatz-density-local,
-- Challenge.lean (map conventions from Kenny Lau, Axiom Math).
-- The 4096 starts end at 262127 < 2^18. On this range e ≤ 17 + 2*u,
-- so u ≤ 34 implies e + u ≤ 119. The block checks arrival and both counts.

theorem Conjectures.Collatz.TwoClocks0119Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (131087+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 119); let u := fun i : Nat => decide ((w i).2.2 ≤ 34); let xs := List.range 4096; (∀ i : Nat, i < 4096 → (w i).1 = 1) ∧ (xs.filter h).length = 1632 ∧ (xs.filter u).length = 1312 ∧ (xs.filter (fun i => h i && u i)).length = 1312) := by
  exact CollatzClock.check 500 17 131087 32 4096 119 34 1632 1312
    (by decide) (by decide) rfl rfl
    (CollatzClock.block 119 34 32 12 131087 1632 1312 (by decide +kernel))
