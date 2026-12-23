import Mathlib
import Conjectures.Collatz.TwoClocks0149Certificate

-- SPDX-License-Identifier: Apache-2.0
-- A finite two-clock count, motivated by the local density question of
-- Rahil Banthia (anotb, collatz-density-local, Challenge.lean, Apache-2.0),
-- whose definitions go back to Kenny Lau (AxiomMath, CollatzPositiveDensity).
-- No code of those projects is used here: the frozen statement counts
-- shortcut steps and odd steps with its own 500-step run.
--
-- This file contains no new mathematics. It reuses three verified community
-- modules of this repository, contributed by carl-joseph-lee:
--   * Conjectures.Collatz.TwoClocks0019Certificate
--       CollatzClock.check: a Boolean audit of termination and of the two
--       marginal counts gives all four conclusions. The joint count is forced,
--       because for starts below 2^(r+1) an odd time of at most 2r already
--       bounds the ordinary time by 7r.
--   * Conjectures.Collatz.ResidueBlock0071Sharp
--       CollatzBlocks.eval: a table-driven evaluator, proved equal to the
--       500-step run.
--   * Conjectures.Collatz.TwoClocks0149Certificate
--       CollatzClock.block: a balanced binary evaluation of the audit over
--       a progression of length 2^k.
--
-- Here r = 17, so the budgets are 119 = 7 * 17 and 34 = 2 * 17. The
-- 4096 = 2^12 starts are 131077 + 32 * i, the residue class 5 modulo 32 in
-- the dyadic block from 2^17 up to 2^18. The largest start is 262117.
-- The kernel evaluates the balanced audit once.

theorem Conjectures.Collatz.TwoClocks0114Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (131077+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 119); let u := fun i : Nat => decide ((w i).2.2 ≤ 34); let xs := List.range 4096; (∀ i : Nat, i < 4096 → (w i).1 = 1) ∧ (xs.filter h).length = 2297 ∧ (xs.filter u).length = 2010 ∧ (xs.filter (fun i => h i && u i)).length = 2010) := by
  exact CollatzClock.check 500 17 131077 32 4096 119 34 2297 2010
    (by decide) (by decide) rfl rfl
    (CollatzClock.block 119 34 32 12 131077 2297 2010 (by decide +kernel))
