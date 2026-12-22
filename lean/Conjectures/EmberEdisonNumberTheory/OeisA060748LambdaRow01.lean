import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748LambdaAnnihilatorData
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748CubicSearchCompact
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow01.OeisA060748LambdaAnnihilatorRows01

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow01 : (∀ (c d : Fin 3) (e : Fin 3 × Fin 3 × Fin 3 × Fin 3),
          OEIS.A060748.lambdaClassCubicSolubleCompact (0, 1, c, d) e =
            OEIS.A060748.lambdaAnnihilatorTest (0, 1, c, d) e) := by
  intro c d e
  exact (beq_iff_eq).mp ((List.all_eq_true.mp (OEIS.A060748.lambdaCompactRowCheck_01 c d))
    e (OEIS.A060748.mem_lambdaClasses e))
