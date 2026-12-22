import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748LambdaAnnihilatorData
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748CubicSearchCompact
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaAllResidueRows.OeisA060748LambdaAnnihilatorEnumeration

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaAllResidueRows : (∀ (m b : Fin 3 × Fin 3 × Fin 3 × Fin 3),
          OEIS.A060748.lambdaClassCubicSolubleByKeys m b = OEIS.A060748.lambdaAnnihilatorTest m b) := by
  exact OEIS.A060748.lambdaClassCubicSolubleByKeys_eq_annihilatorTest
