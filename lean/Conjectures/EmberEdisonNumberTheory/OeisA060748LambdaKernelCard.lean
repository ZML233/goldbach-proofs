import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748LambdaAnnihilatorData
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaKernelCard.OeisA060748LambdaKernelRank

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaKernelCard : (∀ (m : Fin 3 × Fin 3 × Fin 3 × Fin 3), Nat.card {b : Fin 3 × Fin 3 × Fin 3 × Fin 3 // OEIS.A060748.lambdaAnnihilatorTest m b = true} = 9) := by
  intro m
  exact OEIS.A060748.lambdaAnnihilatorTest_natCard m
