import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow00.OeisA060748LambdaAnnihilatorRows00
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow01.OeisA060748LambdaAnnihilatorRows01
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow02.OeisA060748LambdaAnnihilatorRows02
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow10.OeisA060748LambdaAnnihilatorRows10
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow11.OeisA060748LambdaAnnihilatorRows11
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow12.OeisA060748LambdaAnnihilatorRows12
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow20.OeisA060748LambdaAnnihilatorRows20
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow21.OeisA060748LambdaAnnihilatorRows21
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaRow22.OeisA060748LambdaAnnihilatorRows22

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

def lambdaCompactRowCheck (m : LambdaClass) : Bool :=
  lambdaClasses.all fun b => lambdaClassCubicSolubleCompact m b == lambdaAnnihilatorTest m b

theorem lambdaCompactRowCheck_all (m : LambdaClass) :
    lambdaCompactRowCheck m = true := by
  rcases m with ⟨a, b, c, d⟩
  fin_cases a <;> fin_cases b
  · exact lambdaCompactRowCheck_00 c d
  · exact lambdaCompactRowCheck_01 c d
  · exact lambdaCompactRowCheck_02 c d
  · exact lambdaCompactRowCheck_10 c d
  · exact lambdaCompactRowCheck_11 c d
  · exact lambdaCompactRowCheck_12 c d
  · exact lambdaCompactRowCheck_20 c d
  · exact lambdaCompactRowCheck_21 c d
  · exact lambdaCompactRowCheck_22 c d

theorem lambdaClassCubicSolubleByKeys_eq_annihilatorTest (m b : LambdaClass) :
    lambdaClassCubicSolubleByKeys m b = lambdaAnnihilatorTest m b := by
  rw [← lambdaClassCubicSolubleCompact_eq]
  exact (beq_iff_eq).mp ((List.all_eq_true.mp (lambdaCompactRowCheck_all m)) b (mem_lambdaClasses b))

end OEIS.A060748
