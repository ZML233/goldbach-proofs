import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748CubicSearchCompact
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748LambdaAnnihilatorData

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem lambdaCompactRowCheck_20 (c d : Fin 3) :
    (lambdaClasses.all fun b =>
      lambdaClassCubicSolubleCompact (2, 0, c, d) b ==
        lambdaAnnihilatorTest (2, 0, c, d) b) = true := by
  revert c d
  decide +kernel

end OEIS.A060748
