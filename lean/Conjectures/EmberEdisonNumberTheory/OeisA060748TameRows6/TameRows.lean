import Conjectures.EmberEdisonNumberTheory.OeisA060748SelmerMatrixRankCertificate.OeisA060748RecordTameRows
import Mathlib.Tactic.FinCases

/-
SPDX-License-Identifier: Apache-2.0
Exact finite local certificate for the specified A060748 data.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open scoped Matrix

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def record6TameGenerators : Fin 8 → EisensteinCoordinates :=
  ![(0, 1), (1, -1), (9, 1), (8, -1), (-11, -2), (-9, 2), (18, -5), (23, 5)]

def record6TamePlaces : Fin 1 → RecordTamePlace 8 :=
  ![⟨103, some 46, 4, (-865269, 192282), 1, ![1, 2, 1, 2, 0, 1, 1, 2]⟩]

theorem record6TamePlaces_valid (i : Fin 1) :
    (record6TamePlaces i).Valid 9902523 record6TameGenerators := by
  fin_cases i <;> decide +kernel

theorem record6TameKernel_finrank_le :
    Module.finrank (ZMod 3) (recordTameMatrix record6TamePlaces).mulVecLin.ker ≤ 7 := by
  apply recordTameKernel_finrank_le record6TamePlaces ![0] (Matrix.of ![![1]])
  ext i j
  fin_cases i
  fin_cases j
  decide

end OEIS.A060748
