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

def record7TameGenerators : Fin 11 → EisensteinCoordinates :=
  ![(0, 1), (1, -1), (3, -1), (4, 1), (-5, -2), (-3, 2), (41, 0),
    (10, -3), (13, 3), (-19, -10), (-9, 10)]

def record7TamePlaces : Fin 3 → RecordTamePlace 11 :=
  ![⟨13, some 3, 2, (352129812, 88032453), 0, ![1, 1, 0, 2, 1, 1, 1, 0, 2, 1, 0]⟩,
    ⟨13, some 9, 3, (264097359, -88032453), 0, ![1, 0, 1, 0, 2, 2, 2, 1, 0, 0, 2]⟩,
    ⟨19, some 7, 4, (-180698193, 120465462), 1, ![0, 2, 2, 0, 0, 0, 1, 0, 2, 2, 2]⟩]

theorem record7TamePlaces_valid (i : Fin 3) :
    (record7TamePlaces i).Valid 1144421889 record7TameGenerators := by
  fin_cases i <;> decide +kernel

theorem record7TameKernel_finrank_le :
    Module.finrank (ZMod 3) (recordTameMatrix record7TamePlaces).mulVecLin.ker ≤ 8 := by
  apply recordTameKernel_finrank_le record7TamePlaces ![0, 1, 2]
    (Matrix.of ![![2, 2, 2], ![2, 1, 1], ![1, 2, 1]])
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, recordTameMatrix,
    tameSelmerRow, div_one]
  fin_cases i <;> fin_cases j <;> decide +kernel

end OEIS.A060748
