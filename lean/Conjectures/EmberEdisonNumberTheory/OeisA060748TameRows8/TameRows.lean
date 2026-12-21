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

def record8TameGenerators : Fin 14 → EisensteinCoordinates :=
  ![(0, 1), (1, -1), (2, 0), (5, 0), (3, 1), (2, -1), (11, 0), (3, -1),
    (4, 1), (17, 0), (29, 0), (41, 0), (47, 0), (59, 0)]

def record8TamePlaces : Fin 5 → RecordTamePlace 14 :=
  ![⟨2, none, 2, (841600494735, 0), 0, ![1, 2, 0, 0, 2, 1, 0, 2, 1, 0, 0, 0, 0, 0]⟩,
    ⟨5, none, 3, (336640197894, 0), 0, ![2, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0]⟩,
    ⟨7, some 4, 4, (480914568420, -240457284210), 0, ![2, 2, 1, 1, 0, 1, 2, 0, 0, 2, 0, 0, 1, 2]⟩,
    ⟨7, some 2, 5, (721371852630, 240457284210), 0, ![2, 0, 2, 2, 2, 0, 1, 0, 0, 1, 0, 0, 2, 1]⟩,
    ⟨13, some 3, 7, (517907996760, 129476999190), 1, ![1, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 2]⟩]

theorem record8TamePlaces_valid (i : Fin 5) :
    (record8TamePlaces i).Valid 1683200989470 record8TameGenerators := by
  fin_cases i <;> decide +kernel

theorem record8TameKernel_finrank_le :
    Module.finrank (ZMod 3) (recordTameMatrix record8TamePlaces).mulVecLin.ker ≤ 9 := by
  apply recordTameKernel_finrank_le record8TamePlaces ![0, 1, 2, 4, 7]
    (Matrix.of ![![2, 0, 2, 0, 1], ![1, 1, 0, 1, 1], ![0, 1, 0, 1, 2],
      ![1, 2, 1, 1, 0], ![2, 0, 1, 1, 0]])
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, recordTameMatrix,
    tameSelmerRow, div_one]
  fin_cases i <;> fin_cases j <;> decide +kernel

end OEIS.A060748
