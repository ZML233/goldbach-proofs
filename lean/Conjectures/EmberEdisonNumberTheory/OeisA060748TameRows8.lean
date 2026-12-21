import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748SelmerMatrixRankCertificate.OeisA060748RecordTameRows
import Conjectures.EmberEdisonNumberTheory.OeisA060748TameRows8.TameRows

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748TameRows8 : (∀ [Fact (Nat.Prime 3)],
    let g : Fin 14 → OEIS.A060748.EisensteinCoordinates := ![(0, 1), (1, -1), (2, 0), (5, 0), (3, 1), (2, -1), (11, 0), (3, -1),
    (4, 1), (17, 0), (29, 0), (41, 0), (47, 0), (59, 0)]
    let v : Fin 5 → OEIS.A060748.RecordTamePlace 14 := ![⟨2, none, 2, (841600494735, 0), 0, ![1, 2, 0, 0, 2, 1, 0, 2, 1, 0, 0, 0, 0, 0]⟩,
    ⟨5, none, 3, (336640197894, 0), 0, ![2, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0]⟩,
    ⟨7, some 4, 4, (480914568420, -240457284210), 0, ![2, 2, 1, 1, 0, 1, 2, 0, 0, 2, 0, 0, 1, 2]⟩,
    ⟨7, some 2, 5, (721371852630, 240457284210), 0, ![2, 0, 2, 2, 2, 0, 1, 0, 0, 1, 0, 0, 2, 1]⟩,
    ⟨13, some 3, 7, (517907996760, 129476999190), 1, ![1, 1, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 2]⟩]
    (∀ i, OEIS.A060748.RecordTamePlace.Valid (v i) 1683200989470 g) ∧
      Module.finrank (ZMod 3) (OEIS.A060748.recordTameMatrix v).mulVecLin.ker ≤ 9) := by
  intro h3 g v
  exact ⟨OEIS.A060748.record8TamePlaces_valid, OEIS.A060748.record8TameKernel_finrank_le⟩
