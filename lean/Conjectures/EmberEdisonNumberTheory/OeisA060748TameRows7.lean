import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748SelmerMatrixRankCertificate.OeisA060748RecordTameRows
import Conjectures.EmberEdisonNumberTheory.OeisA060748TameRows7.TameRows

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748TameRows7 : (∀ [Fact (Nat.Prime 3)],
    let g : Fin 11 → OEIS.A060748.EisensteinCoordinates := ![(0, 1), (1, -1), (3, -1), (4, 1), (-5, -2), (-3, 2), (41, 0),
    (10, -3), (13, 3), (-19, -10), (-9, 10)]
    let v : Fin 3 → OEIS.A060748.RecordTamePlace 11 := ![⟨13, some 3, 2, (352129812, 88032453), 0, ![1, 1, 0, 2, 1, 1, 1, 0, 2, 1, 0]⟩,
    ⟨13, some 9, 3, (264097359, -88032453), 0, ![1, 0, 1, 0, 2, 2, 2, 1, 0, 0, 2]⟩,
    ⟨19, some 7, 4, (-180698193, 120465462), 1, ![0, 2, 2, 0, 0, 0, 1, 0, 2, 2, 2]⟩]
    (∀ i, OEIS.A060748.RecordTamePlace.Valid (v i) 1144421889 g) ∧
      Module.finrank (ZMod 3) (OEIS.A060748.recordTameMatrix v).mulVecLin.ker ≤ 8) := by
  intro h3 g v
  exact ⟨OEIS.A060748.record7TamePlaces_valid, OEIS.A060748.record7TameKernel_finrank_le⟩
