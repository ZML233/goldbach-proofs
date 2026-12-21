import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748SelmerMatrixRankCertificate.OeisA060748RecordTameRows
import Conjectures.EmberEdisonNumberTheory.OeisA060748TameRows6.TameRows

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748TameRows6 : (∀ [Fact (Nat.Prime 3)],
    let g : Fin 8 → OEIS.A060748.EisensteinCoordinates := ![(0, 1), (1, -1), (9, 1), (8, -1), (-11, -2), (-9, 2), (18, -5), (23, 5)]
    let v : Fin 1 → OEIS.A060748.RecordTamePlace 8 := ![⟨103, some 46, 4, (-865269, 192282), 1, ![1, 2, 1, 2, 0, 1, 1, 2]⟩]
    (∀ i, OEIS.A060748.RecordTamePlace.Valid (v i) 9902523 g) ∧
      Module.finrank (ZMod 3) (OEIS.A060748.recordTameMatrix v).mulVecLin.ker ≤ 7) := by
  intro h3 g v
  exact ⟨OEIS.A060748.record6TamePlaces_valid, OEIS.A060748.record6TameKernel_finrank_le⟩
