import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748SelmerMatrixRankCertificate.OeisA060748RecordTameRows

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748SelmerMatrixRankCertificate : (∀ (k n : ℕ) [Fact (Nat.Prime 3)] (A : Matrix (Fin k) (Fin n) (ZMod 3))
    (cols : Fin k → Fin n) (B : Matrix (Fin k) (Fin k) (ZMod 3)),
    B * A.submatrix id cols = 1 →
    Module.finrank (ZMod 3) A.mulVecLin.ker ≤ n - k) := by
  intro k n inst A cols B hB
  rw [OEIS.A060748.selmerKernel_finrank, Fintype.card_fin]
  have h := OEIS.A060748.selmerMatrix_rank_ge_of_leftInverseMinor A id cols B hB
  omega
