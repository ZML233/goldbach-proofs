import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Rank

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {I J : Type*} [Fintype I]

theorem selmerKernel_finrank (A : Matrix J I (ZMod 3)) :
    Module.finrank (ZMod 3) A.mulVecLin.ker = Fintype.card I - A.rank := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi] at h
  omega

theorem selmerKernel_card (A : Matrix J I (ZMod 3)) :
    Nat.card A.mulVecLin.ker = 3 ^ (Fintype.card I - A.rank) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), selmerKernel_finrank,
    Nat.card_eq_fintype_card, ZMod.card]

theorem selmerMatrix_rank_ge_of_leftInverseMinor (A : Matrix J I (ZMod 3))
    {k : ℕ} (rows : Fin k → J) (cols : Fin k → I) (B : Matrix (Fin k) (Fin k) (ZMod 3))
    (hB : B * A.submatrix rows cols = 1) : k ≤ A.rank := by
  have h := Matrix.rank_mul_le_right B (A.submatrix rows cols)
  rw [hB, Matrix.rank_one, Fintype.card_fin] at h
  exact h.trans (A.rank_submatrix_le rows cols)

theorem rank_succ_le_of_selmerKernel_embedding (A : Matrix J I (ZMod 3))
    {Q : Type*} {r : ℕ} (hQ : 3 ^ (r + 1) ≤ Nat.card Q)
    (e : Q ↪ A.mulVecLin.ker) : r + 1 ≤ Fintype.card I - A.rank := by
  have h := hQ.trans (Nat.card_le_card_of_injective e e.injective)
  rw [selmerKernel_card] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h

theorem rank_succ_add_minor_le_of_selmerCertificate (A : Matrix J I (ZMod 3))
    {Q : Type*} {r k : ℕ} (hQ : 3 ^ (r + 1) ≤ Nat.card Q)
    (e : Q ↪ A.mulVecLin.ker)
    (rows : Fin k → J) (cols : Fin k → I) (B : Matrix (Fin k) (Fin k) (ZMod 3))
    (hB : B * A.submatrix rows cols = 1) : r + 1 + k ≤ Fintype.card I := by
  have hlower := rank_succ_le_of_selmerKernel_embedding A hQ e
  have hpivot := selmerMatrix_rank_ge_of_leftInverseMinor A rows cols B hB
  omega

end OEIS.A060748
