import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748LambdaAnnihilatorData
import Conjectures.EmberEdisonNumberTheory.OeisA060748SelmerMatrixRankCertificate.OeisA060748SelmerRankCertificate

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open scoped Matrix

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def lambdaClassCoordinates : LambdaClass ≃ (Fin 4 → ZMod 3) where
  toFun d := ![d.1, d.2.1, d.2.2.1, d.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv d := by
    rcases d with ⟨a, b, c, d⟩
    rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

def lambdaAnnihilatorMatrix (m : LambdaClass) : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  Matrix.of ![lambdaClassCoordinates (lambdaAnnihilator m).1,
    lambdaClassCoordinates (lambdaAnnihilator m).2]

private theorem lambdaCoordinates_dotProduct (u v : LambdaClass) :
    lambdaClassCoordinates u ⬝ᵥ lambdaClassCoordinates v = lambdaClassDot u v := by
  simp [dotProduct, Fin.sum_univ_succ, lambdaClassCoordinates, lambdaClassDot, add_assoc]
  rfl

theorem lambdaAnnihilatorTest_iff_mem_kernel (m b : LambdaClass) :
    lambdaAnnihilatorTest m b = true ↔
      lambdaClassCoordinates b ∈ (lambdaAnnihilatorMatrix m).mulVecLin.ker := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Fin.forall_fin_two]
  have h₀ : ((lambdaAnnihilatorMatrix m) *ᵥ lambdaClassCoordinates b) 0 =
      lambdaClassDot (lambdaAnnihilator m).1 b :=
    lambdaCoordinates_dotProduct _ _
  have h₁ : ((lambdaAnnihilatorMatrix m) *ᵥ lambdaClassCoordinates b) 1 =
      lambdaClassDot (lambdaAnnihilator m).2 b :=
    lambdaCoordinates_dotProduct _ _
  rw [h₀, h₁]
  rcases h : lambdaAnnihilator m with ⟨u, v⟩
  simp only [lambdaAnnihilatorTest, h, Bool.and_eq_true_iff, beq_iff_eq, Pi.zero_apply]
  exact Iff.rfl

set_option maxHeartbeats 1500000 in
private theorem lambdaAnnihilator_has_pivot_minor (m : LambdaClass) :
    ∃ i j : Fin 4, lambdaAnnihilatorMatrix m 0 i * lambdaAnnihilatorMatrix m 1 j -
      lambdaAnnihilatorMatrix m 0 j * lambdaAnnihilatorMatrix m 1 i ≠ 0 := by
  revert m
  decide

theorem lambdaAnnihilatorMatrix_rank (m : LambdaClass) :
    (lambdaAnnihilatorMatrix m).rank = 2 := by
  let A := lambdaAnnihilatorMatrix m
  change A.rank = 2
  refine le_antisymm ?_ ?_
  · rw [← Matrix.rank_transpose]
    exact Matrix.rank_le_width _
  · obtain ⟨i, j, hij⟩ := lambdaAnnihilator_has_pivot_minor m
    have hdet : (A.submatrix (id : Fin 2 → Fin 2) (![i, j] : Fin 2 → Fin 4)).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      exact hij
    have hminor := A.rank_submatrix_le (id : Fin 2 → Fin 2) (![i, j] : Fin 2 → Fin 4)
    rwa [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hminor

theorem lambdaAnnihilatorKernel_finrank (m : LambdaClass) :
    Module.finrank (ZMod 3) (lambdaAnnihilatorMatrix m).mulVecLin.ker = 2 := by
  rw [selmerKernel_finrank, lambdaAnnihilatorMatrix_rank, Fintype.card_fin]

theorem lambdaAnnihilatorTest_natCard (m : LambdaClass) :
    Nat.card {b : LambdaClass // lambdaAnnihilatorTest m b = true} = 9 := by
  rw [Nat.card_congr (lambdaClassCoordinates.subtypeEquiv
    (lambdaAnnihilatorTest_iff_mem_kernel m)), selmerKernel_card, lambdaAnnihilatorMatrix_rank,
    Fintype.card_fin]
  decide

end OEIS.A060748
