import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

open Conjectures.Bsd.SeedC03

theorem Conjectures.Bsd.ClosureC13DiagonalDiagWidth : (∀ {ι : Type*} [Fintype ι]
    {y : ι → ℕ} (hy : Function.Injective y) (a : ι → ℚ) (i : ι), (Conjectures.Bsd.SeedC10C13.C13.diagWidth y a).diagonal (y i) = a i) := by
  classical
  intro ι _ y hy a i
  let ev : HMat ℕ →+ ℝ := {
    toFun := fun A => A.diagonal (y i)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  change ev (∑ j, a j • (QMat.unitRow (y j)).sq) = _
  rw [map_sum]
  have evalTerm (j : ι) :
      ev (a j • (QMat.unitRow (y j)).sq) = if i = j then (a j : ℝ) else 0 := by
    change ((a j • (QMat.unitRow (y j)).sq.mat) (y i) (y i)).re = _
    by_cases h : i = j
    · subst j
      simp [HMat.mat_sq, QMat.mul_apply_fintype, QMat.unitRow, QMat.single_apply]
    · have ne : y i ≠ y j := fun hh => h (hy hh)
      simp [HMat.mat_sq, QMat.mul_apply_fintype, QMat.unitRow, QMat.single_apply, h, ne]
  simp_rw [evalTerm]
  simp
