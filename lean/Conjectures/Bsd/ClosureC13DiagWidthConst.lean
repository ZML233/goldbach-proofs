import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

open Conjectures.Bsd.SeedC03
open scoped Quaternion

theorem Conjectures.Bsd.ClosureC13DiagWidthConst : (∀ {ι : Type*} [Fintype ι]
    {y : ι → ℕ} (hy : Function.Injective y) (q : ℚ), Conjectures.Bsd.SeedC10C13.C13.diagWidth y (fun _ => q) =
      q • Conjectures.Bsd.SeedC03.HMat.diagId (Finset.univ.image y)) := by
  classical
  intro ι _ y hy q
  apply HMat.ext_apply
  intro x z
  let ev : HMat ℕ →+ ℍ := {
    toFun := fun A => A x z
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  change ev (∑ j, q • (QMat.unitRow (y j)).sq) = (q • (HMat.diagId (Finset.univ.image y)).mat) x z
  rw [map_sum, QMat.rat_smul_apply, HMat.mat_diagId, QMat.diagId_apply]
  have term (j : ι) : ev (q • (QMat.unitRow (y j)).sq) =
      if x = y j ∧ z = y j then q • (1 : ℍ) else 0 := by
    change (q • (QMat.unitRow (y j)).sq.mat) x z = _
    by_cases hx : x = y j <;> by_cases hz : z = y j <;>
      simp [HMat.mat_sq, QMat.mul_apply_fintype, QMat.unitRow, QMat.single_apply, hx, hz]
  simp_rw [term]
  by_cases he : x = z
  · subst z
    by_cases hx : x ∈ Finset.univ.image y
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      simp [hy.eq_iff]
    · have hnone (j : ι) : x ≠ y j := fun h => hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
      simp [hnone, hx]
  · have hnone (j : ι) : ¬ (x = y j ∧ z = y j) := fun h => he (h.1.trans h.2.symm)
    simp [hnone, he]
