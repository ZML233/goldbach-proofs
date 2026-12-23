import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13i

open scoped Quaternion

namespace Conjectures.Bsd

open Conjectures.Bsd.SeedC03

private lemma rat_hmat_smul_eq_diag {ι : Type} (q : ℚ) (A : HMat ι) :
    q • A = (q : ℝ) • A := by
  apply HMat.mat_injective
  rw [HMat.mat_rat_smul, HMat.mat_smul]
  apply QMat.ext
  intro i j
  rw [QMat.rat_smul_apply, QMat.smul_apply]
  ext <;> simp [Rat.smul_def]

private lemma quaternion_re_sum_diag {α : Type*} (s : Finset α) (f : α → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma qmat_sq_nonneg_diag {ι κ : Type} [Fintype ι] (M : QMat ι κ) :
    0 ≤ M.sq := by
  rw [HMat.nonneg_iff]
  intro x
  have h1 : (M.sq).quad x = ((M * x).adj * (M * x)).tr := by
    rw [HMat.quad, HMat.mat_sq, QMat.adj_mul]
    simp only [QMat.mul_assoc]
  rw [h1]
  rw [QMat.tr_fintype]
  simp only [Fintype.sum_unique, QMat.mul_apply_fintype, QMat.adj_apply,
    Quaternion.star_mul_self]
  rw [quaternion_re_sum_diag]
  simp only [Quaternion.re_coe]
  exact Finset.sum_nonneg (fun _ _ => Quaternion.normSq_nonneg)

theorem ClosureC13DiagWidthMono : (∀ {ι : Type*} [Fintype ι]
    (y : ι → ℕ), Monotone (Conjectures.Bsd.SeedC10C13.C13.diagWidth y)) := by
  intro ι _ y a b hab
  unfold Conjectures.Bsd.SeedC10C13.C13.diagWidth
  apply Finset.sum_le_sum
  intro i _
  let B : HMat ℕ := (QMat.unitRow (y i)).sq
  have hB : 0 ≤ B := qmat_sq_nonneg_diag _
  have hleQ : a i ≤ b i := hab i
  have hle : (a i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hleQ
  have hsub : (0 : ℝ) ≤ (b i : ℝ) - (a i : ℝ) := sub_nonneg.mpr hle
  calc
    a i • B = (a i : ℝ) • B := rat_hmat_smul_eq_diag (a i) B
    _ ≤ (a i : ℝ) • B + ((b i : ℝ) - (a i : ℝ)) • B :=
      le_add_of_nonneg_right (smul_nonneg hsub hB)
    _ = (b i : ℝ) • B := by
      rw [← add_smul]
      congr 1
      ring
    _ = b i • B := (rat_hmat_smul_eq_diag (b i) B).symm

end Conjectures.Bsd