import Conjectures.Erdos.P114.M0660
import Mathlib.Analysis.InnerProductSpace.Basic
noncomputable section
open scoped InnerProductSpace
namespace EHP
theorem shifted_chord_disk_geometry (u v : ℂ) (C δ : ℝ) (hu : ‖u‖=1)
    (hv : ‖v‖=1) (hC : 0<C) (hδ : 0<δ) (hsq : C^2+δ^2=1)
    (hball : ‖v-C • u‖≤δ) :
    C ≤ ⟪v,u⟫_ℝ ∧ ‖v-(C+(2/5)*δ) • u‖ ≤ (27/25)*δ := by
  have hs := (sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hball
  rw [norm_sub_sq_real,hv,norm_smul,Real.norm_eq_abs,abs_of_pos hC,hu,
    real_inner_smul_right] at hs
  have hproj : C ≤ ⟪v,u⟫_ℝ := by
    by_contra! h
    nlinarith only [hs,hsq,mul_pos hC (sub_pos.mpr h)]
  refine ⟨hproj,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,hv,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hu,
    real_inner_smul_right]
  nlinarith only [hs, mul_nonneg hδ.le (sub_nonneg.mpr hproj),sq_nonneg δ]
end EHP
