import Conjectures.Erdos.P114.M0494
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ j, w j * ‖1 / (z - ξ j)‖) -
    ‖∑ j, w j • (1 / (z - ξ j))‖
theorem weightedRootDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (z : ℂ) :
    0 ≤ weightedRootDefect ξ w z := by
  apply sub_nonneg.mpr
  calc
    ‖∑ j, w j • (1 / (z - ξ j))‖ ≤
        ∑ j, ‖w j • (1 / (z - ξ j))‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw j)]
theorem measurable_weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) :
    Measurable (weightedRootDefect ξ w) := by
  unfold weightedRootDefect
  fun_prop
theorem weightedRootDefect_add {m : ℕ} (ξ : Fin m → ℂ)
    (w v : Fin m → ℝ) (z : ℂ) :
    weightedRootDefect ξ w z + weightedRootDefect ξ v z ≤
      weightedRootDefect ξ (fun j => w j + v j) z := by
  unfold weightedRootDefect
  simp only [add_mul, add_smul, Finset.sum_add_distrib]
  have hh := norm_add_le
    (∑ j, w j • (1 / (z - ξ j))) (∑ j, v j • (1 / (z - ξ j)))
  linarith
theorem weightedRootDefect_smul {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    weightedRootDefect ξ (fun j => t * w j) z =
      t * weightedRootDefect ξ w z := by
  unfold weightedRootDefect
  simp only [mul_assoc, ← Finset.mul_sum, mul_smul, ← Finset.smul_sum,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_sub]
theorem weightedRootDefect_one {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) :
    weightedRootDefect ξ (fun _ => 1) z = rootTriangleDefect ξ z := by
  simp [weightedRootDefect, rootTriangleDefect]
def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ *
    ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)
theorem weightedRootEnergy_add {m : ℕ} (ξ : Fin m → ℂ)
    (w v : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hv : ∀ j, 0 ≤ v j) :
    weightedRootEnergy ξ w + weightedRootEnergy ξ v ≤
      weightedRootEnergy ξ (fun j => w j + v j) := by
  unfold weightedRootEnergy
  rw [← mul_add]
  gcongr
  have hwM : Measurable (fun z : ℂ => ENNReal.ofReal (weightedRootDefect ξ w z)) :=
    ENNReal.measurable_ofReal.comp (measurable_weightedRootDefect ξ w)
  rw [← lintegral_add_left hwM]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (weightedRootDefect ξ w z) +
    ENNReal.ofReal (weightedRootDefect ξ v z) ≤
      ENNReal.ofReal (weightedRootDefect ξ (fun j => w j + v j) z)
  rw [← ENNReal.ofReal_add (weightedRootDefect_nonneg ξ w hw z)
    (weightedRootDefect_nonneg ξ v hv z)]
  exact ENNReal.ofReal_le_ofReal (weightedRootDefect_add ξ w v z)
theorem weightedRootEnergy_smul {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    weightedRootEnergy ξ (fun j => t * w j) =
      ENNReal.ofReal t * weightedRootEnergy ξ w := by
  unfold weightedRootEnergy
  simp_rw [weightedRootDefect_smul ξ w t ht, ENNReal.ofReal_mul ht]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring
end EHP
