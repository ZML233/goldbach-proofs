import Conjectures.Erdos.P114.M0428
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace EHP
def gridAngle (k : ℕ) : ℝ := (k : ℝ) * Real.pi / 256
def gridHeight (j : ℕ) : ℝ := -3 + 3 * (j : ℝ) / 128
theorem gridAngle_width (k : ℕ) : gridAngle (k + 1) - gridAngle k = Real.pi / 256 := by
  simp only [gridAngle, Nat.cast_add, Nat.cast_one]
  ring
theorem gridHeight_width (j : ℕ) : gridHeight (j + 1) - gridHeight j = 3 / 128 := by
  simp only [gridHeight, Nat.cast_add, Nat.cast_one]
  ring
theorem gridAngle_bounds (k : Fin 256) : 0 ≤ gridAngle k ∧ gridAngle (k.val + 1) ≤ Real.pi := by
  constructor
  · unfold gridAngle
    positivity
  · have hk : (k.val : ℝ) + 1 ≤ 256 := by exact_mod_cast k.isLt
    have H := mul_le_mul_of_nonneg_right hk Real.pi_pos.le
    simp only [gridAngle, Nat.cast_add, Nat.cast_one]
    linarith
theorem uniformGrid_disjoint (i j : Fin 256 × Fin 256) (hij : i ≠ j) :
    Disjoint ((Set.Ioo (gridAngle i.1) (gridAngle (i.1.val + 1))) ×ˢ
      (Set.Ioo (gridHeight i.2) (gridHeight (i.2.val + 1))))
      ((Set.Ioo (gridAngle j.1) (gridAngle (j.1.val + 1))) ×ˢ
      (Set.Ioo (gridHeight j.2) (gridHeight (j.2.val + 1)))) := by
  apply Set.disjoint_left.mpr
  rintro ⟨θ, h⟩ hi hj
  change (gridAngle i.1 < θ ∧ θ < gridAngle (i.1.val + 1)) ∧
    (gridHeight i.2 < h ∧ h < gridHeight (i.2.val + 1)) at hi
  change (gridAngle j.1 < θ ∧ θ < gridAngle (j.1.val + 1)) ∧
    (gridHeight j.2 < h ∧ h < gridHeight (j.2.val + 1)) at hj
  by_cases hfirst : i.1 = j.1
  · have hsecond : i.2 ≠ j.2 := fun he => hij (Prod.ext hfirst he)
    have hval : i.2.val ≠ j.2.val := fun he => hsecond (Fin.ext he)
    have hgap : i.2.val + 1 ≤ j.2.val ∨ j.2.val + 1 ≤ i.2.val := by omega
    rcases hgap with hg | hg
    · have hg' : (i.2.val : ℝ) + 1 ≤ j.2.val := by exact_mod_cast hg
      simp only [gridHeight, Nat.cast_add, Nat.cast_one] at hi hj
      linarith [hi.2.2, hj.2.1]
    · have hg' : (j.2.val : ℝ) + 1 ≤ i.2.val := by exact_mod_cast hg
      simp only [gridHeight, Nat.cast_add, Nat.cast_one] at hi hj
      linarith [hj.2.2, hi.2.1]
  · have hval : i.1.val ≠ j.1.val := fun he => hfirst (Fin.ext he)
    have hgap : i.1.val + 1 ≤ j.1.val ∨ j.1.val + 1 ≤ i.1.val := by omega
    rcases hgap with hg | hg
    · have hg' : (i.1.val : ℝ) + 1 ≤ j.1.val := by exact_mod_cast hg
      have H := mul_le_mul_of_nonneg_right hg' Real.pi_pos.le
      simp only [gridAngle, Nat.cast_add, Nat.cast_one] at hi hj
      linarith [hi.1.2, hj.1.1]
    · have hg' : (j.1.val : ℝ) + 1 ≤ i.1.val := by exact_mod_cast hg
      have H := mul_le_mul_of_nonneg_right hg' Real.pi_pos.le
      simp only [gridAngle, Nat.cast_add, Nat.cast_one] at hi hj
      linarith [hj.1.2, hi.1.1]
theorem uniformGrid_area_le_region (I : Finset (Fin 256 × Fin 256))
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hF : ∀ i ∈ I, ∀ θ ∈ Set.Icc (gridAngle i.1) (gridAngle (i.1.val + 1)),
      ∀ h ∈ Set.Icc (gridHeight i.2) (gridHeight (i.2.val + 1)), F θ h) :
    (I.card : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        if F θ h then (1 : ℝ≥0∞) else 0 := by
  have H := rectangle_area_le_region I
    (fun i => gridAngle i.1) (fun i => gridAngle (i.1.val + 1))
    (fun i => gridHeight i.2) (fun i => gridHeight (i.2.val + 1)) F
    (fun i _ => gridAngle_bounds i.1)
    (fun i _ j _ hne => uniformGrid_disjoint i j hne)
    (fun i hi θ hθ h hh => hF i hi θ ⟨hθ.1.le, hθ.2.le⟩ h ⟨hh.1.le, hh.2.le⟩)
  have hw : ENNReal.ofReal (Real.pi / 256) * ENNReal.ofReal (3 / 128) =
      ENNReal.ofReal (3 * Real.pi / 32768) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simpa only [gridAngle_width, gridHeight_width, hw, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id] using H
end EHP
