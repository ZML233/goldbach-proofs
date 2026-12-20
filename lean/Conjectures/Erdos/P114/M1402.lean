import Conjectures.Erdos.P114.M1387
import Conjectures.Erdos.P114.M1396
import Conjectures.Erdos.P114.M0756
noncomputable section
namespace EHP
def gridCellRadius (j : ℕ) : ℝ := max |gridHeight j| |gridHeight (j + 1)|
def gridCellDistance (j : ℕ) : ℝ := max 0 (max (gridHeight j) (-gridHeight (j + 1)))
theorem gridCellRadius_nonneg (j : ℕ) : 0 ≤ gridCellRadius j :=
  (abs_nonneg _).trans (le_max_left _ _)
theorem gridCellDistance_nonneg (j : ℕ) : 0 ≤ gridCellDistance j := le_max_left _ _
theorem gridCell_height_bounds (j : ℕ) (h : ℝ)
    (hh : h ∈ Set.Icc (gridHeight j) (gridHeight (j + 1))) :
    gridCellDistance j ≤ |h| ∧ |h| ≤ gridCellRadius j := by
  constructor
  · exact max_le (abs_nonneg _) (max_le (hh.1.trans (le_abs_self _))
      ((neg_le_neg hh.2).trans (neg_le_abs _)))
  · apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hh.1),
      hh.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
def uniformGridError (n F G : ℝ) (j : ℕ) : ℝ :=
  (10 * cubicAngularError n F G (gridCellRadius j) / 256 ^ 2 +
    max 0 (48 * F * gridCellRadius j ^ 2 + 24 * G * gridCellRadius j +
      2 * F ^ 2 - 120 * gridCellDistance j ^ 4) * (3 / 128) ^ 2) / 8
theorem uniformGridError_bounds_interpolation (n F G : ℝ) (k j : ℕ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    (cubicAngularError n F G (gridCellRadius j) *
      (gridAngle (k + 1) - gridAngle k) ^ 2 +
      max 0 (48 * F * gridCellRadius j ^ 2 + 24 * G * gridCellRadius j +
        2 * F ^ 2 - 120 * gridCellDistance j ^ 4) *
          (gridHeight (j + 1) - gridHeight j) ^ 2) / 8 ≤ uniformGridError n F G j := by
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have H := mul_le_mul_of_nonneg_left hp
    (cubicAngularError_nonneg n F G (gridCellRadius j) hF hG (gridCellRadius_nonneg j))
  rw [gridAngle_width, gridHeight_width]
  unfold uniformGridError
  nlinarith
theorem cubicCoordinate_positive_on_grid_cell (n k j : ℕ) (A B u : ℂ) (F G : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G)
    (h₀₀ : uniformGridError n F G j < cubicCoordinateTest n A B u (gridAngle k) (gridHeight j))
    (h₀₁ : uniformGridError n F G j < cubicCoordinateTest n A B u (gridAngle k) (gridHeight (j + 1)))
    (h₁₀ : uniformGridError n F G j < cubicCoordinateTest n A B u (gridAngle (k + 1)) (gridHeight j))
    (h₁₁ : uniformGridError n F G j < cubicCoordinateTest n A B u (gridAngle (k + 1)) (gridHeight (j + 1))) :
    ∀ θ ∈ Set.Icc (gridAngle k) (gridAngle (k + 1)),
      ∀ h ∈ Set.Icc (gridHeight j) (gridHeight (j + 1)), 0 < cubicCoordinateTest n A B u θ h := by
  have hθ : gridAngle k ≤ gridAngle (k + 1) := by
    have H := gridAngle_width k
    linarith [Real.pi_pos]
  have hh : gridHeight j ≤ gridHeight (j + 1) := by
    have H := gridHeight_width j
    linarith
  exact cubicCoordinate_positive_of_strict_vertices n A B u F G
    (gridCellRadius j) (gridCellDistance j) (gridAngle k) (gridAngle (k + 1))
    (gridHeight j) (gridHeight (j + 1)) (uniformGridError n F G j)
    hn hu hF hG (gridCellDistance_nonneg j) hθ hh (gridCell_height_bounds j)
    (uniformGridError_bounds_interpolation n F G k j
      ((norm_nonneg _).trans hF) ((norm_nonneg _).trans hG)) h₀₀ h₀₁ h₁₀ h₁₁
end EHP
