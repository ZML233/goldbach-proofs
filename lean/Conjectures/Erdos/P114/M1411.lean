import Conjectures.Erdos.P114.M1402
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
open Inclusion
namespace EHP
def rationalGridHeight (j : ℕ) : ℚ := -3 + 3 * (j : ℚ) / 128
def rationalGridRadius (j : ℕ) : ℚ :=
  max |rationalGridHeight j| |rationalGridHeight (j + 1)|
def rationalGridDistance (j : ℕ) : ℚ :=
  max 0 (max (rationalGridHeight j) (-rationalGridHeight (j + 1)))
def rationalAngularError (n : ℕ) (F G r : ℚ) : ℚ :=
  (4 * (n : ℚ) - 6) ^ 2 * (G ^ 2 + 4 * F ^ 3 / 27) +
  2 * (2 * (n : ℚ) - 1) ^ 2 * F * G * r +
  (8 + 8 / 3 * ((n : ℚ) - 2) ^ 2) * F ^ 2 * r ^ 2 +
  (4 * (n : ℚ) - 6) ^ 2 * G * r ^ 3 + 16 * F * r ^ 4
def rationalGridError (n : ℕ) (F G : ℚ) (j : ℕ) : ℚ :=
  (10 * rationalAngularError n F G (rationalGridRadius j) / 256 ^ 2 +
    max 0 (48 * F * rationalGridRadius j ^ 2 + 24 * G * rationalGridRadius j +
      2 * F ^ 2 - 120 * rationalGridDistance j ^ 4) * (3 / 128) ^ 2) / 8
theorem rationalGridHeight_cast (j : ℕ) : (rationalGridHeight j : ℝ) = gridHeight j := by
  norm_num [rationalGridHeight, gridHeight]
theorem rationalGridRadius_cast (j : ℕ) : (rationalGridRadius j : ℝ) = gridCellRadius j := by
  simp [rationalGridRadius, gridCellRadius, Rat.cast_max, rationalGridHeight_cast]
theorem rationalGridDistance_cast (j : ℕ) :
    (rationalGridDistance j : ℝ) = gridCellDistance j := by
  simp [rationalGridDistance, gridCellDistance, Rat.cast_max, rationalGridHeight_cast]
theorem rationalAngularError_cast (n : ℕ) (F G r : ℚ) :
    (rationalAngularError n F G r : ℝ) = cubicAngularError n F G r := by
  norm_num [rationalAngularError, cubicAngularError]
theorem rationalGridError_cast (n : ℕ) (F G : ℚ) (j : ℕ) :
    (rationalGridError n F G j : ℝ) = uniformGridError n F G j := by
  simp [rationalGridError, uniformGridError, Rat.cast_max,
    rationalAngularError_cast, rationalGridRadius_cast, rationalGridDistance_cast]
def gridHeightEnclosure (j : ℕ) : Interval Dyadic :=
  IntervalDyadicReal.rat (rationalGridHeight j) 60
def gridErrorEnclosure (n : ℕ) (F G : ℚ) (j : ℕ) : Interval Dyadic :=
  IntervalDyadicReal.rat (27 * rationalGridError n F G j) 60
theorem gridHeightEnclosure_correct (j : ℕ) : gridHeight j ∈ gridHeightEnclosure j := by
  rw [← rationalGridHeight_cast]
  exact IntervalDyadicReal.ratCast_mem _ _
theorem gridErrorEnclosure_correct (n : ℕ) (F G : ℚ) (j : ℕ) :
    27 * uniformGridError n F G j ∈ gridErrorEnclosure n F G j := by
  have H := IntervalDyadicReal.ratCast_mem (27 * rationalGridError n F G j) 60
  simpa only [gridErrorEnclosure, Rat.cast_mul, Rat.cast_ofNat, rationalGridError_cast] using H
end EHP
