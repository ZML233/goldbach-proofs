import Conjectures.Erdos.P114.M1415
import Conjectures.Erdos.P114.M0753
import Conjectures.Erdos.P114.M1417
open Inclusion
open scoped ENNReal
namespace EHP
def quarticFBound (Z : ComplexDyadicInterval) (prec : ℕ) : ℚ :=
  dyadicUpperBound ((quarticABox Z prec).norm prec)
def quarticGBound (Z : ComplexDyadicInterval) (prec : ℕ) : ℚ :=
  dyadicUpperBound ((quarticBBox Z prec).norm prec)
def quarticNormBoundsCheck (Z : ComplexDyadicInterval) (prec : ℕ) : Bool :=
  hasFiniteUpperBound ((quarticABox Z prec).norm prec) &&
    hasFiniteUpperBound ((quarticBBox Z prec).norm prec)
def quarticGridCells (Z : ComplexDyadicInterval) (prec : ℕ) : Finset (Fin 256 × Fin 256) :=
  certifiedCubicGridCells 4 (quarticFBound Z prec) (quarticGBound Z prec)
    (quarticUnitBox Z prec)
    ((quarticUnitBox Z prec).mul (quarticABox Z prec))
    ((quarticUnitBox Z prec).mul (quarticBBox Z prec))
    (quarticABox Z prec).conjugate
theorem quarticNormBounds_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) (hcheck : quarticNormBoundsCheck Z prec = true) :
    ‖-1 - ζ ^ 2 / 3‖ ≤ (quarticFBound Z prec : ℝ) ∧
      ‖2 * ζ / 3 - 2 * ζ ^ 3 / 27‖ ≤ (quarticGBound Z prec : ℝ) := by
  simp only [quarticNormBoundsCheck, Bool.and_eq_true] at hcheck
  exact ⟨dyadicUpperBound_correct _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticABox_correct Z prec ζ hζ) prec) hcheck.1,
    dyadicUpperBound_correct _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticBBox_correct Z prec ζ hζ) prec) hcheck.2⟩
theorem quarticGridCells_deficit_bound (Z : ComplexDyadicInterval) (prec : ℕ)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0)
    (hcheck : quarticNormBoundsCheck Z prec = true) :
    ((quarticGridCells Z prec).card : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ENNReal.ofReal (affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ))) := by
  obtain ⟨hm, hd, hc⟩ := quarticCentered_normalization ζ
  obtain ⟨hA, hB⟩ := quarticCentered_coefficients ζ
  have hu := (quartic_unit_inverse ζ hζ0).1
  obtain ⟨hF, hG⟩ := quarticNormBounds_correct Z prec ζ hζ hcheck
  obtain ⟨hE, hJ, hC, hZ⟩ := quartic_coefficient_boxes_correct Z prec ζ hζ hζ0
  have H := certifiedCubicGrid_affineDeficit_bound (quarticCentered ζ) hm
    (by rw [hd]) hc w₀ (ζ / (‖ζ‖ : ℂ)) hu
    (quarticFBound Z prec) (quarticGBound Z prec)
    (quarticUnitBox Z prec) ((quarticUnitBox Z prec).mul (quarticABox Z prec))
    ((quarticUnitBox Z prec).mul (quarticBBox Z prec)) (quarticABox Z prec).conjugate
  simp only [hd, Nat.reduceSub, hA, hB] at H
  exact H hF hG hE hJ hC hZ
def quarticGammaBox (Z : ComplexDyadicInterval) (prec : ℕ) : Interval Dyadic :=
  sqrtDyadicInterval (sqrtDyadicInterval
    ((IntervalDyadicReal.rat (3 / 8) prec).mul
      (positiveInverseInterval (Z.norm prec) prec)) prec) prec
theorem quarticGammaBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) :
    Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∈ quarticGammaBox Z prec := by
  have H := sqrtDyadicInterval_correct _ prec _ (sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.ratCast_mem (3 / 8) prec)
      (positiveInverseInterval_correct _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))))
  have he : (3 : ℝ) / (8 * ‖ζ‖) = (3 / 8 : ℝ) * ‖ζ‖⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at H
  simpa only [he, quarticGammaBox] using H
end EHP
