import Conjectures.Erdos.P114.M1408
import Conjectures.Erdos.P114.M1401
open Inclusion
namespace EHP
def quarticABox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  ((ComplexDyadicInterval.real (IntervalDyadicReal.rat 1 prec)).add
    ((Z.mul Z).scale (IntervalDyadicReal.rat (1 / 3) prec))).neg
def quarticBBox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  (Z.scale (IntervalDyadicReal.rat (2 / 3) prec)).sub
    (((Z.mul Z).mul Z).scale (IntervalDyadicReal.rat (2 / 27) prec))
def quarticUnitBox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  Z.conjugate.scale (positiveInverseInterval (Z.norm prec) prec)
theorem quarticABox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticABox Z prec).Contains (-1 - ζ ^ 2 / 3) := by
  have H := ComplexDyadicInterval.neg_correct _ _
    (ComplexDyadicInterval.add_correct _ _ _ _
      (ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.ratCast_mem 1 prec))
      (ComplexDyadicInterval.scale_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ)
        (IntervalDyadicReal.ratCast_mem (1 / 3) prec)))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem quarticBBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticBBox Z prec).Contains (2 * ζ / 3 - 2 * ζ ^ 3 / 27) := by
  have H := ComplexDyadicInterval.sub_correct _ _ _ _
    (ComplexDyadicInterval.scale_correct _ _ _ _ hζ
      (IntervalDyadicReal.ratCast_mem (2 / 3) prec))
    (ComplexDyadicInterval.scale_correct _ _ _ _
      (ComplexDyadicInterval.mul_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ) hζ)
      (IntervalDyadicReal.ratCast_mem (2 / 27) prec))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem quarticUnitBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticUnitBox Z prec).Contains ((‖ζ‖⁻¹ : ℝ) * star ζ) := by
  exact ComplexDyadicInterval.scale_correct _ _ _ _
    (ComplexDyadicInterval.conjugate_correct Z ζ hζ)
    (positiveInverseInterval_correct _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))
theorem quartic_unit_inverse (ζ : ℂ) (hζ : ζ ≠ 0) :
    ‖ζ / (‖ζ‖ : ℂ)‖ = 1 ∧
      (ζ / (‖ζ‖ : ℂ))⁻¹ = (‖ζ‖⁻¹ : ℝ) * star ζ := by
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  constructor
  · simp [Complex.norm_real, hn]
  · have H : ζ / (‖ζ‖ : ℂ) * ((‖ζ‖⁻¹ : ℝ) * star ζ) = 1 := by
      rw [Complex.ofReal_inv, div_eq_mul_inv]
      calc
        ζ * (‖ζ‖ : ℂ)⁻¹ * ((‖ζ‖ : ℂ)⁻¹ * star ζ) =
            (ζ * star ζ) / (‖ζ‖ : ℂ) ^ 2 := by ring
        _ = 1 := by
          rw [Complex.star_def, Complex.mul_conj']
          exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hn))
    exact inv_eq_of_mul_eq_one_right H
theorem quartic_coefficient_boxes_correct (Z : ComplexDyadicInterval) (prec : ℕ)
    (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    (quarticUnitBox Z prec).Contains u⁻¹ ∧
    ((quarticUnitBox Z prec).mul (quarticABox Z prec)).Contains (u⁻¹ * A) ∧
    ((quarticUnitBox Z prec).mul (quarticBBox Z prec)).Contains (u⁻¹ * B) ∧
    (quarticABox Z prec).conjugate.Contains (star A) := by
  dsimp only
  have hA := quarticABox_correct Z prec ζ hζ
  have hB := quarticBBox_correct Z prec ζ hζ
  have hE := quarticUnitBox_correct Z prec ζ hζ
  rw [← (quartic_unit_inverse ζ hζ0).2] at hE
  exact ⟨hE, ComplexDyadicInterval.mul_correct _ _ _ _ hE hA,
    ComplexDyadicInterval.mul_correct _ _ _ _ hE hB,
    ComplexDyadicInterval.conjugate_correct _ _ hA⟩
end EHP
