import Conjectures.Erdos.P114.M1027
import Conjectures.Erdos.P114.M1425
open Inclusion
namespace EHP
def complexBoxEnclosureCheck (I J : ComplexDyadicInterval) : Bool :=
  intervalEnclosureCheck I.re J.re && intervalEnclosureCheck I.im J.im
theorem complexBoxEnclosureCheck_sound (I J : ComplexDyadicInterval)
    (hcheck : complexBoxEnclosureCheck I J = true) (z : ℂ) (hz : I.Contains z) : J.Contains z := by
  simp only [complexBoxEnclosureCheck, Bool.and_eq_true] at hcheck
  exact ⟨intervalEnclosureCheck_sound I.re J.re hcheck.1 z.re hz.1,
    intervalEnclosureCheck_sound I.im J.im hcheck.2 z.im hz.2⟩
structure QuarticInput where
  E : ComplexDyadicInterval
  J : ComplexDyadicInterval
  C : ComplexDyadicInterval
  Z : ComplexDyadicInterval
  F : ℚ
  G : ℚ
  gamma : ℚ
def intervalLeCheck (I J : Interval Dyadic) : Bool := (I.le J).isTrue
theorem intervalLeCheck_sound (I J : Interval Dyadic) (x y : ℝ)
    (hx : x ∈ I) (hy : y ∈ J) (hc : intervalLeCheck I J = true) : x ≤ y :=
  true_of_mem_intervalBool_eq_true (IntervalDyadicReal.le_mem hx hy)
    (IntervalBool.eq_true_of_isTrue_eq_true hc)
def quarticInputCheck (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput) : Bool :=
  complexBoxEnclosureCheck (quarticUnitBox Z prec) a.E &&
  complexBoxEnclosureCheck ((quarticUnitBox Z prec).mul (quarticABox Z prec)) a.J &&
  complexBoxEnclosureCheck ((quarticUnitBox Z prec).mul (quarticBBox Z prec)) a.C &&
  complexBoxEnclosureCheck (quarticABox Z prec).conjugate a.Z &&
  intervalLeCheck ((quarticABox Z prec).norm prec) (IntervalDyadicReal.rat a.F prec) &&
  intervalLeCheck ((quarticBBox Z prec).norm prec) (IntervalDyadicReal.rat a.G prec) &&
  intervalLeCheck (IntervalDyadicReal.rat a.gamma prec) (quarticGammaBox Z prec) &&
  decide (0 ≤ a.gamma)
theorem quarticInputCheck_sound (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (hcheck : quarticInputCheck Z prec a = true) (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    a.E.Contains u⁻¹ ∧ a.J.Contains (u⁻¹ * A) ∧ a.C.Contains (u⁻¹ * B) ∧
      a.Z.Contains (star A) ∧ ‖A‖ ≤ (a.F : ℝ) ∧ ‖B‖ ≤ (a.G : ℝ) ∧
      (a.gamma : ℝ) ≤ Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∧ 0 ≤ (a.gamma : ℝ) := by
  dsimp only
  simp only [quarticInputCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hE, hJ⟩, hC⟩, hZ⟩, hF⟩, hG⟩, hgamma⟩, hpos⟩
  obtain ⟨hE', hJ', hC', hZ'⟩ := quartic_coefficient_boxes_correct Z prec ζ hζ hζ0
  exact ⟨complexBoxEnclosureCheck_sound _ _ hE _ hE',
    complexBoxEnclosureCheck_sound _ _ hJ _ hJ',
    complexBoxEnclosureCheck_sound _ _ hC _ hC',
    complexBoxEnclosureCheck_sound _ _ hZ _ hZ',
    intervalLeCheck_sound _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticABox_correct Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.F prec) hF,
    intervalLeCheck_sound _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticBBox_correct Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.G prec) hG,
    intervalLeCheck_sound _ _ _ _ (IntervalDyadicReal.ratCast_mem a.gamma prec)
      (quarticGammaBox_correct Z prec ζ hζ) hgamma,
    Rat.cast_nonneg.mpr hpos⟩
end EHP
