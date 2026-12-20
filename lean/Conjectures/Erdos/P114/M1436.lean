import Conjectures.Erdos.P114.M1431
import Conjectures.Erdos.P114.M1424
import Conjectures.Erdos.P114.M1423
open Inclusion MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
def quarticRectangleCheck (T : ℕ → Interval Dyadic × Interval Dyadic)
    (a : QuarticInput) (r : GridRectangle) : Bool :=
  witnessRectangleCheck T 4 r.k₀ r.k₁ r.j₀ r.j₁ a.F a.G a.E a.J a.C a.Z
theorem quarticAdaptive_area_bound (T : ℕ → Interval Dyadic × Interval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : quarticInputCheck Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, quarticRectangleCheck T a r = true)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ENNReal.ofReal (affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ))) := by
  obtain ⟨hE, hJ, hC, hZ, hF, hG, _, _⟩ := quarticInputCheck_sound Z prec a ha ζ hζ hζ0
  have hu := (quartic_unit_inverse ζ hζ0).1
  have H := gridRectangles_area_le_region I
    (fun θ h => 0 < cubicCoordinateTest 4 (-1 - ζ ^ 2 / 3)
      (2 * ζ / 3 - 2 * ζ ^ 3 / 27) (ζ / (‖ζ‖ : ℂ)) θ h) hvalid hsep
    (fun r hr => witnessRectangleCheck_sound T hT 4 r.k₀ r.k₁ r.j₀ r.j₁ (by norm_num)
      (hvalid r hr).1.le (hvalid r hr).2.2.1.le _ _ _ hu a.F a.G a.E a.J a.C a.Z
      hF hG hE hJ hC hZ (hcheck r hr))
  obtain ⟨hm, hd, hc⟩ := quarticCentered_normalization ζ
  obtain ⟨hA, hB⟩ := quarticCentered_coefficients ζ
  have H' := cubic_line_area_bound (quarticCentered ζ) hm (by rw [hd]) hc w₀ _ hu
  have heq (θ h : ℝ) : cubicLineTest (quarticCentered ζ) (ζ / (‖ζ‖ : ℂ)) θ h =
      cubicCoordinateTest 4 (-1 - ζ ^ 2 / 3) (2 * ζ / 3 - 2 * ζ ^ 3 / 27)
        (ζ / (‖ζ‖ : ℂ)) θ h := by
    dsimp only [cubicLineTest, cubicCoordinateTest]
    rw [hd]
    norm_num only [Nat.reduceSub]
    rw [hA, hB]
  simp_rw [heq] at H'
  exact H.trans H'
theorem quarticAdaptive_sound (T : ℕ → Interval Dyadic × Interval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : quarticInputCheck Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, quarticRectangleCheck T a r = true)
    (harea : (29 / 20 : ℚ) < a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ)) := by
  obtain ⟨_, _, _, _, _, _, hgamma, hg0⟩ := quarticInputCheck_sound Z prec a ha ζ hζ hζ0
  obtain ⟨hm, hd, _⟩ := quarticCentered_normalization ζ
  have hδ := affineLineDeficit_nonneg (quarticCentered ζ) hm
    (by rw [hd]; norm_num) w₀ _ (quartic_unit_inverse ζ hζ0).1
  have H := quarticAdaptive_area_bound T hT Z prec a ha I hvalid hsep hcheck ζ w₀ hζ hζ0
  have hreal := ENNReal.toReal_mono (by simp) H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * Real.pi / 32768)] at hreal
  have hq : (29 / 20 : ℝ) < (a.gamma : ℝ) * (3 * (333 / 106) / 32768) *
      (∑ r ∈ I, r.areaUnits : ℕ) := by
    have H' : (((29 / 20 : ℚ) : ℝ)) <
        ((a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits : ℚ) : ℝ) :=
      Rat.cast_lt.mpr harea
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using H'
  have hpi : (333 / 106 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hsmall : (3 * (333 / 106) / 32768 : ℝ) * (∑ r ∈ I, r.areaUnits : ℕ) ≤
      affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ)) := by
    calc
      _ ≤ (3 * Real.pi / 32768) * (∑ r ∈ I, r.areaUnits : ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by simpa only [mul_comm] using hreal
  calc
    (29 / 20 : ℝ) < (a.gamma : ℝ) *
        ((3 * (333 / 106) / 32768) * (∑ r ∈ I, r.areaUnits : ℕ)) := by
          simpa only [mul_assoc] using hq
    _ ≤ (a.gamma : ℝ) * affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ)) :=
      mul_le_mul_of_nonneg_left hsmall hg0
    _ ≤ _ := mul_le_mul_of_nonneg_right hgamma hδ
end EHP
