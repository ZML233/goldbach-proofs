import Conjectures.Erdos.P114.M1411
import Conjectures.Erdos.P114.M1403
open Inclusion
namespace EHP
def gridRectangleRadius (j₀ j₁ : ℕ) : ℚ :=
  max |rationalGridHeight j₀| |rationalGridHeight j₁|
def gridRectangleDistance (j₀ j₁ : ℕ) : ℚ :=
  max 0 (max (rationalGridHeight j₀) (-rationalGridHeight j₁))
def gridRectangleError (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) : ℚ :=
  let r := gridRectangleRadius j₀ j₁
  let v := gridRectangleDistance j₀ j₁
  (10 * rationalAngularError n F G r * (((k₁ : ℚ) - k₀) / 256) ^ 2 +
    max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
      (rationalGridHeight j₁ - rationalGridHeight j₀) ^ 2) / 8
theorem gridRectangle_height_bounds (j₀ j₁ : ℕ) (h : ℝ)
    (hh : h ∈ Set.Icc (gridHeight j₀) (gridHeight j₁)) :
    (gridRectangleDistance j₀ j₁ : ℝ) ≤ |h| ∧ |h| ≤ (gridRectangleRadius j₀ j₁ : ℝ) := by
  simp only [gridRectangleDistance, gridRectangleRadius, Rat.cast_max, Rat.cast_zero,
    Rat.cast_abs, Rat.cast_neg, rationalGridHeight_cast]
  constructor
  · exact max_le (abs_nonneg _) (max_le (hh.1.trans (le_abs_self _))
      ((neg_le_neg hh.2).trans (neg_le_abs _)))
  · apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hh.1),
      hh.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
theorem gridRectangleError_bounds (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    let r : ℝ := gridRectangleRadius j₀ j₁
    let v : ℝ := gridRectangleDistance j₀ j₁
    (cubicAngularError n F G r * (gridAngle k₁ - gridAngle k₀) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
        (gridHeight j₁ - gridHeight j₀) ^ 2) / 8 ≤
      (gridRectangleError n k₀ k₁ j₀ j₁ F G : ℝ) := by
  dsimp only
  have hr : (0 : ℝ) ≤ gridRectangleRadius j₀ j₁ := by
    simp only [gridRectangleRadius, Rat.cast_max, Rat.cast_abs]
    exact (abs_nonneg _).trans (le_max_left _ _)
  have hA := cubicAngularError_nonneg n F G (gridRectangleRadius j₀ j₁)
    (Rat.cast_nonneg.mpr hF) (Rat.cast_nonneg.mpr hG) hr
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have H := mul_le_mul_of_nonneg_left hp
    (mul_nonneg hA (sq_nonneg (((k₁ : ℝ) - k₀) / 256)))
  have hw : gridAngle k₁ - gridAngle k₀ = (((k₁ : ℝ) - k₀) / 256) * Real.pi := by
    unfold gridAngle
    ring
  rw [hw]
  simp only [gridRectangleError, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_max, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_zero, rationalAngularError_cast, rationalGridHeight_cast]
  nlinarith
def gridRectangleCheck (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ)
    (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) : Bool :=
  let bound := IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  cubicGridVertexCheck n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  cubicGridVertexCheck n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound &&
  cubicGridVertexCheck n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  cubicGridVertexCheck n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound
theorem gridRectangleCheck_sound (n k₀ k₁ j₀ j₁ : ℕ) (hn : 4 ≤ n)
    (hk : k₀ ≤ k₁) (hj : j₀ ≤ j₁) (A B u : ℂ) (hu : ‖u‖ = 1)
    (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (hF : ‖A‖ ≤ (F : ℝ)) (hG : ‖B‖ ≤ (G : ℝ))
    (hE : E₀.Contains u⁻¹) (hJ : J₀.Contains (u⁻¹ * A))
    (hC : C₀.Contains (u⁻¹ * B)) (hZ : Z₀.Contains (star A))
    (hcheck : gridRectangleCheck n k₀ k₁ j₀ j₁ F G E₀ J₀ C₀ Z₀ = true) :
    ∀ θ ∈ Set.Icc (gridAngle k₀) (gridAngle k₁),
      ∀ h ∈ Set.Icc (gridHeight j₀) (gridHeight j₁), 0 < cubicCoordinateTest n A B u θ h := by
  let e : ℝ := gridRectangleError n k₀ k₁ j₀ j₁ F G
  have hm : 27 * e ∈ IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60 := by
    simpa only [e, Rat.cast_mul, Rat.cast_ofNat] using
      IntervalDyadicReal.ratCast_mem (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  have H (k j : ℕ) (ht : cubicGridVertexCheck n k E₀ J₀ C₀ Z₀ (gridHeightEnclosure j)
      (IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60) = true) :
      e < cubicCoordinateTest n A B u (gridAngle k) (gridHeight j) :=
    cubicGridVertexCheck_sound n k (by omega) A B u hu _ e _ _ _ _ _ _
      hE hJ hC hZ (gridHeightEnclosure_correct j) hm ht
  simp only [gridRectangleCheck, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨h₀₀, h₀₁⟩, h₁₀⟩, h₁₁⟩
  have hθ : gridAngle k₀ ≤ gridAngle k₁ := by
    unfold gridAngle
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) Real.pi_pos.le) (by norm_num)
  have hh : gridHeight j₀ ≤ gridHeight j₁ := by
    unfold gridHeight
    have H : (j₀ : ℝ) ≤ j₁ := by exact_mod_cast hj
    linarith
  have hv : (0 : ℝ) ≤ gridRectangleDistance j₀ j₁ := by
    simp only [gridRectangleDistance, Rat.cast_max, Rat.cast_zero]
    exact le_max_left _ _
  exact cubicCoordinate_positive_of_strict_vertices n A B u F G
    (gridRectangleRadius j₀ j₁) (gridRectangleDistance j₀ j₁)
    (gridAngle k₀) (gridAngle k₁) (gridHeight j₀) (gridHeight j₁) e
    hn hu hF hG hv hθ hh (gridRectangle_height_bounds j₀ j₁)
    (gridRectangleError_bounds n k₀ k₁ j₀ j₁ F G
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hF))
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hG)))
    (H _ _ h₀₀) (H _ _ h₀₁) (H _ _ h₁₀) (H _ _ h₁₁)
end EHP
