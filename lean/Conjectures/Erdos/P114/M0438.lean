import Conjectures.Erdos.P114.M0425
import Conjectures.Erdos.P114.M0120
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
noncomputable section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem normalProjection_real_mul (θ r : ℝ) (z : ℂ) :
    normalProjection θ ((r : ℂ) * z) = r * normalProjection θ z := by
  unfold normalProjection
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * ((r : ℂ) * z) =
    (r : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * z) from by ring]
  simp
theorem curveIntersectionCount_preimage_real_mul (S : Set ℂ) (r : ℝ) (hr : r ≠ 0) (θ h : ℝ) :
    curveIntersectionCount ((fun z : ℂ => (r : ℂ) * z) ⁻¹' S) θ h =
      curveIntersectionCount S θ (r * h) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heq : {z : ℂ | z ∈ S ∧ normalProjection θ z = r * h} =
      (fun z : ℂ => (r : ℂ) * z) ''
        {z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h} := by
    ext z
    constructor
    · rintro ⟨hz, hh⟩
      refine ⟨(r⁻¹ : ℝ) * z, ⟨by simpa [Complex.ofReal_inv, ← mul_assoc, hrc] using hz, ?_⟩, ?_⟩
      · rw [normalProjection_real_mul, hh, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      · simp [Complex.ofReal_inv, hrc]
    · rintro ⟨w, ⟨hw, hh⟩, rfl⟩
      exact ⟨hw, by rw [normalProjection_real_mul, hh]⟩
  unfold curveIntersectionCount
  change (({z : ℂ | (r : ℂ) * z ∈ S ∧ normalProjection θ z = h}).encard : ℝ≥0∞) = _
  rw [heq, (mul_right_injective₀ hrc).encard_image]
theorem lintegral_comp_positive_mul (f : ℝ → ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
    (∫⁻ x : ℝ, f (r * x)) = ENNReal.ofReal r⁻¹ * ∫⁻ x : ℝ, f x := by
  have H := (Homeomorph.mulLeft₀ r hr.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) f
  change (∫⁻ x, f x ∂Measure.map (fun x : ℝ => r * x) volume) =
    ∫⁻ x : ℝ, f (r * x) at H
  rw [Real.map_volume_mul_left hr.ne', lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr hr)] at H
  exact H.symm
theorem missing_intersections_positive_scale (S : Set ℂ) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => (r : ℂ) * z) ⁻¹' S) θ h) =
    ENNReal.ofReal r⁻¹ * ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  simp only [curveIntersectionCount_preimage_real_mul S r hr.ne']
  calc
    _ = ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal r⁻¹ *
        ∫⁻ h : ℝ, (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
      apply lintegral_congr
      intro θ
      exact lintegral_comp_positive_mul
        (fun h : ℝ => (n : ℝ≥0∞) - curveIntersectionCount S θ h) r hr
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
theorem missing_intersections_translate (S : Set ℂ) (n : ℕ) (b : ℂ) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => z + b) ⁻¹' S) θ h) =
    ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  apply lintegral_congr
  intro θ
  simp only [curveIntersectionCount_preimage_translate]
  exact lintegral_add_right_eq_self (μ := volume)
    (fun h : ℝ => (n : ℝ≥0∞) - curveIntersectionCount S θ h) (normalProjection θ b)
theorem missing_intersections_affine (S : Set ℂ) (n : ℕ) (a b : ℂ) (ha : a ≠ 0) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (n : ℝ≥0∞) -
      curveIntersectionCount ((fun z : ℂ => a * z + b) ⁻¹' S) θ h) =
    ENNReal.ofReal ‖a‖⁻¹ * ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (n : ℝ≥0∞) - curveIntersectionCount S θ h := by
  let T := (fun z : ℂ => z + b) ⁻¹' S
  let U := (fun z : ℂ => (‖a‖ : ℂ) * z) ⁻¹' T
  have heq : (fun z : ℂ => a * z + b) ⁻¹' S =
      (fun z : ℂ => Complex.exp ((a.arg : ℂ) * Complex.I) * z) ⁻¹' U := by
    ext z
    simp only [Set.mem_preimage, U, T, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  rw [heq, missing_intersections_rotation, missing_intersections_positive_scale _ _ _ (norm_pos_iff.mpr ha),
    missing_intersections_translate]
end EHP
