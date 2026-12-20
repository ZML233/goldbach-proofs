import Conjectures.Erdos.P114.M0345
import Conjectures.Erdos.P114.M0304
noncomputable section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal ComplexConjugate
namespace EHP
theorem length_le_of_crofton_count_bound (S : Set ℂ) (N R : ℝ)
    (hN : 0 ≤ N) (hR : 0 ≤ R) (hS : S ⊆ closedBall 0 R)
    (hcount : ∀ θ h, curveIntersectionCount S θ h ≤ ENNReal.ofReal N)
    (hcrofton : (∫⁻ θ in Icc (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, curveIntersectionCount S θ h) = 2 * μH[1] S) :
    μH[1] S ≤ ENNReal.ofReal (Real.pi * N * R) := by
  have hinner (θ : ℝ) : (∫⁻ h : ℝ, curveIntersectionCount S θ h) ≤
      ENNReal.ofReal N * ENNReal.ofReal (2 * R) := by
    have hsupport := projection_count_support_closedBall S 0 R θ hS
    rw [← setLIntegral_eq_of_support_subset hsupport]
    calc
      (∫⁻ h in Icc (normalProjection θ 0 - R) (normalProjection θ 0 + R),
          curveIntersectionCount S θ h) ≤
          ∫⁻ _h in Icc (normalProjection θ 0 - R) (normalProjection θ 0 + R),
            ENNReal.ofReal N := lintegral_mono (hcount θ)
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc]
        congr 2
        ring
  have H := setLIntegral_mono' (μ := volume) (s := Icc (0 : ℝ) Real.pi)
    measurableSet_Icc (fun θ _ => hinner θ)
  rw [hcrofton, setLIntegral_const, Real.volume_Icc, sub_zero] at H
  have he : ENNReal.ofReal N * ENNReal.ofReal (2 * R) * ENNReal.ofReal Real.pi =
      2 * ENNReal.ofReal (Real.pi * N * R) := by
    rw [← ENNReal.ofReal_mul hN, ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [he] at H
  have H' := mul_le_mul_of_nonneg_left H (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'
theorem circleThroughZero_disk_length_le (a : ℂ) (ha : ‖a‖ = 1)
    (t : ℝ) (ht : t ≠ 0) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (circleThroughZero a t ∩ closedBall 0 R) ≤ ENNReal.ofReal (2 * Real.pi * R) := by
  have he : circleThroughZero a t ∩ closedBall (0 : ℂ) R =
      clippedCircleInverse X a t R := by
    ext z
    simp only [mem_inter_iff, mem_closedBall, dist_zero_right,
      clippedCircleInverse, mem_ofPred_eq, eval_X]
  rw [he, show 2 * Real.pi * R = Real.pi * 2 * R by ring]
  apply length_le_of_crofton_count_bound _ 2 R (by norm_num) hR
  · intro z hz
    simpa only [mem_closedBall, dist_zero_right, eval_X] using hz.2
  · intro θ h
    simpa only [natDegree_X, Nat.cast_one, mul_one, ENNReal.ofReal_ofNat] using
      clippedCircle_count_le X monic_X (by simp) a t R θ h ht hR
  · exact clippedCircle_crofton X (by simp) a ha t R ht
theorem circleThroughZero_measure_growth (a : ℂ) (ha : ‖a‖ = 1)
    (t : ℝ) (ht : t ≠ 0) (R : ℝ) (hR : 0 < R) :
    ((μH[1] : Measure ℂ).restrict (circleThroughZero a t)) (closedBall 0 R) ≤
      ENNReal.ofReal ((2 * Real.pi) * R) := by
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm]
  exact circleThroughZero_disk_length_le a ha t ht R hR.le
theorem inverse_circleThroughZero_eq_lemniscate (p : ℂ[X]) (a : ℂ) (ha : ‖a‖ = 1)
    (t : ℝ) (ht : t ≠ 0) :
    p.eval ⁻¹' circleThroughZero a t = lemniscate (C (t : ℂ) * p - C (Complex.I * conj a)) := by
  ext z
  simp only [mem_preimage, mem_lemniscate, eval_sub, eval_mul, eval_C]
  exact circleThroughZero_norm_equivalence a (p.eval z) ha t ht
theorem isCompact_circleThroughZero (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) :
    IsCompact (circleThroughZero a t) := by
  have he := inverse_circleThroughZero_eq_lemniscate X a ha t ht
  simp only [eval_X] at he
  change circleThroughZero a t = _ at he
  rw [he]
  apply isCompact_lemniscate
  simp only [natDegree_sub_C, natDegree_C_mul (Complex.ofReal_ne_zero.mpr ht), natDegree_X]
  norm_num
theorem circleThroughZero_length_lt_top (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) :
    μH[1] (circleThroughZero a t) < ⊤ := by
  have he := inverse_circleThroughZero_eq_lemniscate X a ha t ht
  simp only [eval_X] at he
  change circleThroughZero a t = _ at he
  rw [he]
  apply length_lt_top
  simp only [natDegree_sub_C, natDegree_C_mul (Complex.ofReal_ne_zero.mpr ht), natDegree_X]
  norm_num
end EHP
