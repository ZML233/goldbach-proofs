import Conjectures.Erdos.P114.M0232
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
def sineRootIntegral : ℝ := ∫ t in (0 : ℝ)..Real.pi, Real.sqrt (Real.sin t)
theorem integral_sqrt_sin_full_period :
    (∫ t in (0 : ℝ)..2*Real.pi, Real.sqrt (Real.sin t)) = sineRootIntegral := by
  have hc : Continuous (fun t : ℝ => Real.sqrt (Real.sin t)) := by fun_prop
  have hn : (∫ t in Real.pi..2*Real.pi, Real.sqrt (Real.sin t)) = 0 := by
    have hs : (∫ t in (0 : ℝ)..Real.pi, Real.sqrt (Real.sin (t+Real.pi))) =
        ∫ t in Real.pi..2*Real.pi, Real.sqrt (Real.sin t) := by
      rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => Real.sqrt (Real.sin t)) Real.pi]
      congr 1 <;> ring
    rw [← hs]
    calc
      _ = ∫ _t in (0 : ℝ)..Real.pi, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le Real.pi_pos.le] at ht
        change Real.sqrt (Real.sin (t + Real.pi)) = 0
        rw [Real.sin_add_pi]
        exact Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc ht))
      _ = 0 := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) Real.pi) (hc.intervalIntegrable Real.pi (2*Real.pi)),
    hn, add_zero]
  rfl
theorem integral_sqrt_sin_double_shift (φ : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sqrt (Real.sin (2*θ-φ))) =
      sineRootIntegral / 2 := by
  have hper : Function.Periodic (fun t : ℝ => Real.sqrt (Real.sin t)) (2*Real.pi) := by
    intro t
    simp [Real.sin_add_two_pi]
  rw [intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => Real.sqrt (Real.sin (t-φ))) (by norm_num : (2:ℝ)≠0)]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => Real.sqrt (Real.sin t)) φ]
  have he := hper.intervalIntegral_add_eq (-φ) 0
  simp only [zero_add] at he
  have he' : (∫ t in (0:ℝ)-φ..2*Real.pi-φ, Real.sqrt (Real.sin t)) =
      sineRootIntegral := by
    convert he.trans integral_sqrt_sin_full_period using 1; congr 1 <;> ring
  simp only [mul_zero, smul_eq_mul]
  rw [he']
  ring
theorem integral_sqrt_sin_product (c φ : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sqrt (c * Real.sin (2*θ-φ))) =
      Real.sqrt |c| * sineRootIntegral / 2 := by
  by_cases hc : 0 ≤ c
  · simp_rw [Real.sqrt_mul hc]
    rw [intervalIntegral.integral_const_mul, integral_sqrt_sin_double_shift,
      abs_of_nonneg hc]
    ring
  · have he (θ : ℝ) : c * Real.sin (2*θ-φ) =
        |c| * Real.sin (2*θ-(φ+Real.pi)) := by
      rw [abs_of_neg (lt_of_not_ge hc)]
      rw [show 2*θ-(φ+Real.pi) = (2*θ-φ)-Real.pi by ring, Real.sin_sub_pi]
      ring
    simp_rw [he, Real.sqrt_mul (abs_nonneg c)]
    rw [intervalIntegral.integral_const_mul, integral_sqrt_sin_double_shift]
    ring
theorem lintegral_sqrt_sin_product (c φ : ℝ) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi,
      ENNReal.ofReal (4 * Real.sqrt (c * Real.sin (2*θ-φ)))) =
      ENNReal.ofReal (2 * sineRootIntegral * Real.sqrt |c|) := by
  have hc : Continuous (fun θ : ℝ => 4 * Real.sqrt (c * Real.sin (2*θ-φ))) := by fun_prop
  have hi := hc.continuousOn.integrableOn_Icc
    (a := (0:ℝ)) (b := Real.pi) (μ := volume)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => by positivity)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_const_mul, integral_sqrt_sin_product]
  congr 1
  ring
theorem integral_sqrt_abs_sin_symmetric :
    (∫ φ in -(Real.pi/2)..Real.pi/2, Real.sqrt |Real.sin φ|) = sineRootIntegral := by
  have hper : Function.Periodic (fun t : ℝ => Real.sqrt |Real.sin t|) Real.pi := by
    intro t
    simp [Real.sin_add_pi]
  have he := hper.intervalIntegral_add_eq (-(Real.pi/2)) 0
  have hb : -(Real.pi/2)+Real.pi = Real.pi/2 := by ring
  rw [hb, zero_add] at he
  rw [he]
  unfold sineRootIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le Real.pi_pos.le] at ht
  change Real.sqrt |Real.sin t| = Real.sqrt (Real.sin t)
  rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ht)]
theorem sineRootIntegral_nonneg : 0 ≤ sineRootIntegral := by
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  intro t ht
  exact Real.sqrt_nonneg _
end EHP
