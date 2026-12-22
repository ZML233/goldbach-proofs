import Mathlib

open MeasureTheory Real

theorem Conjectures.Bsd.ClosureWaveComplexMellin : (
by classical exact ∀ {s : ℂ} (hs : 0 < s.re), 2 * ∫ z : ℂ, (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ) * (‖z‖ : ℂ) ^ (2 * (s - 1)) = (Real.pi : ℂ) * Complex.Gammaℂ s
) := by
  intro s hs
  have h1 := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => (Real.exp (-(2 * Real.pi) * r ^ 2) : ℂ) * (r : ℂ) ^ (2 * (s - 1)))
  rw [h1]
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hvol : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]
    simp
  rw [hdim, hvol]
  -- the radial integral as a Mellin transform
  set g : ℝ → ℂ := fun t => (Real.exp (-(2 * Real.pi) * t) : ℂ) with hg
  have hI : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 - 1) •
      ((Real.exp (-(2 * Real.pi) * y ^ 2) : ℂ) * (y : ℂ) ^ (2 * (s - 1))) =
      mellin (fun t => g (t ^ (2 : ℝ))) (2 * s) := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    rw [Set.mem_Ioi] at hy
    simp only [hg, Real.rpow_two, smul_eq_mul, Complex.real_smul]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    have e : (2 * s - 1) = 2 * (s - 1) + 1 := by ring
    rw [e, Complex.cpow_add _ _ hy0, Complex.cpow_one]
    ring_nf
  have hM : mellin g s = (1 / (2 * Real.pi) : ℂ) ^ s * Complex.Gamma s := by
    unfold mellin
    have := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (r := 2 * Real.pi) (by positivity)
    push_cast at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    simp only [hg, smul_eq_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  have h2s : 2 * s / ((2 : ℝ) : ℂ) = s := by push_cast; ring
  rw [hI, mellin_comp_rpow, h2s, hM]
  unfold Complex.Gammaℂ
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinv : (1 / (2 * Real.pi) : ℂ) ^ s = (2 * (Real.pi : ℂ)) ^ (-s) := by
    rw [Complex.cpow_neg, one_div, Complex.inv_cpow]
    have : ((2 * Real.pi : ℝ) : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hpos.le
    push_cast at this
    rw [this]
    exact Real.pi_pos.ne
  rw [hinv]
  simp only [nsmul_eq_mul, Complex.real_smul, abs_two]
  push_cast
  ring
