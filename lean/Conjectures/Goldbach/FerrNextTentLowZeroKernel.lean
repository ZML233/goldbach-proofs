import Mathlib

theorem Conjectures.Goldbach.FerrNextTentLowZeroKernel : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let K := fun z : ℂ => (Complex.exp (z * (Real.log (N:ℝ) : ℂ)) - Complex.exp (z * (Real.log ((N:ℝ)/2) : ℂ))) / (z * (z+1))
    ∀ z : ℂ, 0 < z.re → z.re < 1 → ‖K z‖ ≤ Real.log 2 * Real.exp (z.re * Real.log (N:ℝ)) / ‖z+1‖) := by
  intro N _ h4 hEven K z hz0 hz1
  dsimp only [K]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hchord : ∀ w : ℂ, 0 ≤ w.re → ‖1 - Complex.exp (-w)‖ ≤ ‖w‖ := by
    intro w hw
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun u : ℝ => Complex.exp (u • (-w)))
          (Complex.exp (t • (-w)) * (-w)) (Set.Icc (0 : ℝ) 1) t := by
      intro t _
      have hf : HasDerivAt (fun u : ℝ => u • (-w)) (-w) t := by
        simpa using (hasDerivAt_id t).smul_const (-w)
      exact hf.cexp.hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖Complex.exp (t • (-w)) * (-w)‖ ≤ ‖w‖ := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have hre : (t • (-w)).re ≤ 0 := by
        rw [Complex.real_smul, Complex.re_ofReal_mul]
        have hw' : (-w).re = -w.re := by simp
        rw [hw']
        nlinarith
      have hexp : ‖Complex.exp (t • (-w))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        exact Real.exp_le_one_iff.mpr hre
      calc ‖Complex.exp (t • (-w)) * (-w)‖
          = ‖Complex.exp (t • (-w))‖ * ‖-w‖ := norm_mul _ _
        _ = ‖Complex.exp (t • (-w))‖ * ‖w‖ := by rw [norm_neg]
        _ ≤ 1 * ‖w‖ := by gcongr
        _ = ‖w‖ := one_mul _
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
    rw [show (1 : ℂ) - Complex.exp (-w) = -(Complex.exp (1 • (-w)) - Complex.exp ((0 : ℝ) • (-w))) by
      simp [neg_sub]]
    rw [norm_neg]
    simpa using h
  have hNne : (N : ℝ) ≠ 0 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4
    linarith
  have hlog : Real.log ((N : ℝ) / 2) = Real.log (N : ℝ) - Real.log 2 :=
    Real.log_div hNne (by norm_num)
  have hnum : Complex.exp (z * (Real.log (N : ℝ) : ℂ)) -
        Complex.exp (z * (Real.log ((N : ℝ) / 2) : ℂ))
      = Complex.exp (z * (Real.log (N : ℝ) : ℂ)) *
        (1 - Complex.exp (-(z * (Real.log 2 : ℂ)))) := by
    rw [hlog]
    have harg : z * ((Real.log (N : ℝ) - Real.log 2 : ℝ) : ℂ)
        = z * (Real.log (N : ℝ) : ℂ) + -(z * (Real.log 2 : ℂ)) := by
      push_cast
      ring
    rw [harg, Complex.exp_add]
    ring
  have hnorm_num : ‖Complex.exp (z * (Real.log (N : ℝ) : ℂ)) -
        Complex.exp (z * (Real.log ((N : ℝ) / 2) : ℂ))‖
      ≤ Real.exp (z.re * Real.log (N : ℝ)) * (‖z‖ * Real.log 2) := by
    rw [hnum, norm_mul]
    have hA : ‖Complex.exp (z * (Real.log (N : ℝ) : ℂ))‖
        = Real.exp (z.re * Real.log (N : ℝ)) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hB : ‖1 - Complex.exp (-(z * (Real.log 2 : ℂ)))‖ ≤ ‖z‖ * Real.log 2 := by
      have hre : (z * (Real.log 2 : ℂ)).re = z.re * Real.log 2 := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hch := hchord (z * (Real.log 2 : ℂ)) (by
        rw [hre]
        exact mul_nonneg hz0.le hlog2.le)
      have hnormB : ‖z * (Real.log 2 : ℂ)‖ = ‖z‖ * Real.log 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog2]
      rwa [hnormB] at hch
    rw [hA]
    exact mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
  have hzpos : 0 < ‖z‖ := by
    refine norm_pos_iff.mpr ?_
    intro hz
    rw [hz] at hz0
    simp at hz0
  have hz1pos : 0 < ‖z + 1‖ := by
    refine norm_pos_iff.mpr ?_
    intro hz
    have hre : (z + 1).re = z.re + 1 := by simp
    rw [hz] at hre
    simp at hre
    linarith
  rw [norm_div, norm_mul]
  calc ‖Complex.exp (z * (Real.log (N : ℝ) : ℂ)) -
          Complex.exp (z * (Real.log ((N : ℝ) / 2) : ℂ))‖ / (‖z‖ * ‖z + 1‖)
      ≤ (Real.exp (z.re * Real.log (N : ℝ)) * (‖z‖ * Real.log 2)) / (‖z‖ * ‖z + 1‖) := by
        gcongr
    _ = Real.log 2 * Real.exp (z.re * Real.log (N : ℝ)) / ‖z + 1‖ := by
        field_simp [ne_of_gt hzpos, ne_of_gt hz1pos]
