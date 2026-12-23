import Conjectures.TriangleLogSaving.Bi02.Defs

/-! Recovery of the Dirichlet coefficients on the vertical line of absolute convergence. -/

noncomputable section
namespace VariationBI
open MeasureTheory

private theorem rec_log_sep (k l : ℕ) (hl : 1 ≤ l) (hlk : l < k) :
    1 ≤ (k : ℝ) * (Real.log k - Real.log l) := by
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hlk' : (l : ℝ) + 1 ≤ k := by exact_mod_cast hlk
  have hk' : 0 < (k : ℝ) := by linarith
  have hlp : 0 < (l : ℝ) := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hlp hk')
  rw [Real.log_div hlp.ne' hk'.ne'] at h
  have hlk'' := (le_div_iff₀ hk').mp (le_sub_iff_add_le.mp h)
  nlinarith

private theorem rec_log_gap (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) :
    2 ≤ 4 * (n : ℝ) * |Real.log n - Real.log m| := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rcases lt_or_gt_of_ne hne with h | h
  · have hlog : Real.log (n+1 : ℕ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    have hs := rec_log_sep (n + 1) n hn (Nat.lt_succ_self _)
    push_cast at hlog hs
    have hstep : Real.log ((n : ℝ) + 1) - Real.log n ≤ |Real.log n - Real.log m| := by
      linarith [neg_le_abs (Real.log n - Real.log m)]
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (n : ℝ) + 1)
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (abs_nonneg (Real.log n - Real.log m))]
  · have hs := rec_log_sep n m hm h
    have hmul := mul_le_mul_of_nonneg_left (le_abs_self (Real.log n - Real.log m))
      (Nat.cast_nonneg (α := ℝ) n)
    nlinarith

/-- Uniform separation of two different integer frequencies on a logarithmic scale.
The length of the integration interval does not enter the bound. -/
theorem wave_cross (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m) (T : ℝ)
    (_hT : 0 < T) :
    ‖∫ t in (0 : ℝ)..T, wave n t * star (wave m t)‖ ≤ 4 * (n : ℝ) := by
  let c : ℂ := ((Real.log n - Real.log m : ℝ) : ℂ) * Complex.I
  have hgap : 2 ≤ 4 * (n : ℝ) * ‖c‖ := by
    simpa only [c, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using rec_log_gap n m hn hm hne
  have hc : c ≠ 0 := by
    intro h
    norm_num [h] at hgap
  have hw (t : ℝ) : wave n t * star (wave m t) = Complex.exp (c * t) := by
    simp only [wave, c, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
    congr 1
    ring
  simp_rw [hw]
  rw [integral_exp_mul_complex hc, norm_div, div_le_iff₀ (norm_pos_iff.mpr hc)]
  refine (norm_sub_le _ _).trans (le_trans ?_ hgap)
  have hx (u : ℝ) : ‖Complex.exp (c * u)‖ = 1 := by
    simp only [Complex.norm_exp, c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]
  rw [hx, hx]
  norm_num

theorem wave_norm (n : ℕ) (t : ℝ) : ‖wave n t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_mul_star_self (n : ℕ) (t : ℝ) : wave n t * star (wave n t) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, wave_norm]
  simp

theorem cpow_vert_four (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (vert 4 t) = (n : ℂ)^4 * wave n t := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [vert, Complex.cpow_add _ _ hn']
  norm_num only [Complex.ofReal_ofNat, Complex.cpow_ofNat]
  rw [Complex.cpow_def_of_ne_zero hn', wave, Complex.ofReal_mul, Complex.natCast_log]
  congr 2
  ring

private theorem term_vert_four (f : ℕ → ℂ) (m : ℕ) (t : ℝ) :
    LSeries.term f (vert 4 t) m = LSeries.term f 4 m * star (wave m t) := by
  by_cases hm : m = 0
  · simp [hm]
  rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm, cpow_vert_four m (by omega),
    Complex.cpow_ofNat, ← div_div]
  have hinv : (wave m t)⁻¹ = star (wave m t) := inv_eq_of_mul_eq_one_right (wave_mul_star_self m t)
  rw [div_eq_mul_inv _ (wave m t), hinv]

/-- Extract the Dirichlet coefficient from a vertical integral.  The absolute
summability on this line controls the integral of every off-diagonal term. -/
theorem recoverBI (a : ℕ → ℝ) (D : ℂ → ℂ)
    (hsum : LSeriesSummable (fun n => (a n : ℂ)) 4)
    (heq : ∀ s : ℂ, s.re = 4 → D s = LSeries (fun n => (a n : ℂ)) s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ T : ℝ, 0 < T →
      ‖(∫ t in (0 : ℝ)..T, D (vert 4 t) * (n : ℂ) ^ (vert 4 t)) -
        (T : ℂ) * (a n : ℂ)‖ ≤ K * (n : ℝ)^5 := by
  let f : ℕ → ℂ := fun m => (a m : ℂ)
  let b := LSeries.term f 4
  have hb : Summable b := hsum
  let B := ∑' m, ‖b m‖
  have hB : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨4 * B + 1, by positivity, ?_⟩
  intro n hn T hT
  let F (m : ℕ) (t : ℝ) : ℂ :=
    (n : ℂ)^4 * b m * (wave n t * star (wave m t))
  have hpoint (t : ℝ) :
      (∑' m, F m t) = D (vert 4 t) * (n : ℂ) ^ (vert 4 t) := by
    rw [heq _ (vert_re _ _), cpow_vert_four n hn, LSeries, ← tsum_mul_right]
    apply tsum_congr
    intro m
    rw [term_vert_four]
    change (n : ℂ)^4 * b m * (wave n t * star (wave m t)) =
      b m * star (wave m t) * ((n : ℂ)^4 * wave n t)
    ring
  have hint (m : ℕ) : Integrable (F m) (volume.restrict (Set.Ioc 0 T)) := by
    have hc : Continuous (F m) := by unfold F wave; fun_prop
    exact hc.integrableOn_Ioc
  have hnorm (m : ℕ) (t : ℝ) : ‖F m t‖ = (n : ℝ)^4 * ‖b m‖ := by
    simp only [F, norm_mul, norm_pow, Complex.norm_natCast, norm_star, wave_norm, mul_one]
  -- Integrating the absolute value costs only a factor T, so we may integrate termwise.
  have hs : Summable (fun m => ∫ t in Set.Ioc (0 : ℝ) T, ‖F m t‖) := by
    simp_rw [← intervalIntegral.integral_of_le hT.le, hnorm, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    exact (hb.norm.mul_left ((n : ℝ)^4)).mul_left T
  have hseries := hasSum_integral_of_summable_integral_norm hint hs
  simp_rw [← intervalIntegral.integral_of_le hT.le, hpoint] at hseries
  -- Subtract exactly the diagonal term from this convergent series.
  have hdiff := hseries.sub (hasSum_ite_eq n ((T : ℂ) * (a n : ℂ)))
  have hmain : ‖(∫ t in (0 : ℝ)..T, D (vert 4 t) * (n : ℂ) ^ (vert 4 t)) -
      (T : ℂ) * (a n : ℂ)‖ ≤ B * (4 * (n : ℝ)^5) := by
    refine hdiff.norm_le_of_bounded (hb.norm.hasSum.mul_right (4 * (n : ℝ)^5)) ?_
    intro m
    by_cases hmn : m = n
    · subst m
      have hbdiag : (n : ℂ)^4 * b n = (a n : ℂ) := by
        have hn0 : n ≠ 0 := by omega
        have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        change (n : ℂ)^4 * LSeries.term f 4 n = f n
        rw [LSeries.term_of_ne_zero hn0, Complex.cpow_ofNat, mul_div_cancel₀ _ (pow_ne_zero _ hn0')]
      simp only [F, hbdiag, wave_mul_star_self, mul_one, intervalIntegral.integral_const,
        sub_zero, Complex.real_smul, ite_true, sub_self, norm_zero]
      positivity
    · rw [ite_eq_right hmn, sub_zero]
      by_cases hm : m = 0
      · subst m
        simp [F, b]
      unfold F
      rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      calc
        _ ≤ (n : ℝ)^4 * ‖b m‖ * (4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (wave_cross n m hn (by omega) (Ne.symm hmn) T hT)
            (by positivity)
        _ = _ := by ring
  refine hmain.trans ?_
  nlinarith [show 0 ≤ (n : ℝ)^5 by positivity]

end VariationBI
end
