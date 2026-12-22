import Mathlib

open MeasureTheory Filter in
theorem Conjectures.Bsd.ClosureMellinGrowthRight : (by
  classical
  exact
    ∀ (f : ℝ → ℂ) (d K : ℝ), 0 < d → 0 ≤ K →
      (∀ᶠ x : ℝ in Filter.atTop, ‖f x‖ ≤ K * Real.exp (-d * x)) →
      mellin f 0 ≠ 0 →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re →
        ‖mellin f (s + 1)‖ ≤ Real.exp (C + ε * ‖s‖ ^ 2)) := by
  intro f d K hd hK hf hm ε hε
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  let G := fun x : ℝ => (x:ℂ)^((0:ℂ)-1) • f x
  have hg : Integrable G μ := by
    by_contra h
    exact hm (integral_undef h)
  let c := Real.sqrt (ε*d)
  have hc : 0 < c := by unfold c; positivity
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * Real.sqrt x := by
    filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).def hc,
      eventually_ge_atTop (1:ℝ)] with x hx hx'
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx'),← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg x)] using hx
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((hf.and hlog).and (eventually_ge_atTop 1))
  have hR1 : 1 ≤ R := (hR R le_rfl).2
  let B := (Real.log R)^2/(4*ε)
  let W := fun x => R * Real.exp B * ‖G x‖ + K * Real.exp ((-d/2)*x)
  have hw : Integrable W μ :=
    (hg.norm.const_mul _).add ((integrableOn_exp_mul_Ioi
      (show -d/2 < 0 by linarith) 0).integrable.const_mul _)
  refine ⟨∫ x, W x ∂μ,?_⟩
  intro s hs
  let V := ε*‖s‖^2
  have major (x : ℝ) (hx : 0 < x) :
      ‖(x:ℂ)^(s+1-1) • f x‖ ≤ W x * Real.exp V := by
    rw [add_sub_cancel_right,norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Real.rpow_def_of_pos hx]
    have hW : 0 ≤ R * Real.exp B * ‖G x‖ := by positivity
    have hW' : 0 ≤ K * Real.exp ((-d/2)*x) := by positivity
    rcases le_total R x with h|h
    · have bound : Real.log x * s.re ≤ V + d/2*x := by
        have t := (mul_le_mul_of_nonneg_right (hR x h).1.2 hs).trans
          (mul_le_mul_of_nonneg_left s.re_le_norm (by positivity))
        apply t.trans
        apply (mul_le_mul_iff_right₀ hε).mp
        have hsq : (c * Real.sqrt x)^2 = ε*d*x := by
          rw [mul_pow,Real.sq_sqrt hx.le]
          unfold c
          rw [Real.sq_sqrt (by positivity)]
        unfold V
        linarith only [hsq,sq_nonneg (ε*‖s‖ - c * Real.sqrt x/2),show 0 ≤ ε*d*x by positivity]
      have he : Real.exp (Real.log x * s.re) * ‖f x‖ ≤
          K * Real.exp (-d/2*x) * Real.exp V := by
        refine (mul_le_mul_of_nonneg_left (hR x h).1.1 (Real.exp_pos _).le).trans ?_
        rw [mul_left_comm,← Real.exp_add,mul_assoc,← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK
      exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hW) (Real.exp_pos _).le)
    · have bound : Real.log x * s.re ≤ B+V := by
        have t := (mul_le_mul_of_nonneg_right (Real.log_le_log hx h) hs).trans
          (mul_le_mul_of_nonneg_left s.re_le_norm (Real.log_nonneg hR1))
        apply t.trans
        unfold B V
        field_simp
        nlinarith [sq_nonneg (Real.log R-2*ε*‖s‖)]
      have fg : ‖f x‖ ≤ R * ‖G x‖ := by
        unfold G
        rw [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
        simp only [Complex.neg_re,Complex.sub_re,Complex.zero_re,Complex.one_re,zero_sub,Real.rpow_neg_one]
        calc
          _ = x * (x⁻¹ * ‖f x‖) := (mul_inv_cancel_left₀ hx.ne' _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
      apply le_trans (b:=R * Real.exp B * ‖G x‖ * Real.exp V)
      · apply le_trans (mul_le_mul (Real.exp_le_exp.mpr bound) fg (norm_nonneg _) (Real.exp_pos _).le)
        rw [Real.exp_add];exact le_of_eq (by ring)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW') (Real.exp_pos _).le
  refine le_trans (norm_integral_le_of_norm_le (hw.mul_const (Real.exp V))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => major x hx)) ?_
  rw [integral_mul_const,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (∫ x, W x ∂μ)]) (Real.exp_pos _).le
