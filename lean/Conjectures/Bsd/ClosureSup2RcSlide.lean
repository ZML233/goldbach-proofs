import Mathlib

open Complex MeasureTheory Filter Topology

theorem QCb_slide_drift {a b : ℝ} {k : ℂ → ℂ} (hk : Differentiable ℂ k)
    (ia : Integrable (fun y : ℝ => k ((a : ℂ) + (y : ℂ) * I)))
    (ib : Integrable (fun y : ℝ => k ((b : ℂ) + (y : ℂ) * I)))
    (hh : Tendsto (fun t : ℝ => ∫ x in a..b, k ((x : ℂ) + (t : ℂ) * I)) atTop (𝓝 0))
    (hh' : Tendsto (fun t : ℝ => ∫ x in a..b, k ((x : ℂ) + ((-t : ℝ) : ℂ) * I)) atTop (𝓝 0)) :
    (∫ y : ℝ, k ((b : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, k ((a : ℂ) + (y : ℂ) * I) := by
  have hrect : ∀ t : ℝ, (∫ x in a..b, k ((x : ℂ) + ((-t : ℝ) : ℂ) * I)) -
      (∫ x in a..b, k ((x : ℂ) + (t : ℂ) * I)) +
      I • (∫ y in (-t)..t, k ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (-t)..t, k ((a : ℂ) + (y : ℂ) * I)) = 0 :=
    fun t => integral_boundary_rect_eq_zero_of_differentiableOn k ⟨a, -t⟩ ⟨b, t⟩ hk.differentiableOn
  have hB : Tendsto (fun t : ℝ => ∫ y in (-t)..t, k ((b : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, k ((b : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral ib tendsto_neg_atTop_atBot tendsto_id
  have hA : Tendsto (fun t : ℝ => ∫ y in (-t)..t, k ((a : ℂ) + (y : ℂ) * I)) atTop
      (𝓝 (∫ y : ℝ, k ((a : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral ia tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun t : ℝ => (∫ x in a..b, k ((x : ℂ) + ((-t : ℝ) : ℂ) * I)) -
      (∫ x in a..b, k ((x : ℂ) + (t : ℂ) * I)) +
      I • (∫ y in (-t)..t, k ((b : ℂ) + (y : ℂ) * I)) -
      I • (∫ y in (-t)..t, k ((a : ℂ) + (y : ℂ) * I))) atTop
      (𝓝 (0 - 0 + I • (∫ y : ℝ, k ((b : ℂ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ, k ((a : ℂ) + (y : ℂ) * I)))) :=
    ((hh'.sub hh).add (hB.const_smul I)).sub (hA.const_smul I)
  have h0 := tendsto_nhds_unique hlim
    ((tendsto_const_nhds (x := (0:ℂ))).congr (fun t => (hrect t).symm))
  have h1 : I • ((∫ y : ℝ, k ((b : ℂ) + (y : ℂ) * I)) - ∫ y : ℝ, k ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    rw [smul_sub]
    simpa using h0
  rcases smul_eq_zero.mp h1 with h | h
  · exact absurd h I_ne_zero
  · exact sub_eq_zero.mp h

theorem Conjectures.Bsd.ClosureSup2RcSlide : (
by classical exact ∀ {a b : ℝ} {f : ℂ → ℂ}, a ≤ b → Differentiable ℂ f → MeasureTheory.Integrable (fun (y : ℝ) => f ((a : ℂ) + (y : ℂ) * Complex.I)) → MeasureTheory.Integrable (fun (y : ℝ) => f ((b : ℂ) + (y : ℂ) * Complex.I)) → ∀ {C D : ℝ}, (∀ z : ℂ, z.re ∈ Set.Icc a b → ‖f z‖ ≤ Real.exp (D + C * |z.im|)) → (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * Complex.I)) = ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * Complex.I)
) := by
  intro a b f hab hf ia ib C D hgrowth
  have hstrip : ∀ d : ℝ, 0 ≤ d → ∀ z : ℂ, z.re ∈ Set.Icc a b →
      ‖cexp ((d : ℂ) * ((z - a) * (z - b)))‖ ≤ Real.exp (-(d * z.im ^ 2)) := by
    intro d hd z hz
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((d : ℂ) * ((z - a) * (z - b))).re = d * ((z.re - a) * (z.re - b) - z.im ^ 2) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [hre]
    have h1 : (z.re - a) * (z.re - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hz.1]) (by linarith [hz.2])
    nlinarith
  let k : ℝ → ℂ → ℂ := fun d z => cexp ((d : ℂ) * ((z - a) * (z - b))) * f z
  have hkd : ∀ d : ℝ, Differentiable ℂ (k d) := fun d =>
    ((differentiable_const _).mul ((differentiable_id.sub_const _).mul
      (differentiable_id.sub_const _))).cexp.mul hf
  have hrail_re : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * I).re = x := by intro x y; simp
  have hrail_im : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * I).im = y := by intro x y; simp
  have hline : ∀ d : ℝ, 0 ≤ d → ∀ x : ℝ, x ∈ Set.Icc a b → ∀ y : ℝ,
      ‖k d ((x : ℂ) + (y : ℂ) * I)‖ ≤ ‖f ((x : ℂ) + (y : ℂ) * I)‖ := by
    intro d hd x hx y
    simp only [k, norm_mul]
    have e1 := hstrip d hd ((x : ℂ) + (y : ℂ) * I) (by rw [hrail_re]; exact hx)
    have h2 : Real.exp (-(d * ((x : ℂ) + (y : ℂ) * I).im ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((x : ℂ) + (y : ℂ) * I).im)])
    calc _ ≤ 1 * ‖f ((x : ℂ) + (y : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_right (e1.trans h2) (norm_nonneg _)
      _ = _ := one_mul _
  have haI : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hcont : ∀ d : ℝ, Continuous (k d) := fun d => (hkd d).continuous
  have hrail_cont : ∀ x : ℝ, Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) := fun x =>
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hint : ∀ d : ℝ, 0 ≤ d → ∀ x : ℝ, x ∈ Set.Icc a b →
      Integrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) →
      Integrable (fun y : ℝ => k d ((x : ℂ) + (y : ℂ) * I)) := by
    intro d hd x hx hi
    exact hi.norm.mono' ((hcont d).comp (hrail_cont x)).aestronglyMeasurable
      (Eventually.of_forall (hline d hd x hx))
  have hhor : ∀ d : ℝ, 0 < d → ∀ s : ℝ, ‖∫ x in a..b, k d ((x : ℂ) + (s : ℂ) * I)‖ ≤
      Real.exp (-(d * s ^ 2) + (D + C * |s|)) * |b - a| := by
    intro d hd s
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at hx
      exact ⟨hx.1.le, hx.2⟩
    have hz : ((x : ℂ) + (s : ℂ) * I).re ∈ Set.Icc a b := by rw [hrail_re]; exact hx'
    simp only [k, norm_mul]
    have e1 := hstrip d hd.le _ hz
    have e2 := hgrowth _ hz
    rw [hrail_im] at e1 e2
    rw [Real.exp_add]
    exact mul_le_mul e1 e2 (norm_nonneg _) (Real.exp_pos _).le
  have hdecay : ∀ d : ℝ, 0 < d → Tendsto (fun s : ℝ =>
      Real.exp (-(d * s ^ 2) + (D + C * |s|)) * |b - a|) atTop (𝓝 0) := by
    intro d hd
    have hbot : Tendsto (fun s : ℝ => -(d * s ^ 2) + (D + C * |s|)) atTop atBot := by
      have hlin : Tendsto (fun s : ℝ => D + -s) atTop atBot :=
        tendsto_atBot_add_const_left _ D tendsto_neg_atTop_atBot
      refine tendsto_atBot_mono' atTop ?_ hlin
      filter_upwards [eventually_ge_atTop (max 0 ((|C| + 1) / d))] with s hs
      have hs0 : 0 ≤ s := le_trans (le_max_left _ _) hs
      have hs1 : (|C| + 1) / d ≤ s := le_trans (le_max_right _ _) hs
      have hds : |C| + 1 ≤ d * s := by
        rw [div_le_iff₀ hd] at hs1
        linarith
      rw [abs_of_nonneg hs0]
      nlinarith [mul_le_mul_of_nonneg_left hds hs0, mul_le_mul_of_nonneg_left (le_abs_self C) hs0]
    have := (Real.tendsto_exp_atBot.comp hbot).mul_const |b - a|
    simpa using this
  have heq : ∀ d : ℝ, 0 < d → (∫ y : ℝ, k d ((b : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ, k d ((a : ℂ) + (y : ℂ) * I) := by
    intro d hd
    apply QCb_slide_drift (hkd d) (hint d hd.le a haI ia) (hint d hd.le b hbI ib)
    · exact squeeze_zero_norm (hhor d hd) (hdecay d hd)
    · refine squeeze_zero_norm (fun t => ?_) (hdecay d hd)
      have := hhor d hd (-t)
      rwa [neg_sq, abs_neg] at this
  have hconv : ∀ x : ℝ, x ∈ Set.Icc a b → Integrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) →
      Tendsto (fun d : ℝ => ∫ y : ℝ, k d ((x : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
        (𝓝 (∫ y : ℝ, f ((x : ℂ) + (y : ℂ) * I))) := by
    intro x hx hi
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖f ((x : ℂ) + (y : ℂ) * I)‖) ?_ ?_ hi.norm ?_
    · exact Eventually.of_forall (fun d => ((hcont d).comp (hrail_cont x)).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact Eventually.of_forall (hline d (le_of_lt hd) x hx)
    · refine Eventually.of_forall (fun y => ?_)
      have hc : Continuous (fun d : ℝ => k d ((x : ℂ) + (y : ℂ) * I)) :=
        ((continuous_ofReal.mul continuous_const).cexp).mul continuous_const
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa [k] using this
  have hA := hconv a haI ia
  have hB := hconv b hbI ib
  refine tendsto_nhds_unique hB (hA.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (heq d hd).symm
