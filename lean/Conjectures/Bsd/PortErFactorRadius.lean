import Mathlib

/-
Ported from the Apache-2.0 library openai/math
(lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Radial.lean, estimate_iff, lines 64-89).
Copyright the openai/math authors; licensed under the Apache License 2.0.
Changes: restated as a quantitative radius bound and adapted to toolchain 4.36 / current Mathlib.
-/

open Filter Topology in
theorem Conjectures.Bsd.PortErFactorRadius : (
by
  classical
  exact
    ∀ L : ℂ → ℂ, Differentiable ℂ L → ∀ a : ℕ, analyticOrderAt L 1 = a →
     ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), |(fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x - (a : ℝ)| ≤ C*x) := by
  intro L hL a ha
  obtain ⟨g, hg, hne, he⟩ := (hL.analyticAt 1).analyticOrderAt_eq_natCast.mp ha
  have ht : Tendsto (fun x : ℝ => 1 + (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((show ContinuousAt (fun x : ℝ => 1 + (x : ℂ)) 0 by fun_prop).tendsto)
  have hc : ContinuousAt (fun z => ‖deriv g z / g z‖) 1 :=
    ((hg.deriv.div hg hne).continuousAt).norm
  have hb : ∀ᶠ z in 𝓝 (1 : ℂ), ‖deriv g z / g z‖ < ‖deriv g 1 / g 1‖ + 1 :=
    hc.eventually_lt continuousAt_const (by simp)
  refine ⟨‖deriv g 1 / g 1‖ + 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_eventually_nhds.mpr he),
    ht.eventually hg.eventually_analyticAt, ht.eventually (hg.continuousAt.eventually_ne hne),
    ht.eventually hb] with x hx e d n hbx
  have hx' : 0 < x := hx
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx'.ne'
  have hpow : ((1+(x:ℂ))-1) ^ a ≠ 0 := by simpa using pow_ne_zero a hx0
  simp only [smul_eq_mul] at e
  have h1 : deriv L (1 + (x:ℂ)) / L (1 + (x:ℂ)) = logDeriv L (1 + (x:ℂ)) := by simp [logDeriv]
  have h2 : logDeriv L (1 + (x:ℂ)) = (a:ℂ) / x + deriv g (1 + (x:ℂ)) / g (1 + (x:ℂ)) := by
    have : logDeriv L (1 + (x:ℂ)) = logDeriv (fun z : ℂ => (z-1)^a * g z) (1 + (x:ℂ)) := by
      have e' : L =ᶠ[𝓝 (1 + (x:ℂ))] (fun z : ℂ => (z-1)^a * g z) := e
      simp only [logDeriv, Pi.div_apply, e'.deriv_eq, e'.self_of_nhds]
    rw [this, logDeriv_fun_mul (f := fun z : ℂ => (z-1)^a) _ hpow n (by fun_prop) d.differentiableAt,
      logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv]
    field_simp
  have h3 : x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re - (a:ℝ)
      = x * (deriv g (1 + (x:ℂ)) / g (1 + (x:ℂ))).re := by
    rw [h1, h2, Complex.add_re]
    have : ((a:ℂ) / (x:ℂ)).re = (a:ℝ) / x := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [this]; field_simp; ring
  show |x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re - (a:ℝ)| ≤ _
  rw [h3, abs_mul, abs_of_pos hx', mul_comm]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hbx.le) hx'.le
