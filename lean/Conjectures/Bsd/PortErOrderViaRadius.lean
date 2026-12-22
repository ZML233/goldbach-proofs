import Mathlib

/-
Ported from openai/math (Apache-2.0),
lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Radial.lean lines 64-96 (estimate_iff).
Copyright the openai/math authors; licensed under the Apache License, Version 2.0.
Changes: restated for a general nonzero entire function, logDeriv unfolded,
finite order obtained from the identity theorem, adapted to toolchain 4.36 and current Mathlib.
-/

open Filter Topology in
private theorem PortErOrderViaRadius.logDeriv_congr {L L' : ℂ → ℂ} {z : ℂ} (h : L =ᶠ[𝓝 z] L') :
    logDeriv L z = logDeriv L' z := by
  simp [logDeriv, h.deriv_eq, h.self_of_nhds]

open Filter Topology in
theorem Conjectures.Bsd.PortErOrderViaRadius : (
by
  classical
  exact
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∃ s : ℂ, L s ≠ 0) →
     ∃ a : ℕ, analyticOrderAt L 1 = a ∧ Filter.Tendsto (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (a : ℝ))
  ) := by
  intro L hL ⟨s, hs⟩
  have hfin : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have : L = 0 := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hL.analyticAt z)
      (fun z _ => analyticAt_const) htop
    exact hs (by simp [this])
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hfin
  have ha : analyticOrderAt L 1 = a := ha.symm
  refine ⟨a, ha, ?_⟩
  obtain ⟨g, hg, hne, he⟩ := (hL.analyticAt 1).analyticOrderAt_eq_natCast.mp ha
  have ht : Tendsto (fun x : ℝ => 1 + (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((show ContinuousAt (fun x : ℝ => 1 + (x : ℂ)) 0 by fun_prop).tendsto)
  have ht' : Tendsto (fun x : ℝ => (a : ℂ) + x * logDeriv g (1 + x)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    simpa [logDeriv] using tendsto_const_nhds (x := (a:ℂ)) |>.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.tendsto 0)).mul
       ((hg.deriv.div hg hne).continuousAt.tendsto.comp ht))
  have hmain : Tendsto (fun x : ℝ => (x : ℂ) * logDeriv L (1 + x)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    refine ht'.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_eventually_nhds.mpr he),
      ht.eventually hg.eventually_analyticAt, ht.eventually (hg.continuousAt.eventually_ne hne)]
      with x hx e d n
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show 0 < x from hx).ne'
    have hpow : ((1+(x:ℂ))-1) ^ a ≠ 0 := by simpa using pow_ne_zero a hx0
    simp only [smul_eq_mul] at e
    rw [PortErOrderViaRadius.logDeriv_congr e, logDeriv_fun_mul (f := fun z : ℂ => (z-1)^a) _ hpow n (by fun_prop) d.differentiableAt,
      logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv]
    field_simp
  have hr : Tendsto (fun x : ℝ => x * (logDeriv L (1+x)).re) (𝓝[>] 0) (𝓝 (a : ℝ)) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hmain
  simpa [logDeriv] using hr
