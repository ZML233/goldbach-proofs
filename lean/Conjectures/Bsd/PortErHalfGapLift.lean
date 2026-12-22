import Mathlib

/-
Ported from the openai/math library (Apache-2.0 license),
lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Radial.lean lines 64-96 (estimate_iff),
Copyright the openai/math authors. Modified: specialised to an entire nonzero function,
restated with deriv L / L and a half-gap hypothesis; adapted to current Mathlib.
-/

open Filter Topology in
private theorem PortErHalfGapLift.logDeriv_congr {L L' : ℂ → ℂ} {z : ℂ} (h : L =ᶠ[𝓝 z] L') :
    logDeriv L z = logDeriv L' z := by
  simp [logDeriv, h.deriv_eq, h.self_of_nhds]

open Filter Topology in
private theorem PortErHalfGapLift.main (L : ℂ → ℂ) (hd : Differentiable ℂ L) (a : ℕ)
    (ha : analyticOrderAt L 1 = a) :
    Tendsto (fun x : ℝ => x * (logDeriv L (1+x)).re) (𝓝[>] 0) (𝓝 (a : ℝ)) := by
  obtain ⟨g, hg, hne, he⟩ := (hd.analyticAt 1).analyticOrderAt_eq_natCast.mp ha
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
    rw [PortErHalfGapLift.logDeriv_congr e,
      logDeriv_fun_mul (f := fun z : ℂ => (z-1)^a) _ hpow n (by fun_prop) d.differentiableAt,
      logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv]
    field_simp
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hmain

theorem Conjectures.Bsd.PortErHalfGapLift : (
by
  classical
  exact
    ∀ L : ℂ → ℂ, Differentiable ℂ L → (∃ s : ℂ, L s ≠ 0) → ∀ r : ℕ,
     (∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (r:ℝ) - 1/2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x) →
     ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), c < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x
  ) := by
  intro L hd hs r h c hc
  obtain ⟨s, hs⟩ := hs
  have htop : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have : L = fun _ => 0 := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z)
      (fun z _ => analyticAt_const) htop
    exact hs (by rw [this])
  have ha : analyticOrderAt L 1 = ((analyticOrderAt L 1).toNat : ℕ) := (ENat.natCast_toNat htop).symm
  have hr := PortErHalfGapLift.main L hd _ ha
  simp only [logDeriv_apply] at hr
  have h1 : (r : ℝ) - 1/2 ≤ ((analyticOrderAt L 1).toNat : ℕ) :=
    ge_of_tendsto hr (h.mono fun _ hx => hx.le)
  have h2 : r ≤ (analyticOrderAt L 1).toNat := by
    by_contra hcon
    have h3 : (analyticOrderAt L 1).toNat + 1 ≤ r := by omega
    have h4 : (((analyticOrderAt L 1).toNat : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast h3
    linarith
  exact hr.eventually (lt_mem_nhds (hc.trans_le (by exact_mod_cast h2)))
