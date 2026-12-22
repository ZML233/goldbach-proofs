import Mathlib

open Filter

theorem Conjectures.Bsd.ClosureSaParamvRealize : (by
  classical
  exact
      let Param : Type := { t : ℕ // Real.exp 1e100 ≤ (t : ℝ) }
      let stepsAux : ℕ → ℕ := fun dim => (100 * (1 + dim) * 200000000) * (2 * dim)
      let ParamV : Type :=
        { u : Param × (ℕ × (ℕ × ℕ)) //
          0 < u.2.1 ∧ u.1.1 = u.2.2.2 * u.2.1 ∧
          Real.exp 1e100 ≤ (u.2.2.1 : ℝ) ∧
          (u.2.2.1 : ℝ) ≤ (u.1.1 : ℝ) ^ (1e-8 : ℝ) ∧
          stepsAux u.2.1 ≤ u.2.2.1 }
      let largeV : ℕ → Filter ParamV := fun dim =>
        Filter.comap (fun u : ParamV => u.1.2.2.1) Filter.atTop ⊓
          Filter.principal {u : ParamV | u.1.2.1 = dim}
      ∀ {g₀ : ℕ} {p : ParamV → Prop}, 0 < g₀ →
        (∀ᶠ u in largeV g₀, p u) →
        ∀ᶠ i in Filter.atTop, ∃ u : ParamV, u.1.2.2.2 = i ∧ u.1.2.1 = g₀ ∧ p u) := by
  classical
  intro Param stepsAux ParamV largeV g p hg hp
  unfold largeV at hp
  rw [eventually_inf_principal, eventually_comap] at hp
  have tc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  obtain ⟨m, hm, hb, hs⟩ :=
    (hp.and ((tc.eventually (eventually_ge_atTop (Real.exp 1e100))).and
      (eventually_ge_atTop (stepsAux g)))).exists
  have tg : Tendsto (fun i : ℕ => ((i*g : ℕ) : ℝ)) atTop atTop := by
    apply tc.comp
      (show Tendsto (fun i : ℕ => i*g) atTop atTop from
        tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i hg) tendsto_id)
  have tr := (tendsto_rpow_atTop (show (0 : ℝ) < 1e-8 by norm_num)).comp tg
  filter_upwards [tg.eventually (eventually_ge_atTop (Real.exp 1e100)),
    tr.eventually (eventually_ge_atTop (m : ℝ))] with i hi hr
  let u : ParamV := ⟨(⟨i*g, hi⟩,g,m,i),hg,rfl,hb,hr,hs⟩
  exact ⟨u,rfl,rfl,hm u rfl rfl⟩
