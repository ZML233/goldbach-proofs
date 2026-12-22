import Mathlib

theorem Conjectures.Bsd.ClosureEntireSplit : (by classical exact ∀ {f : ℂ → ℂ} {a : ℂ}, (Differentiable ℂ f ∧ ∃ z : ℂ, f z ≠ 0) → f a = 0 → ∃ g : ℂ → ℂ, (Differentiable ℂ g ∧ ∃ z : ℂ, g z ≠ 0) ∧ (∀ z : ℂ, f z = (z - a) * g z) ∧ ∀ z : ℂ, analyticOrderNatAt f z = (if a = z then 1 else 0) + analyticOrderNatAt g z) := by
  rintro f a ⟨hf,w,hw⟩ ha
  let g := dslope f a
  let p := fun z : ℂ => z - a
  have hg (z) : AnalyticAt ℂ g z := (hf.analyticAt z).dslope a
  have e (z) : f z = p z * g z := by
    simpa [p,g,ha] using (sub_smul_dslope f a z).symm
  have hgw : g w ≠ 0 := by
    intro h
    apply hw
    rw [e, h, mul_zero]
  refine ⟨g, ⟨fun z => (hg z).differentiableAt, w,hgw⟩, e, fun z => ?_⟩
  have hp : AnalyticAt ℂ p z := by unfold p; fun_prop
  have hgo : analyticOrderAt g z ≠ ⊤ := by
    intro h
    have hg' : AnalyticOnNhd ℂ g Set.univ := fun t _ => hg t
    have he : g = (fun _ => 0) :=
      hg'.eq_of_eventuallyEq analyticOnNhd_const (analyticOrderAt_eq_top.mp h)
    exact hgw (congrFun he w)
  have po : analyticOrderAt p z = if a = z then 1 else 0 := by
    split
    · subst z
      exact (analyticAt_id (𝕜 := ℂ) (z := a)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero (by simp)
    · rename_i h
      exact hp.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr (Ne.symm h))
  rw [show f = p*g from funext e, analyticOrderNatAt_mul hp (hg z) (by rw [po]; split <;> simp) hgo]
  simp [analyticOrderNatAt,po, apply_ite ENat.toNat]
