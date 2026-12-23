import Mathlib

theorem Conjectures.CenterManuscripts.EpsLimitFromRate : (by
  classical
  exact ∀ (F : ℝ → ℝ) (C : ℝ), 0 < C → (∀ᶠ X in Filter.atTop, |F X-X/2| ≤ C*X/(Real.log (Real.log X))^((1:ℝ)/40)) → Filter.Tendsto (fun X => F X / X) Filter.atTop (nhds (1/2 : ℝ))) := by
  intro F C hc h
  let G : ℝ → ℝ := fun X => (Real.log (Real.log X))^((1:ℝ)/40)
  have lim : Filter.Tendsto G Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/40 by norm_num)).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [h, Filter.eventually_gt_atTop (0:ℝ), lim.eventually (Filter.eventually_gt_atTop (C/ε))] with X hX hx hg
  have gp : 0 < G X := lt_trans (div_pos hc he) hg
  have hy : C < G X * ε := (div_lt_iff₀ he).mp hg
  rw [Real.dist_eq, show F X / X - 1/2 = (F X - X/2)/X by field_simp,
    abs_div, abs_of_pos hx, div_lt_iff₀ hx]
  apply lt_of_le_of_lt hX
  apply (div_lt_iff₀ gp).mpr
  calc
    C*X < G X * ε * X := mul_lt_mul_of_pos_right hy hx
    _ = ε*X*G X := by ring
