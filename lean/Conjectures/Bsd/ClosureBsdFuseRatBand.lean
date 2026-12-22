import Mathlib

theorem Conjectures.Bsd.ClosureBsdFuseRatBand : (by classical exact ∀ (z s r L b η : ℝ) (hη : 0 < η) (h1 : r + b / Real.exp z < s) (h2 : s < L / Real.exp z), ∃ l u : ℚ, z ∈ Set.Ioo (l : ℝ) u ∧ (u : ℝ) - l < η ∧ Real.exp u * s ≤ L ∧ r + b / Real.exp l ≤ s) := by
  intro z s r L b η hη h1 h2
  have a : Continuous (fun t : ℝ => r + b / Real.exp t) := by exact continuous_const.add (continuous_const.div Real.continuous_exp (fun x => (Real.exp_pos x).ne'))
  have d : Continuous (fun t : ℝ => Real.exp t * s) := by fun_prop
  have e : Real.exp z * s < L := by rw [mul_comm]; exact (lt_div_iff₀ (Real.exp_pos _)).mp h2
  have u := (a.continuousAt.eventually (gt_mem_nhds h1)).and
    (d.continuousAt.eventually (gt_mem_nhds e))
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp u
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (show z - min ε (η/2) < z by
    have : 0 < min ε (η/2) := by positivity
    linarith)
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (show z < z + min ε (η/2) by
    have : 0 < min ε (η/2) := by positivity
    linarith)
  have sl := min_le_left ε (η/2)
  have sr := min_le_right ε (η/2)
  exact ⟨l,v,⟨hl',hv⟩,by linarith,
    (hh (y := (v:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)).2.le,
    (hh (y := (l:ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)).1.le⟩
