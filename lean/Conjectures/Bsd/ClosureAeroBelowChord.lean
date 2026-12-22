import Mathlib

theorem Conjectures.Bsd.ClosureAeroBelowChord : (by classical exact ∀ {f : ℝ → ℝ}, (∀ s ∈ Set.Icc 0 1, ∃ U, IsOpen U ∧ s ∈ U ∧ ConvexOn ℝ U f) → ∀ {t}, t ∈ Set.Icc 0 1 → f t ≤ (1-t) * f 0 + t * f 1) := by
  classical
  intro f hloc t ht
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    intro s hs
    obtain ⟨U, hU, hsU, hconv⟩ := hloc s hs
    have hcu : ContinuousOn f U := by
      rw [← hU.interior_eq]
      exact hconv.continuousOn_interior
    exact (hcu.continuousAt (hU.mem_nhds hsU)).continuousWithinAt
  let g : ℝ → ℝ := fun s => f s - ((1 - s) * f 0 + s * f 1)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  suffices g t ≤ 0 by dsimp [g] at this; linarith
  by_contra hgt
  push_neg at hgt
  let k : ℝ → ℝ := fun s => g s + g t * (s * (s - 1))
  have hk_cont : ContinuousOn k (Set.Icc 0 1) := by
    refine (hcont.sub ?_).add ?_
    · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const)
    · exact continuousOn_const.mul (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hk_cont
  have hkt : 0 < k t := by
    have : 0 < (t - 1/2)^2 + 3/4 := by positivity
    have heq : k t = g t * ((t - 1/2)^2 + 3/4) := by dsimp [k]; ring
    rw [heq]; positivity
  have hku : 0 < k u := hkt.trans_le (hmax ht)
  have hu0 : u ≠ 0 := by intro h; subst h; simp [k, hg0] at hku
  have hu1 : u ≠ 1 := by intro h; subst h; simp [k, hg1] at hku
  have hu_oo : u ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩
  obtain ⟨U, hU, huU, hconv⟩ := hloc u hu
  have hmem : U ∩ Set.Ioo 0 1 ∈ nhds u := (hU.inter isOpen_Ioo).mem_nhds ⟨huU, hu_oo⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let d : ℝ := r / 2
  have hd : 0 < d := half_pos hr
  have hplus_mem : u + d ∈ U ∩ Set.Ioo 0 1 := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
    dsimp [d]; linarith)
  have hminus_mem : u - d ∈ U ∩ Set.Ioo 0 1 := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd]
    dsimp [d]; linarith)
  have hmid := hconv.2 hminus_mem.1 hplus_mem.1 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  simp only [smul_eq_mul] at hmid
  have hmid_arg : (1/2 : ℝ) * (u - d) + (1/2 : ℝ) * (u + d) = u := by ring
  rw [hmid_arg] at hmid
  have hle_m : k (u - d) ≤ k u := hmax ⟨hminus_mem.2.1.le, hminus_mem.2.2.le⟩
  have hle_p : k (u + d) ≤ k u := hmax ⟨hplus_mem.2.1.le, hplus_mem.2.2.le⟩
  dsimp [k, g] at hle_m hle_p
  have hd2 : 0 < g t * d^2 := by positivity
  nlinarith
