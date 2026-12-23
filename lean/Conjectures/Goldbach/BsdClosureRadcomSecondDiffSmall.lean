import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSecondDiffSmall : (by classical exact ∀ {f : ℝ → ℝ} {t : ℝ}, DifferentiableAt ℝ f t → ∀ {ε : ℝ}, 0 < ε → ∃ a : ℝ, 0 < a ∧ f (t + a) + f (t - a) - 2 * f t < a * ε) := by
  classical
  intro f t hd ε hε
  have tendsto_second_diff : Filter.Tendsto (fun a => (f (t + a) + f (t - a) - 2 * f t) / a) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hs := hd.hasDerivAt.tendsto_slope_zero
    have hn : Filter.Tendsto Neg.neg (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin 0 (Set.Iio 0)) := by
      simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
    have h := (hs.mono_left (nhdsGT_le_nhdsNE _)).sub ((hs.mono_left (nhdsLT_le_nhdsNE _)).comp hn)
    rw [sub_self] at h
    refine h.congr fun a => ?_
    simp only [Function.comp_apply, inv_neg, smul_eq_mul, sub_eq_add_neg]
    ring
  obtain ⟨a, he, hp⟩ := ((tendsto_second_diff.eventually (gt_mem_nhds hε)).and eventually_mem_nhdsWithin).exists
  exact ⟨a, hp, (div_lt_iff₀' hp).mp he⟩
