import Mathlib

theorem Conjectures.Cuts.Refute6332ca58e4ae6abcf5dcbffe : ¬ (by classical exact ∀ (f g : ℕ → ℂ) (s : ℂ), LSeries (fun n => f n - g n) s = LSeries f s - LSeries g s) := by
  -- The two tails are constant. Subtraction leaves just the coefficient at 1.
  intro h
  have zero_tail (f : ℕ → ℂ) (hf : ∀ n > 1, f n = 1) : LSeries f 0 = 0 := by
    apply tsum_eq_zero_of_not_summable
    intro hs
    have ht : Filter.Tendsto (LSeries.term f 0) Filter.atTop (nhds 1) := by
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [Filter.eventually_gt_atTop (1 : ℕ)] with n hn
      simp [LSeries.term_of_ne_zero (show n ≠ 0 by omega),hf n hn]
    exact zero_ne_one (tendsto_nhds_unique hs.tendsto_atTop_zero ht)
  let f : ℕ → ℂ := fun _ => 1
  let g : ℕ → ℂ := fun n => if n = 1 then 0 else 1
  have ht : LSeries (fun n => f n - g n) 0 = 1 := by
    unfold LSeries
    rw [tsum_eq_single 1]
    · simp [f,g]
    · intro n hn
      simp [LSeries.term_def,f,g,hn]
  have he := h f g 0
  rw [ht,zero_tail f (by intros; rfl),zero_tail g (fun n hn => by simp [g,hn.ne']), sub_zero] at he
  exact one_ne_zero he
