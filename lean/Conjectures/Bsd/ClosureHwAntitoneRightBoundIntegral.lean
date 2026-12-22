import Mathlib

theorem Conjectures.Bsd.ClosureHwAntitoneRightBoundIntegral : (by classical exact (∀ (f g : ℝ → ℝ), Antitone f → ∀ {T : ℝ}, 0 ≤ T →
    (∀ a b, 0 ≤ a → a ≤ b → b ≤ T → (b - a) * f b ≤ g b - g a) →
    (∫ t in (0 : ℝ)..T, f t) ≤ g T - g 0)) := by
  classical
  intro f g hf T hT hstep
  have hint : IntervalIntegrable f MeasureTheory.volume 0 T :=
    hf.intervalIntegrable
  -- For every n ≥ 1, use a uniform partition of [0, T] into n subintervals!
  -- On [t_k, t_{k+1}]: ∫_{t_k}^{t_{k+1}} f(t) dt ≤ (T/n) * f(t_k) ≤ (T/n)*f(t_k)!
  -- Wait: hstep gives (b - a) * f b ≤ g b - g a, i.e., f at the RIGHT endpoint!
  -- On [t_k, t_{k+1}]: ∫ f ≤ (T/n) * f(t_k) = (T/n) * f(t_{k+1}) + (T/n) * (f(t_k) - f(t_{k+1}))!
  -- Summing k = 0..n-1 telescopes to:
  -- ∫_0^T f ≤ (g T - g 0) + (T / n) * (f 0 - f T)!!
  -- Let n → ∞! BOOM! 10 LINES!!
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (∫ t in (0 : ℝ)..T, f t) ≤ (g T - g 0) + (T / (n : ℝ)) * (f 0 - f T) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    let h : ℝ := T / (n : ℝ)
    have hh_nn : 0 ≤ h := div_nonneg hT hn_pos.le
    let pt : ℕ → ℝ := fun k => (k : ℝ) * h
    have hpt0 : pt 0 = 0 := by simp [pt]
    have hptn : pt n = T := by
      dsimp [pt, h]
      field_simp [hn_pos.ne']
    have hpt_le : ∀ k : ℕ, k ≤ n → pt k ≤ T := fun k hk => by
      rw [← hptn]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh_nn
    have hpt_step : ∀ k : ℕ, pt (k + 1) - pt k = h := fun k => by
      dsimp [pt]; push_cast; ring
    have hsub : ∀ k : ℕ, k < n →
        (∫ t in pt k..pt (k + 1), f t) ≤ (g (pt (k + 1)) - g (pt k)) + h * (f (pt k) - f (pt (k + 1))) := by
      intro k hk
      have hle_ab : pt k ≤ pt (k + 1) := by linarith [hpt_step k]
      have h1 : (∫ t in pt k..pt (k + 1), f t) ≤ ∫ _t in pt k..pt (k + 1), f (pt k) := by
        refine intervalIntegral.integral_mono_on hle_ab
          (hf.intervalIntegrable) intervalIntegrable_const ?_
        intro t ht
        exact hf ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul, hpt_step k] at h1
      have h2 := hstep (pt k) (pt (k + 1)) (by dsimp [pt]; positivity) hle_ab (hpt_le (k + 1) hk)
      rw [hpt_step k] at h2
      linarith
    have hsplit : ∑ k ∈ Finset.range n, ∫ t in pt k..pt (k + 1), f t = ∫ t in (0 : ℝ)..T, f t := by
      rw [← hpt0, ← hptn]
      exact intervalIntegral.sum_integral_adjacent_intervals fun k _ => hf.intervalIntegrable
    have htel_g : ∑ k ∈ Finset.range n, (g (pt (k + 1)) - g (pt k)) = g T - g 0 := by
      rw [← hpt0, ← hptn]
      exact Finset.sum_range_sub (fun k => g (pt k)) n
    have htel_f : ∑ k ∈ Finset.range n, h * (f (pt k) - f (pt (k + 1))) = h * (f 0 - f T) := by
      rw [← Finset.mul_sum, ← hpt0, ← hptn]
      congr 1
      have := Finset.sum_range_sub (fun k => -f (pt k)) n
      simpa [sub_eq_add_neg, add_comm] using this
    calc ∫ t in (0 : ℝ)..T, f t
        = ∑ k ∈ Finset.range n, ∫ t in pt k..pt (k + 1), f t := hsplit.symm
      _ ≤ ∑ k ∈ Finset.range n, ((g (pt (k + 1)) - g (pt k)) + h * (f (pt k) - f (pt (k + 1)))) :=
          Finset.sum_le_sum fun k hk => hsub k (Finset.mem_range.mp hk)
      _ = (g T - g 0) + h * (f 0 - f T) := by rw [Finset.sum_add_distrib, htel_g, htel_f]
  have hlim : Filter.Tendsto (fun n : ℕ => (g T - g 0) + (T / ((n + 1 : ℕ) : ℝ)) * (f 0 - f T))
      Filter.atTop (nhds ((g T - g 0) + 0 * (f 0 - f T))) := by
    refine tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop ?_).mul_const _)
    exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => hbound (n + 1) (Nat.succ_pos n))
