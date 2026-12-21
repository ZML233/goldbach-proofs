import Mathlib

theorem Conjectures.Cuts.Refute9ae74dc5409301df39566d00 : ¬ (by classical exact ∀ (f g : ℕ → ℂ) (s : ℂ), LSeries (fun n => f n + g n) s = LSeries f s + LSeries g s) := by
  intro h
  let f : ℕ → ℂ := fun n => if n = 1 then 1 else 0
  let g : ℕ → ℂ := fun _ => 1
  have h0 := h f g 0
  have hf : LSeries f 0 = 1 := by
    rw [LSeries, tsum_eq_single 1]
    · simp [LSeries.term, f]
    · intro b hb
      simp [LSeries.term, f, hb]
  have hg : LSeries g 0 = 0 := by
    apply tsum_eq_zero_of_not_summable
    intro hsum
    have htend := hsum.tendsto_cofinite_zero
    have h1 : Filter.Tendsto (fun n : ℕ => LSeries.term g 0 (n + 1)) Filter.atTop (nhds 0) :=
      htend.comp (Nat.cofinite_eq_atTop ▸ Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n : ℕ => LSeries.term g 0 (n + 1)) Filter.atTop (nhds 1) := by
      have : (fun n : ℕ => LSeries.term g 0 (n + 1)) = fun _ => (1 : ℂ) := by
        ext n; simp [LSeries.term, g]
      rw [this]
      exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h2 h1)
  have hfg : LSeries (fun n => f n + g n) 0 = 0 := by
    apply tsum_eq_zero_of_not_summable
    intro hsum
    have htend := hsum.tendsto_cofinite_zero
    have h1 : Filter.Tendsto (fun n : ℕ => LSeries.term (fun k => f k + g k) 0 (n + 2)) Filter.atTop (nhds 0) :=
      htend.comp (Nat.cofinite_eq_atTop ▸ Filter.tendsto_add_atTop_nat 2)
    have h2 : Filter.Tendsto (fun n : ℕ => LSeries.term (fun k => f k + g k) 0 (n + 2)) Filter.atTop (nhds 1) := by
      have : (fun n : ℕ => LSeries.term (fun k => f k + g k) 0 (n + 2)) = fun _ => (1 : ℂ) := by
        ext n
        have hn1 : n + 2 ≠ 1 := by omega
        simp [LSeries.term, f, g, hn1]
      rw [this]
      exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h2 h1)
  rw [hf, hg, hfg] at h0
  norm_num at h0
