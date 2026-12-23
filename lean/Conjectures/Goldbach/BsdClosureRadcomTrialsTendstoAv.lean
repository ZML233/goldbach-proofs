import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomTrialsTendstoAv : (by classical exact ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → E} {x : E}, Filter.Tendsto f Filter.atTop (nhds x) → Filter.Tendsto (fun n : ℕ => ((4 : ℝ) ^ n)⁻¹ • ∑ i ∈ Finset.Ico (4 ^ n) (2 * 4 ^ n), f i) Filter.atTop (nhds x)) := by
  intro E _ _ f x hf
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Metric.tendsto_nhds.mp hf (ε / 2) (half_pos hε))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  let S := Finset.Ico (4^n : ℕ) (2 * 4^n)
  have hc : S.card = 4^n := by
    rw [show S = Finset.Ico (4^n : ℕ) (2 * 4^n) from rfl, Nat.card_Ico]
    omega
  have hp : (0:ℝ) < 4^n := by positivity
  have hx : ((4:ℝ)^n)⁻¹ • (∑ _i ∈ S, x) = x := by
    rw [Finset.sum_const, hc, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat,
      smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  have hu : ‖∑ i ∈ S, (f i - x)‖ ≤ (4:ℝ)^n * (ε/2) := by
    refine (norm_sum_le _ _).trans ?_
    have hb (i : ℕ) (hi : i ∈ S) : ‖f i - x‖ ≤ ε/2 := by
      rw [← dist_eq_norm]
      have hn4 : n < 4^n := Nat.lt_pow_self (by decide : 1 < 4)
      exact (hN i ((hn.trans hn4.le).trans (Finset.mem_Ico.mp hi).1)).le
    have hs := Finset.sum_le_sum hb
    rw [Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
    exact hs
  change dist (((4:ℝ)^n)⁻¹ • ∑ i ∈ S, f i) x < ε
  rw [dist_eq_norm, ← hx, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact lt_of_le_of_lt ((inv_mul_le_iff₀ hp).mpr hu) (half_lt_self hε)
