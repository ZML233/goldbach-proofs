import Mathlib

theorem Conjectures.Bsd.ClosureTendstoAvg : (by classical exact ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℕ → E) (r : ℝ), (∀ i : ℕ, ‖f i‖ ≤ r) → Filter.Tendsto (fun n : ℕ => ((4 : ℝ) ^ n)⁻¹ • ∑ i ∈ Finset.Ico (4 ^ n) (2 * 4 ^ n), f i) (Filter.hyperfilter ℕ : Filter ℕ) (nhds (Filter.limUnder (Filter.hyperfilter ℕ : Filter ℕ) (fun n : ℕ => ((4 : ℝ) ^ n)⁻¹ • ∑ i ∈ Finset.Ico (4 ^ n) (2 * 4 ^ n), f i)))) := by
  intro E _ _ _ f r hf
  let g (n : ℕ) := ((4 : ℝ) ^ n)⁻¹ • ∑ i ∈ Finset.Ico (4 ^ n) (2 * 4 ^ n), f i
  let U := Filter.hyperfilter ℕ
  have mem : Metric.closedBall (0 : E) r ∈ U.map g := by
    change ∀ᶠ n in (U : Filter ℕ), g n ∈ Metric.closedBall (0 : E) r
    apply Filter.Eventually.of_forall
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (fun i _ => hf i)) (by positivity)).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, two_mul, Nat.add_sub_cancel, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : E) r).ultrafilter_le_nhds' _ mem
  have ht : Filter.Tendsto g (U : Filter ℕ) (nhds x) := hx
  change Filter.Tendsto g (U : Filter ℕ) (nhds (Filter.limUnder (U : Filter ℕ) g))
  rwa [ht.limUnder_eq]
