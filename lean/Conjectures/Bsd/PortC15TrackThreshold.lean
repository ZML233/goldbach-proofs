import Mathlib

theorem Conjectures.Bsd.PortC15TrackThreshold : (by
  classical
  exact
    ∀ (k : ℕ) (R C : ℝ), 0 < k → 0 < R →
      ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ m : Fin k → ℕ, (∀ i, m i ≤ 2*n) →
        (∑ i, R * (m i:ℝ)) + C < 10 * (k:ℝ) * R * (n:ℝ)) := by
  intro k R C hk hR
  have hpos : 0 < 8 * (k : ℝ) * R := by positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (C / (8 * (k : ℝ) * R))
  refine ⟨B, ?_⟩
  intro n hn m hm
  have hC := (div_lt_iff₀ hpos).mp (hB.trans_le (Nat.cast_le.mpr hn))
  calc
    _ ≤ (∑ _ : Fin k, R * (2 * (n : ℝ))) + C := by
      gcongr with i
      exact_mod_cast hm i
    _ < _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
