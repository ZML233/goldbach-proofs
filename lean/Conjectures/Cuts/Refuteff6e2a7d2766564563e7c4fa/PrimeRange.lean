import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.PrimeWeights

namespace GN06.ColumnGraph.PrimeWeights

/-- All nonzero prime weights in a band lie between the same positive
quantity and three times that quantity. -/
theorem comparable {M X : ℕ} (hM : 0 < M) (hX : 4 ≤ X) :
    ∃ w : ℝ, 0 < w ∧ ∀ z : ℤ, inBand X z → F M z ≠ 0 →
      w ≤ F M z ∧ F M z ≤ 3*w := by
  let c := (M.totient : ℝ) / M
  let u := (X:ℝ) / 2
  have hc : 0 < c :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)) (Nat.cast_pos.mpr hM)
  have hu : 2 ≤ u := by
    have h : (4:ℝ) ≤ X := by exact_mod_cast hX
    unfold u
    linarith
  have hu' : 1 < u := by linarith
  have hpos := zero_lt_one.trans hu'
  have hcube : 4*u ≤ u^3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hpos.le
  refine ⟨c * Real.log u, mul_pos hc (Real.log_pos hu'), ?_⟩
  intro z hz hn
  have hp : z.toNat.Prime := by
    by_contra h
    exact hn (ite_eq_right h)
  obtain ⟨hlo,hhi⟩ := hz
  have h₁ : (X:ℝ) ≤ 2*z.toNat := by exact_mod_cast (show X ≤ 2*z.toNat by omega)
  have h₂ : (z.toNat:ℝ) ≤ 2*X := by exact_mod_cast (show z.toNat ≤ 2*X by omega)
  have hl : u ≤ z.toNat := by unfold u; linarith
  have hr : (z.toNat:ℝ) ≤ u^3 := by
    apply le_trans _ hcube
    unfold u
    linarith
  rw [F, ite_eq_left hp]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_log hpos hl) hc.le, ?_⟩
  calc
    _ ≤ c * Real.log (u^3) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (hpos.trans_le hl) hr) hc.le
    _ = 3 * (c * Real.log u) := by rw [Real.log_pow, Nat.cast_ofNat]; ring

end GN06.ColumnGraph.PrimeWeights
