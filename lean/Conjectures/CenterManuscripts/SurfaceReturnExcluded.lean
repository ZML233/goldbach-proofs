import Mathlib

theorem Conjectures.CenterManuscripts.SurfaceReturnExcluded : (by
  classical
  exact ∀ (h : ℕ → ℝ) (L : ℕ) (b B C : ℝ), 0 < L → 1 ≤ b → B+1 ≤ (2*b)^L → C < h 0 → 0 ≤ C → (∀ i < L, 2*b*h i < h (i+1)) → B*h 0+C < h L) := by
  classical
  intro h L b B C hL hb hB hC hC0 hstep
  have hbpos : 0 < 2 * b := by linarith
  have h0pos : 0 < h 0 := by linarith
  have hge : ∀ n, n ≤ L → (2*b)^n * h 0 ≤ h n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hnL : n < L := by omega
      have ih' := ih (by omega)
      have hs := hstep n hnL
      calc (2*b)^(n+1) * h 0 = (2*b) * ((2*b)^n * h 0) := by rw [pow_succ]; ring
        _ ≤ (2*b) * h n := mul_le_mul_of_nonneg_left ih' hbpos.le
        _ ≤ h (n+1) := le_of_lt hs
  have hBL : B * h 0 + h 0 ≤ (2*b)^L * h 0 := by
    calc B * h 0 + h 0 = (B + 1) * h 0 := by ring
      _ ≤ (2*b)^L * h 0 := mul_le_mul_of_nonneg_right hB h0pos.le
  have hCL : B * h 0 + C < B * h 0 + h 0 := by linarith
  exact lt_of_lt_of_le (lt_of_lt_of_le hCL hBL) (hge L le_rfl)
