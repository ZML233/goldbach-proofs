import Mathlib

-- Source: OpenAI math family 386 (BSD closure), OAI/NumberTheory/BSD/RADCOM/C13/Sparse.lean:64-75,
-- C13.Conservation.nat_slope_nonpos (Apache-2.0).

theorem Conjectures.Goldbach.BsdClosureRadcomConservationNatSlope : (by classical exact ∀ (F : ℕ → ℝ), (∀ n : ℕ, F (n + 1) + F (n + 1) ≤ F n + F (n + 2)) → (∃ C : ℝ, ∀ n : ℕ, F n ≤ C) → F 1 ≤ F 0) := by
  intro F hconv hbdd
  let d : ℝ := F 1 - F 0
  have hstep : ∀ n : ℕ, F (n + 1) - F n ≥ d := by
    intro n
    induction n with
    | zero => simp [d]
    | succ n ih =>
        have hc := hconv n
        linarith
  have hlin : ∀ n : ℕ, F n ≥ F 0 + (n : ℝ) * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hs := hstep n
        push_cast
        nlinarith
  rcases hbdd with ⟨C, hC⟩
  by_contra hnot
  have hd : 0 < d := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - F 0) / d)
  have hbig : F 0 + (n : ℝ) * d > C := by
    have hn' : C - F 0 < (n : ℝ) * d := by
      have := mul_lt_mul_of_pos_right hn hd
      field_simp at this
      linarith
    linarith
  linarith [hlin n, hC n]
