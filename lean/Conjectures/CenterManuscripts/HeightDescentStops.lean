import Mathlib

theorem Conjectures.CenterManuscripts.HeightDescentStops : (by
  classical
  exact ∀ (X : Type) (H : X → ℝ) (step : X → X) (M : ℝ), (∀ x, 0 ≤ H x) → (∀ x, M + 1 < H x → H (step x) + 1/2 < H x) → ∀ x, ∃ n : ℕ, H (step^[n] x) ≤ M + 1) := by
  intro X H step M nonneg drop x
  by_contra! high
  have drift (n : ℕ) : H (step^[n] x) + (n : ℝ) / 2 ≤ H x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      linarith only [ih, drop _ (high n)]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * H x)
  linarith only [hn, drift n, nonneg (step^[n] x)]
