import Mathlib

theorem Conjectures.Bsd.SplitTrailingCoeffNeZero : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), MeromorphicAt f z → meromorphicOrderAt f z ≠ ⊤ → meromorphicTrailingCoeffAt f z ≠ 0) := by
  classical
  intro f z hf h
  exact hf.meromorphicTrailingCoeffAt_ne_zero h
