import Mathlib.NumberTheory.LSeries.Basic

theorem Conjectures.Bsd.SplitLseriesSummableCongr : by classical exact ∀ (f g : ℕ → ℂ) (s : ℂ), (∀ n, n ≠ 0 → f n = g n) → (LSeriesSummable f s ↔ LSeriesSummable g s) := by
  intro f g s h
  exact LSeriesSummable_congr s (fun {n} => h n)
