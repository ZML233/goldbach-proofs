import Mathlib.NumberTheory.LSeries.Basic

theorem Conjectures.Bsd.SplitLseriesHasSumCongr : by classical exact ∀ (f g : ℕ → ℂ) (s a : ℂ), (∀ n, n ≠ 0 → f n = g n) → (LSeriesHasSum f s a ↔ LSeriesHasSum g s a) := by
  intro f g s a h
  exact LSeriesHasSum_congr s a (fun {n} => h n)
