import Mathlib

theorem Conjectures.Bsd.SplitLseriesAddSummable : (by classical exact ∀ (f g : ℕ → ℂ) (s : ℂ), LSeriesSummable f s → LSeriesSummable g s → LSeries (fun n => f n + g n) s = LSeries f s + LSeries g s) := by
  classical
  intro f g s hf hg
  exact LSeries_add hf hg
