import Mathlib

theorem Conjectures.Bsd.SplitLseriesCongr : (by classical exact ∀ (f g : ℕ → ℂ) (s : ℂ), (∀ n, n ≠ 0 → f n = g n) → LSeries f s = LSeries g s) := by
  intro f g s h
  unfold LSeries
  congr 1
  ext n
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp [LSeries.term, hn, h n hn]
