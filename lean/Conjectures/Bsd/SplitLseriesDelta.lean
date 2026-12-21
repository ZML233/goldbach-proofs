import Mathlib

theorem Conjectures.Bsd.SplitLseriesDelta : (by classical exact ∀ s : ℂ, LSeries (fun n : ℕ => if n = 1 then (1 : ℂ) else 0) s = 1) := by
  intro s
  rw [LSeries, tsum_eq_single 1]
  · simp [LSeries.term]
  · intro n hn
    simp [LSeries.term, hn]
