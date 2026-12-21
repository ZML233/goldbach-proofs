import Mathlib

theorem Conjectures.Bsd.SplitLseriesNeg : (by classical exact ∀ (f : ℕ → ℂ) (s : ℂ), LSeries (fun n => - f n) s = - LSeries f s) := by
  intro f s
  unfold LSeries
  rw [← tsum_neg]
  congr 1
  ext n
  simp only [LSeries.term]
  split_ifs <;> simp [neg_div]
