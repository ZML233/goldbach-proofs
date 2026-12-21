import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderTendstoNz : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), MeromorphicAt f z → ((∃ c : ℂ, c ≠ 0 ∧ Filter.Tendsto f (nhdsWithin z {z}ᶜ) (nhds c)) ↔ meromorphicOrderAt f z = 0)) := by
  classical
  intro f z hf
  exact tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hf
