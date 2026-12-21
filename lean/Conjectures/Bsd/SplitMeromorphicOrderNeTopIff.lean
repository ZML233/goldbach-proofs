import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderNeTopIff : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), MeromorphicAt f z → (meromorphicOrderAt f z ≠ ⊤ ↔ ∀ᶠ x in nhdsWithin z {z}ᶜ, f x ≠ 0)) := by
  classical
  intro f z hf
  exact meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf
