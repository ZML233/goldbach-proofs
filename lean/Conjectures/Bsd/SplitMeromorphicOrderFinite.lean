import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderFinite : (by classical exact ∀ (f : ℂ → ℂ), Meromorphic f → (∀ᶠ z in nhds (2 : ℂ), f z ≠ 0) → ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤) := by
  intro f hf hn
  apply hf.exists_meromorphicOrderAt_ne_top_iff_forall.mp
  exact ⟨2, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf 2)).mpr
    (hn.filter_mono nhdsWithin_le_nhds)⟩
