import Mathlib

theorem Conjectures.Bsd.SplitLseriesSummableCongrEventually : (by classical exact ∀ (f g : ℕ → ℂ) (s : ℂ), f =ᶠ[Filter.atTop] g → (LSeriesSummable f s ↔ LSeriesSummable g s)) := by
  intro f g s hfg
  have hterm : LSeries.term f s =ᶠ[Filter.atTop] LSeries.term g s := by
    filter_upwards [hfg] with n hn
    simp [LSeries.term, hn]
  exact summable_congr_atTop hterm
