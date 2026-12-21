import Mathlib

theorem Conjectures.Bsd.SplitHasProdInvNonzero : (by classical exact ∀ (f : ℕ → ℂ) (a : ℂ), HasProd f a → a ≠ 0 → HasProd (fun n => (f n)⁻¹) a⁻¹) := by
  intro f a h ha
  exact h.inv₀ ha
