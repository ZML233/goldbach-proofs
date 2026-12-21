import Mathlib

theorem Conjectures.Bsd.SplitHasProdUnique : (by classical exact ∀ (f : ℕ → ℂ) (a b : ℂ), HasProd f a → HasProd f b → a = b) := by
  intro f a b ha hb
  exact ha.unique hb
