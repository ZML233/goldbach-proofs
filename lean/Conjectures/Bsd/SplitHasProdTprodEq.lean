import Mathlib

theorem Conjectures.Bsd.SplitHasProdTprodEq : (by classical exact ∀ (f : ℕ → ℂ) (a : ℂ), HasProd f a → (∏' n : ℕ, f n) = a) := by
  classical
  intro f a h
  exact h.tprod_eq
