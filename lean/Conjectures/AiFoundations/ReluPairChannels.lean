import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.AiFoundations.ReluPairChannels : (by
  classical
  exact
    ∀ x y : ℝ, max x y = max 0 (x-y) + max 0 y - max 0 (-y)) := by
  intro x y
  rcases le_total x y with h | h <;> rcases le_total y 0 with hy | hy <;>
    simp only [max_def] <;> split_ifs <;> linarith
