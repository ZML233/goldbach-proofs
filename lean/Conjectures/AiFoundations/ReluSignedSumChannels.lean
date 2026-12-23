import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.AiFoundations.ReluSignedSumChannels : (by
  classical
  exact
    ∀ n p : ℕ, ∀ a b : Fin p → Fin n, ∀ u : Fin p → ℝ, ∀ x : Fin n → ℝ,
    (∑ i, u i * max (x (a i)) (x (b i))) =
    (∑ i, u i * max 0 (x (a i)-x (b i))) + (∑ i, u i * max 0 (x (b i))) - ∑ i, u i * max 0 (-x (b i))) := by
  intro n p a b u x
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, ← mul_sub]
  congr 1
  generalize x (a i) = z
  generalize x (b i) = y
  simp only [max_def]
  split_ifs <;> linarith
