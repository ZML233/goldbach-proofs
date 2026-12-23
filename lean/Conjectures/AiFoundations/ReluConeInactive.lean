import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.BigOperators

theorem Conjectures.AiFoundations.ReluConeInactive : (by
  classical
  exact
    ∀ n m : ℕ, ∀ F : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ v : Fin m → Fin n → ℝ,
    (∀ i, F (v i) ≤ 0) → ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) →
    max 0 (F (∑ i, t i • v i)) = 0) := by
  intro n m F v hv t ht
  simp only [map_sum, map_smul, smul_eq_mul]
  exact max_eq_left (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ht i) (hv i))
