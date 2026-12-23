import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.BigOperators

theorem Conjectures.AiFoundations.ReluConeActive : (by
  classical
  exact
    ∀ n m : ℕ, ∀ F : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ v : Fin m → Fin n → ℝ,
    (∀ i, 0 ≤ F (v i)) → ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) →
    max 0 (F (∑ i, t i • v i)) = ∑ i, t i * F (v i)) := by
  intro n m F v hv t ht
  simp only [map_sum, map_smul, smul_eq_mul]
  exact max_eq_right (Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (hv i))
