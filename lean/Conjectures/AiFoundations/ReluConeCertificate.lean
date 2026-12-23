import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.BigOperators

theorem Conjectures.AiFoundations.ReluConeCertificate : (by
  classical
  exact
    ∀ n m p : ℕ, ∀ F : Fin p → (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ v : Fin m → Fin n → ℝ, ∀ a b : Fin p → ℝ,
    (∀ j i, 0 ≤ F j (v i)) →
    let f := fun (c : Fin p → ℝ) (x : Fin n → ℝ) => ∑ j, c j * max 0 (F j x)
    (∀ i, f a (v i) = f b (v i)) → ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) →
    f a (∑ i, t i • v i) = f b (∑ i, t i • v i)) := by
  intro n m p F v a b h f hfg t ht
  have expand (c : Fin p → ℝ) :
      f c (∑ i, t i • v i) = ∑ i, t i * f c (v i) := by
    dsimp [f]
    simp only [map_sum, map_smul, smul_eq_mul]
    have pos (j : Fin p) : 0 ≤ ∑ i, t i * F j (v i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (h j i)
    simp only [max_eq_right (pos _), max_eq_right (h _ _), Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [expand, expand]
  exact Finset.sum_congr rfl fun i _ => congrArg (t i * ·) (hfg i)
