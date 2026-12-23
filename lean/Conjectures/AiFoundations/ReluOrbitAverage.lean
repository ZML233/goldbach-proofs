import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem Conjectures.AiFoundations.ReluOrbitAverage : (by
  classical
  exact
    ∀ n m : ℕ, ∀ F : Fin m → (Fin n → ℝ) → ℝ, ∀ a : Fin m → ℝ,
    (∀ x, ∃ i, (∀ j, x j ≤ x i) ∧ (∑ k, a k * F k x) = x i) →
    ∀ x, ∃ i, (∀ j, x j ≤ x i) ∧
    (∑ k, a k * ((∑ σ : Equiv.Perm (Fin n), F k (x ∘ σ)) / Fintype.card (Equiv.Perm (Fin n)))) = x i) := by
  intro n m F a h x
  obtain ⟨i, hi, _⟩ := h x
  have eq (σ : Equiv.Perm (Fin n)) : (∑ k, a k * F k (x ∘ σ)) = x i := by
    obtain ⟨j, hj, he⟩ := h (x ∘ σ)
    rw [he]
    apply le_antisymm (hi (σ j))
    simpa using hj (σ.symm i)
  refine ⟨i, hi, ?_⟩
  simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  exact mul_div_cancel_left₀ _ hn
