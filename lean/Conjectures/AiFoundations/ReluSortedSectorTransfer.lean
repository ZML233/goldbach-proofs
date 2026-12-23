import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Basic.Real.Basic

theorem Conjectures.AiFoundations.ReluSortedSectorTransfer : (by
  classical
  exact
    ∀ n : ℕ, 0 < n → ∀ f : (Fin n → ℝ) → ℝ,
    (∀ x, ∀ σ : Equiv.Perm (Fin n), f (x ∘ σ) = f x) →
    (∀ x, Monotone x → ∃ i, (∀ j, x j ≤ x i) ∧ f x = x i) →
    ∀ x, ∃ i, (∀ j, x j ≤ x i) ∧ f x = x i) := by
  intro n _ f perm sorted x
  obtain ⟨i,m,e⟩ := sorted _ (Tuple.monotone_sort x)
  refine ⟨Tuple.sort x i, ?_, (perm x (Tuple.sort x)).symm.trans e⟩
  intro j
  obtain ⟨k,rfl⟩ := (Tuple.sort x).surjective j
  exact m k
