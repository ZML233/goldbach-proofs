import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.AiFoundations.ReluSortedRayExpansion : (by
  classical
  exact
    ∀ n : ℕ, ∀ x : Fin n → ℝ, Monotone x → (∀ i, 0 ≤ x i) →
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ j, x j = ∑ i ∈ Finset.Iic j, c i) := by
  intro n x hx hnn
  cases n with
  | zero => exact ⟨x, hnn, fun j => Fin.elim0 j⟩
  | succ n =>
    let c : Fin (n + 1) → ℝ := Fin.cases (x 0) (fun i => x i.succ - x i.castSucc)
    refine ⟨c, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hnn 0
      | succ k => exact sub_nonneg.mpr (hx (Fin.castSucc_le_succ k))
    · intro j
      induction j using Fin.induction with
      | zero =>
        have e : Finset.Iic (0 : Fin (n + 1)) = {0} := by ext i; simp
        rw [e, Finset.sum_singleton]
        rfl
      | succ k ih =>
        have e : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
          ext i
          simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
          omega
        rw [e, Finset.sum_insert (by simp), ← ih]
        simp [c]
