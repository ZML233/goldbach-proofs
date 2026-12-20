import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz46vWalk : (by
  classical
  exact
    ∀ (V : Finset ℕ) (A B : ℕ → ℕ → ℚ) (f : ℕ → Bool),
      let ok := fun K : ℕ → ℕ → ℚ => ∀ x ∈ V, (∀ y ∈ V, 0 ≤ K x y) ∧
        (∑ y ∈ V, K x y) = 1 ∧ (∑ y ∈ V, K y x) = 1
      ok A → ok B →
      (∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V,
        ((if f x ≠ f z then A x y * B y z else 0) +
        (if f x = f y ∧ f y = f z then 2 * A x y * B y z else 0))) =
        ∑ x ∈ V, ∑ y ∈ V, if f x = f y then A x y + B x y else 0) := by
  classical
  intro V A B f ok ha hb
  have e (x y z : ℕ) :
      ((if f x ≠ f z then A x y * B y z else 0) +
        (if f x = f y ∧ f y = f z then 2 * A x y * B y z else 0)) =
      (if f x = f y then A x y else 0) * B y z +
        A x y * (if f y = f z then B y z else 0) := by
    cases f x <;> cases f y <;> cases f z <;> simp <;> ring
  have q (x y : ℕ) : (if f x = f y then A x y + B x y else 0) =
      (if f x = f y then A x y else 0) + (if f x = f y then B x y else 0) := by split <;> simp
  simp only [e,q,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y hy
    rw [← Finset.mul_sum,(hb y hy).2.1,mul_one]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_mul,(ha y hy).2.2,one_mul]
