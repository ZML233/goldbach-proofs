import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz49aDefect : (by
  classical
  exact
    ∀ (S A : Finset ℕ) (w : ℕ → ℤ) (t : ℤ), A ⊆ S →
      (∑ x ∈ A, w x) - t * (A.card : ℤ) + (∑ x ∈ S, max (t - w x) 0) =
      (∑ x ∈ S \ A, max (t - w x) 0) + ∑ x ∈ A, max (w x - t) 0) := by
  classical
  intro S A w t hAS
  have hAterm : (∑ x ∈ A, w x) - t * (A.card : ℤ) = ∑ x ∈ A, (w x - t) := by
    rw [Finset.sum_sub_distrib]
    have hc : ∑ x ∈ A, t = t * (A.card : ℤ) := by
      rw [Finset.sum_const]
      simp [nsmul_eq_mul]
      ring
    rw [hc]
  have hSsplit : ∑ x ∈ S, max (t - w x) 0 =
      (∑ x ∈ S \ A, max (t - w x) 0) + ∑ x ∈ A, max (t - w x) 0 :=
    (Finset.sum_sdiff hAS (f := fun x => max (t - w x) 0)).symm
  have hpoint : ∀ x : ℕ, (w x - t) + max (t - w x) 0 = max (w x - t) 0 := by
    intro x
    rw [max_def, max_def]
    split_ifs <;> omega
  calc
    (∑ x ∈ A, w x) - t * (A.card : ℤ) + ∑ x ∈ S, max (t - w x) 0
        = ∑ x ∈ A, (w x - t) + ∑ x ∈ S, max (t - w x) 0 := by rw [hAterm]
    _ = (∑ x ∈ A, (w x - t) + ∑ x ∈ A, max (t - w x) 0) +
          ∑ x ∈ S \ A, max (t - w x) 0 := by
          rw [hSsplit]
          ring
    _ = ∑ x ∈ A, ((w x - t) + max (t - w x) 0) +
          ∑ x ∈ S \ A, max (t - w x) 0 := by rw [Finset.sum_add_distrib]
    _ = ∑ x ∈ A, max (w x - t) 0 + ∑ x ∈ S \ A, max (t - w x) 0 := by
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          exact hpoint x
    _ = ∑ x ∈ S \ A, max (t - w x) 0 + ∑ x ∈ A, max (w x - t) 0 := by
          rw [add_comm]
