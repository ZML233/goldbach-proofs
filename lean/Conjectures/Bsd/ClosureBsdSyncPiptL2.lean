import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt


theorem Conjectures.Bsd.ClosureBsdSyncPiptL2 : (by classical exact ∀ {J : Type*} [Fintype J] [Nonempty J] {a b c : J → ℝ} (ha : ∀ j, 0 ≤ a j) (h : ∀ j, a j ≤ b j + c j), √(Finset.expect Finset.univ (fun j => a j ^ 2)) ≤ √(Finset.expect Finset.univ (fun j => b j ^ 2)) + √(Finset.expect Finset.univ (fun j => c j ^ 2))) := by
  intro J _ _ a b c ha h
  let A (z : J → ℝ) := Finset.expect Finset.univ (fun j => z j ^ 2)
  have hp (z) : 0 ≤ A z := Finset.expect_nonneg fun j _ => sq_nonneg _
  have cs (z : J → ℝ) :
      Finset.expect Finset.univ (fun j => a j * z j) ≤ √(A a) * √(A z) := by
    rw [← Real.sqrt_mul (hp a)]
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.expect_mul_sq_le_sq_mul_sq _ a z))
  have le : A a ≤ Finset.expect Finset.univ (fun j => a j * b j + a j * c j) := by
    apply Finset.expect_le_expect
    intro j _
    rw [sq,← mul_add]
    exact mul_le_mul_of_nonneg_left (h _) (ha _)
  rw [Finset.expect_add_distrib] at le
  have hh := le.trans (add_le_add (cs b) (cs c))
  rw [← mul_add] at hh
  have q := (Real.mul_self_sqrt (hp a)).trans_le hh
  change √(A a) ≤ √(A b) + √(A c)
  by_contra! hn
  have hh' : 0 < √(A a) := lt_of_le_of_lt (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hn
  exact (not_lt.mpr q) (mul_lt_mul_of_pos_left hn hh')
