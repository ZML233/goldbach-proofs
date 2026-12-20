import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz51sDepth : (by
  classical
  exact
    ∀ (T : Finset ℕ) (w : ℕ → ℕ) (c r : ℕ → ℝ) (b : ℕ) (R : ℝ),
      (∀ i ∈ T, 0 ≤ r i) →
      2*b < (∑ i ∈ T.filter (fun i => r i ≤ R), w i) →
      let ok := fun x : ℝ => (∑ i ∈ T.filter (fun i => r i < |x-c i|), w i) ≤ b
      ∀ x y, ok x → ok y → |x-y| ≤ 2*R) := by
  classical
  intro T w c r b R _ h ok x y hx hy
  by_contra! hxy
  unfold ok at hx hy
  simp only [Finset.sum_filter] at h hx hy
  have hle : (∑ i ∈ T, if r i ≤ R then w i else 0) ≤
      (∑ i ∈ T, if r i < |x-c i| then w i else 0) +
      (∑ i ∈ T, if r i < |y-c i| then w i else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have u := abs_sub_le x (c i) y
    rw [abs_sub_comm (c i) y] at u
    split
    · rename_i hr
      by_cases ha : r i < |x-c i|
      · rw [ite_eq_left ha]
        omega
      · have hb : r i < |y-c i| := by linarith
        rw [ite_eq_left hb]
        omega
    · exact Nat.zero_le _
  omega
