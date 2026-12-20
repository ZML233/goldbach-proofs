import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz51sTail : (by
  classical
  exact
    ∀ (n : ℕ) (S : Finset ℕ) (D : ℕ → Finset ℕ) (w e r : ℕ → ℝ),
      Monotone r → 0 ≤ r 0 →
      (∀ s ∈ S, 0 ≤ w s ∧ D s ⊆ Finset.range n ∧
        ∀ j ≤ n, (∀ i ∈ D s, i < j) → |e s| ≤ 2*r j) →
      (∑ s ∈ S, w s * |e s|) ≤ 2*r 0 * (∑ s ∈ S, w s) +
        ∑ i ∈ Finset.range n, 2*(r (i+1)-r 0) * (∑ s ∈ S.filter (fun s => i ∈ D s), w s)) := by
  classical
  intro n S D w e r hm _ h
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range n), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s hs
  obtain ⟨hw, hd, he⟩ := h s hs
  by_cases hne : (D s).Nonempty
  · let k := (D s).max' hne
    have hk : k ∈ D s := Finset.max'_mem _ _
    have kn := Finset.mem_range.mp (hd hk)
    have he' := he (k+1) kn (fun i hi => Nat.lt_succ_of_le (Finset.le_max' _ i hi))
    have u := Finset.single_le_sum
      (f := fun i => 2 * (r (i+1)-r 0) * (if i ∈ D s then w s else 0))
      (fun i _ => mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hm (Nat.zero_le _))))
        (by split <;> simp [hw])) (hd hk)
    rw [ite_eq_left hk] at u
    linarith only [u, mul_le_mul_of_nonneg_left he' hw]
  · have hd' := Finset.not_nonempty_iff_eq_empty.mp hne
    have u := he 0 (Nat.zero_le _) (by simp [hd'])
    simp only [hd', Finset.notMem_empty, ite_false, mul_zero, Finset.sum_const_zero, add_zero]
    rw [mul_comm (2 * r 0)]
    exact mul_le_mul_of_nonneg_left u hw
