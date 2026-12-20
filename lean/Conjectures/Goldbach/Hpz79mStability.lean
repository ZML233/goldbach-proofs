import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz79mStability : (by
  classical
  exact
    ∀ (n : ℕ) (w b s t : ℕ → ℝ), s n = 0 →
    (∀ i < n, 0 < w i ∧ s (i+1) ≤ s i ∧
      b i ≤ ∑ j ∈ Finset.range (i+1), w j * s j ∧
      (s (i+1) < s i → b i = ∑ j ∈ Finset.range (i+1), w j * s j) ∧
      b i ≤ ∑ j ∈ Finset.range (i+1), w j * t j) →
    (∑ i ∈ Finset.range n, w i * (s i)^2) +
      (∑ i ∈ Finset.range n, w i * (t i - s i)^2) ≤
      ∑ i ∈ Finset.range n, w i * (t i)^2) := by
  classical
  intro n w b s t sn H
  let D := fun k => (∑ i ∈ Finset.range k, w i*t i) - (∑ i ∈ Finset.range k, w i*s i)
  have aux (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range k, w i*(s i)^2) +
      (∑ i ∈ Finset.range k, w i*(t i-s i)^2) + 2*s k*D k ≤
        ∑ i ∈ Finset.range k, w i*(t i)^2 := by
    induction k with
    | zero => simp [D]
    | succ k ih =>
      obtain ⟨_,le,_,eq,fe⟩ := H k hk
      have p : 0 ≤ (s k-s (k+1))*D (k+1) := by
        rcases le.eq_or_lt with h|h
        · rw [h,sub_self,zero_mul]
        · exact mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ((eq h).symm.le.trans fe))
      have e : D (k+1) = D k+w k*t k-w k*s k := by
        simp only [D,Finset.sum_range_succ]
        ring
      rw [e] at p
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,e]
      linarith only [p,ih (by omega)]
  simpa [sn] using aux n le_rfl
