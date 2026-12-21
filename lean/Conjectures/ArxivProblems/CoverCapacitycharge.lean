import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

theorem Conjectures.ArxivProblems.CoverCapacitycharge : (∀ n : ℕ,
letI := Classical.propDecidable
∀ (k s t : ℕ) (v f c : Fin n → ℕ), 1 ≤ k →
(∀ i, 1 ≤ v i ∧ v i ≤ f i) →
s+t+(∑ i, (f i+c i)/2) ≤ k-1 →
s+t+(∑ i, (v i-1+c i)) ≤ 2*(k-1)) := by
  intro n k s t v f c _ hv h
  have e : (∑ i, (v i - 1 + c i)) ≤ 2 * (∑ i, (f i + c i)/2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    specialize hv i
    omega
  omega

