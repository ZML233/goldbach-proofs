import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.Hpz46aMirror : (by
  classical
  exact
    ∀ (n x y : ℕ), 0 < n → x ≤ 2*n → y ≤ 2*n →
      let r := fun t z : ℕ => (if t < z then (1 : ℤ) else 0) +
        (if 2*n-t ≤ z then (1 : ℤ) else 0)
      (∑ t ∈ Finset.range n, |2 - r t x - r t y|) =
        |2 * (n : ℤ) - (x : ℤ) - (y : ℤ)|) := by
  classical
  intro n x y _ hx hy r
  have tot (z : ℕ) (hz : z ≤ 2*n) : ∑ t ∈ Finset.range n, r t z = (z : ℤ) := by
    have e : (Finset.range n).filter (fun t => t < z) = Finset.range (min n z) := by
      ext; simp only [Finset.mem_filter,Finset.mem_range]; omega
    have f : (Finset.range n).filter (fun t => 2*n-t ≤ z) = Finset.Ico (2*n-z) n := by
      ext; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]; omega
    simp only [r,Finset.sum_add_distrib,Finset.sum_boole,e,f,Finset.card_range,Nat.card_Ico]
    omega
  have a : (∑ t ∈ Finset.range n, (2 - r t x - r t y)) = 2 * (n : ℤ) - x - y := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, tot x hx,tot y hy,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  rw [← a]
  by_cases h : x+y ≤ 2*n
  · have b (t) (ht : t ∈ Finset.range n) : 0 ≤ 2 - r t x - r t y := by
      rw [Finset.mem_range] at ht
      unfold r
      split_ifs <;> omega
    rw [abs_of_nonneg (Finset.sum_nonneg b)]
    exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (b i hi)
  · have b (t) (ht : t ∈ Finset.range n) : 2 - r t x - r t y ≤ 0 := by
      rw [Finset.mem_range] at ht
      unfold r
      split_ifs <;> omega
    rw [abs_of_nonpos (Finset.sum_nonpos b), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => abs_of_nonpos (b i hi)
