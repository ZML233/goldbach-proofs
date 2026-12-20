import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace EHP
theorem nonnegative_cauchy_sum {ι : Type*} (a b : ι → ℝ) (H A : ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable (fun i => (a i)^2)) (hb : Summable (fun i => (b i)^2))
    (hH : 0 ≤ H) (hA : 0 ≤ A)
    (haH : (∑' i, (a i)^2) ≤ H^2) (hbA : (∑' i, (b i)^2) ≤ A^2) :
    Summable (fun i => a i*b i) ∧ (∑' i, a i*b i) ≤ H*A := by
  have hbound (s : Finset ι) : (∑ i ∈ s, a i*b i) ≤ H*A := by
    have haS : Real.sqrt (∑ i ∈ s, (a i)^2) ≤ H := by
      have hh := Real.sqrt_le_sqrt ((ha.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans haH)
      simpa only [Real.sqrt_sq hH] using hh
    have hbS : Real.sqrt (∑ i ∈ s, (b i)^2) ≤ A := by
      have hh := Real.sqrt_le_sqrt ((hb.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans hbA)
      simpa only [Real.sqrt_sq hA] using hh
    exact (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans
      (mul_le_mul haS hbS (Real.sqrt_nonneg _) hH)
  have hnonneg (i : ι) : 0 ≤ a i*b i := mul_nonneg (ha0 i) (hb0 i)
  have hs := summable_of_sum_le hnonneg hbound
  exact ⟨hs, hs.tsum_le_of_sum_le hbound⟩
end EHP
