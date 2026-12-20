import Mathlib
open Finset
set_option maxHeartbeats 1400000 in
theorem Conjectures.Goldbach.Hpz30mCubic : (by
  classical
  exact
    ∀ (I : Finset ℕ) (m : ℕ → ℤ) (l k H C : ℤ),
      0 ≤ C → (∀ i ∈ I, l ≤ m i ∧ m i ≤ H) →
      (∀ x : ℤ, l ≤ x → x ≤ k → (H-x)*(k+1-x)*(x-l) ≤ C) →
      (∑ i ∈ I, m i*(m i-1)*(m i-2)) +
      (2-H-k-l)*(∑ i ∈ I, m i*(m i-1)) +
      (H*k-k+l*(H+k))*(∑ i ∈ I, m i) -
      H*(k+1)*l*(I.card : ℤ) ≤ C*((I.filter fun i => m i ≤ k).card : ℤ)) := by
  classical
  intro I m l k H C _ bounds bound
  let f := fun x => (H-x)*(k+1-x)*(x-l)
  have eq (x : ℤ) : x*(x-1)*(x-2) + (2-H-k-l)*(x*(x-1)) +
      (H*k-k+l*(H+k))*x - H*(k+1)*l = f x := by unfold f; ring
  have pt (i) (hi : i ∈ I) : f (m i) ≤ if m i ≤ k then C else 0 := by
    obtain ⟨a,b⟩ := bounds i hi
    split
    · exact bound _ a ‹m i ≤ k›
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b) (by omega)) (sub_nonneg.mpr a)
  have z := sum_le_sum pt
  rw [← sum_filter] at z
  simp_rw [← eq] at z
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at z
  simpa [mul_comm] using z
