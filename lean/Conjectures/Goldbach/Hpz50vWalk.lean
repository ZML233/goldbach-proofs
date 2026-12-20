import Mathlib

theorem Conjectures.Goldbach.Hpz50vWalk : (by
  classical
  exact
    ∀ (P : Finset ℕ) (K : ℕ → ℕ → ℝ) (u : ℕ → ℕ → ℝ) (R : ℝ) (h : ℕ),
      0 < R → 0 < h → (∀ i ∈ P, ∀ j ∈ P, 0 ≤ K i j) →
      (∀ i ∈ P, u 0 i = 1) →
      (∀ t < h, ∀ i ∈ P, u (t+1) i = ∑ j ∈ P, K i j * u t j) →
      (∀ i ∈ P, u h i ≤ R^h) →
      ∃ w : ℕ → ℝ, ∀ i ∈ P, 0 < w i ∧ (∑ j ∈ P, K i j * w j) ≤ R * w i) := by
  classical
  intro P K u R h hR hh hK h0 hstep hlast
  have hu : ∀ t ≤ h, ∀ i ∈ P, 0 ≤ u t i := by
    intro t
    induction t with
    | zero => intro _ i hi; rw [h0 i hi]; exact zero_le_one
    | succ t ih =>
      intro ht i hi
      rw [hstep t ht i hi]
      exact Finset.sum_nonneg fun j hj => mul_nonneg (hK i hi j hj) (ih (by omega) j hj)
  let v := fun t i => u t i / R^t
  refine ⟨fun i => ∑ t ∈ Finset.range h, v t i, ?_⟩
  intro i hi
  have hv : v 0 i = 1 := by simp [v,h0 i hi]
  constructor
  · apply Finset.sum_pos'
    · exact fun t ht => div_nonneg (hu t (Finset.mem_range.mp ht).le i hi) (by positivity)
    · exact ⟨0, Finset.mem_range.mpr hh, by rw [hv]; exact zero_lt_one⟩
  · have hend : v h i ≤ v 0 i := by
      rw [hv]
      exact (div_le_one (by positivity : 0 < R^h)).mpr (hlast i hi)
    have ht := Finset.sum_range_succ' (fun t => v t i) h
    rw [Finset.sum_range_succ] at ht
    calc
      _ = ∑ t ∈ Finset.range h, ∑ j ∈ P, K i j * v t j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = R * ∑ t ∈ Finset.range h, v (t+1) i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t hth
        unfold v
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, ← hstep t (Finset.mem_range.mp hth) i hi, pow_succ]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ht,hend]) hR.le
