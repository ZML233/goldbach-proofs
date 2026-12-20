import Mathlib

theorem Conjectures.Goldbach.Hpk18aFlowCharge : (by
  classical
  exact
    ∀ (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (A : Finset ℕ),
    E ⊆ V ×ˢ V → A ⊆ V →
    let Q := fun f : ℕ → ℤ => ∑ e ∈ E, (f e.1 - f e.2)^2
    let D := fun (p : ℕ × ℕ → ℤ) (i : ℕ) =>
      (∑ e ∈ E, if e.1 = i then p e else 0) - (∑ e ∈ E, if e.2 = i then p e else 0)
    let K := fun p : ℕ × ℕ → ℤ => ∑ e ∈ E, (p e)^2 / 4

    ∀ (p : ℕ × ℕ → ℤ) (f M : ℕ → ℤ), (∀ i ∈ V, 0 ≤ f i ∧ f i ≤ M i) →
    let c := fun i : ℕ => M i * max 0 (-(D p i))
    (∑ i ∈ A, f i * D p i) + (∑ i ∈ (V \ A).filter (fun i => f i = 0), c i) ≤
      Q f + K p + ∑ i ∈ V \ A, c i) := by
  classical
  intro V E A he ha Q D K p f M hf c
  have total : (∑ i ∈ V, f i * D p i) ≤ Q f + K p := by
    unfold D Q K
    simp_rw [mul_sub, Finset.mul_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := V) (t := E),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e h
    obtain ⟨x,y⟩ := Finset.mem_product.mp (he h)
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, if_pos x, if_pos y]
    have hh : 4 * (f e.1 * p e - f e.2 * p e - (f e.1 - f e.2)^2) ≤ (p e)^2 := by
      nlinarith [sq_nonneg (p e - 2 * (f e.1 - f e.2))]
    omega
  have refund : (∑ i ∈ (V \ A).filter (fun i => f i = 0), c i) ≤
      (∑ i ∈ V \ A, f i * D p i) + ∑ i ∈ V \ A, c i := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨lo,up⟩ := hf i (Finset.mem_sdiff.mp hi).1
    split
    · rename_i e
      simp [e]
    · have hx := mul_le_mul_of_nonneg_left (le_max_right (0 : ℤ) (-(D p i))) lo
      have hy := mul_le_mul_of_nonneg_right up (le_max_left (0 : ℤ) (-(D p i)))
      unfold c
      rw [mul_neg] at hx
      omega
  have hsum := Finset.sum_sdiff ha (f := fun i => f i * D p i)
  omega
