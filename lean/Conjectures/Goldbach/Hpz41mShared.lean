import Mathlib

theorem Conjectures.Goldbach.Hpz41mShared : (by
  classical
  exact
    ∀ (I N : Finset ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℚ) (c : ℚ),
      let G := fun t => ∑ i ∈ I, if t ∈ A i then w i else 0
      0 ≤ c → (∀ i ∈ I, 0 ≤ w i) →
        (max 0 ((∑ i ∈ I, w i * ((N ∩ A i).card : ℚ)) - c * N.card))^2 ≤
        (((N.filter (fun t => c < G t)).card : ℚ) *
          ∑ i ∈ I, ∑ j ∈ I, w i * w j * (((N ∩ A i) ∩ A j).card : ℚ))) := by
  classical
  intro I N A w c G hc hw
  let H := N.filter (fun t => c < G t)
  have nonneg (t : ℕ) : 0 ≤ G t := by
    exact Finset.sum_nonneg fun i hi => by split <;> simp [hw i hi]
  have S (U : Finset ℕ) :
      (∑ t ∈ U, G t) = ∑ i ∈ I, w i * ((U ∩ A i).card : ℚ) := by
    unfold G
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : U.filter (fun t => t ∈ A i) = U ∩ A i := by ext; simp
    rw [← Finset.sum_filter, h, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have D : (∑ t ∈ N, G t ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, w i * w j * (((N ∩ A i) ∩ A j).card : ℚ) := by
    calc
      _ = ∑ t ∈ N, ∑ i ∈ I, if t ∈ A i then w i * G t else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sq]
        conv => lhs; lhs; unfold G
        simp only [Finset.sum_mul, ite_mul, zero_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : N.filter (fun t => t ∈ A i) = N ∩ A i := by ext; simp
        rw [← Finset.sum_filter, h, ← Finset.mul_sum, S, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  rw [← D, ← S]
  have high : max 0 ((∑ t ∈ N, G t) - c * N.card) ≤ ∑ t ∈ H, G t := by
    refine max_le (Finset.sum_nonneg fun t _ => nonneg t) ?_
    have cs : c * N.card = ∑ _ ∈ N, c := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    unfold H
    rw [cs, ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_le_sum fun t _ => ?_
    split <;> linarith
  calc
    _ ≤ (∑ t ∈ H, G t)^2 := pow_le_pow_left₀ (le_max_left _ _) high _
    _ ≤ (H.card : ℚ) * ∑ t ∈ H, G t^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun t _ _ => sq_nonneg _)) (by positivity)
