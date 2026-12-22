import Mathlib

theorem Conjectures.Bsd.ClosureBrktExclude : (by classical exact ∀ {R : Type*} [CommRing R] {q m n k : ℕ} {x y : Bool → R}, IsUnit (y false * (y ^ q) true - y true * (y ^ q) false) → (y false * x true - y true * x false) ^ m = 0 → (x false * (x ^ q) true - x true * (x ^ q) false) ^ n = 0 → (q + 1) * (2 * m + n) ≤ k → ∀ i : Bool, x i ^ k = 0) := by
  intro R _ q m n k x y hu hm hn hk i
  simp only [Pi.pow_apply] at hu hn
  have aux (a b c d : R) (h : IsUnit (c * d^q - d*c^q))
      (h1 : (c*b-d*a)^m = 0) (h2 : (a*b^q-b*a^q)^n = 0) : a^k = 0 := by
    obtain ⟨t,ht⟩ := sub_dvd_pow_sub_pow (c*b) (d*a) q
    simp only [mul_pow] at ht
    have e : a^(q+1) * (c*d^q-d*c^q) =
        (c*b-d*a)*(a^q*c^q-a*c*t) + (a*b^q-b*a^q)*c^(q+1) := by
      rw [pow_succ, pow_succ]
      linear_combination -a*c*ht
    apply pow_eq_zero_of_le hk
    rw [pow_mul, ← (h.pow _).mul_left_eq_zero, ← mul_pow, e, add_pow]
    apply Finset.sum_eq_zero
    intro j _
    rcases le_or_gt m j with hj|hj
    · rw [mul_pow, pow_eq_zero_of_le hj h1, zero_mul, zero_mul, zero_mul]
    · rw [mul_pow _ _ (2*m+n-j), pow_eq_zero_of_le (show n ≤ 2*m+n-j by omega) h2,
        zero_mul, mul_zero, zero_mul]
  cases i
  · exact aux _ _ _ _ hu hm hn
  · apply aux (x true) (x false) (y true) (y false)
    · rw [← neg_sub]
      exact hu.neg
    · rw [← neg_sub, neg_pow, hm, mul_zero]
    · rw [← neg_sub, neg_pow, hn, mul_zero]
