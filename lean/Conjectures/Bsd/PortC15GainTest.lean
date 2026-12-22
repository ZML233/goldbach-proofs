import Mathlib

private theorem marker : (by
  classical
  exact
    ∀ (k : ℕ), 0 < k →
    let S := fun w : Fin k → ℤ => 10 * (8*k) * ∑ i, (w i).natAbs ^ 2
    ∀ (w : Fin k → ℤ) (m : Fin k → ℕ), (∀ i, S w ≤ m i) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 10 → ∀ z : Fin k → ℝ,
     t * (8 * (k:ℝ)) * (∑ i, (w i:ℝ) * z i)^2 ≤ ∑ i, (m i:ℝ) * (z i)^2) := by
  classical
  intro k hk S w m hm t ht hu z
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (w i:ℝ)) z
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 8*k)) c (sq_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : (S w:ℝ) ≤ (m i:ℝ) := by exact_mod_cast hm i
  simpa only [S,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs] using h

theorem Conjectures.Bsd.PortC15GainTest : (by
  classical
  exact
    ∀ (k : ℕ), 0 < k →
    let S := fun w : Fin k → ℤ => 10 * (8*k) * ∑ i, (w i).natAbs ^ 2
    ∀ c : Fin k → ℚ,
    let Q := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (z y : Fin k → ℝ) =>
      (∑ i, (m i:ℝ) * (z i - (c i:ℝ) * y i)^2) + 8 * (k:ℝ) * (∑ i, (w i:ℝ) * z i)^2
    ∀ (w : Fin k → ℤ) (m : Fin k → ℕ), (∀ i, S w ≤ m i) →
    ∀ z y : Fin k → ℝ, 4 * (k:ℝ) * (∑ i, (w i:ℝ) * (c i:ℝ) * y i)^2 ≤ Q w m z y) := by
  classical
  intro k hk S c Q w m hm z y
  have h := marker k hk w m hm 1 (by norm_num) (by norm_num) (fun i => z i - (c i:ℝ)*y i)
  have e : (∑ i, (w i:ℝ) * (z i - (c i:ℝ)*y i)) =
      (∑ i, (w i:ℝ)*z i) - ∑ i, (w i:ℝ)*(c i:ℝ)*y i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e] at h
  unfold Q
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
    (sq_nonneg (2*(∑ i, (w i:ℝ)*z i) - ∑ i, (w i:ℝ)*(c i:ℝ)*y i))]
