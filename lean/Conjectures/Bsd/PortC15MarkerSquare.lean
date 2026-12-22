import Mathlib

theorem Conjectures.Bsd.PortC15MarkerSquare : (by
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
