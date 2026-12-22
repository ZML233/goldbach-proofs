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

private theorem gain : (by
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

theorem Conjectures.Bsd.PortC15EnergyPayment : (by
  classical
  exact
    ∀ (k : ℕ), 0 < k →
    let S := fun w : Fin k → ℤ => 10 * (8*k) * ∑ i, (w i).natAbs ^ 2
    ∀ (R : ℝ) (c : Fin k → ℚ), 0 < R → (∀ i, 200 * (k:ℝ) * R ≤ (c i:ℝ)^2) →
    let Q := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (z y : Fin k → ℝ) =>
      (∑ i, (m i:ℝ) * (z i - (c i:ℝ) * y i)^2) + 8 * (k:ℝ) * (∑ i, (w i:ℝ) * z i)^2
    let bound := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (h : ℝ) =>
      ∀ u : Fin k → ℝ, (∀ z y : Fin k → ℝ, 4 * (k:ℝ) * (∑ i, u i * y i)^2 ≤ Q w m z y) →
        4 * (k:ℝ) * (∑ i, (u i)^2) ≤ h
    ∀ (w : Fin k → ℤ) (m : Fin k → ℕ) (h : ℝ), (∀ i, S w ≤ m i) → bound w m h →
      10 * (k:ℝ) * R * (S w:ℝ) ≤ h) := by
  classical
  intro k hk S R c hR hc Q bound w m h hm pay
  have hgain := gain k hk c w m hm
  have upper := pay (fun i => (w i:ℝ)*(c i:ℝ)) hgain
  apply le_trans _ upper
  simp only [S,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have q := mul_le_mul_of_nonneg_left (hc i)
    (show 0 ≤ 4*(k:ℝ)*(w i:ℝ)^2 by positivity)
  linarith
