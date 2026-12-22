import Mathlib

private theorem dyFreshRelation : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G], ∀ (k : ℕ), 0 < k →
    let S := fun w : Fin k → ℤ => 10 * (8*k) * ∑ i, (w i).natAbs ^ 2
    ∀ (P : Fin k → G) (v : Fin k → ℤ), v ≠ 0 → (∑ i, v i • P i) = 0 →
    ∀ B : ℕ, ∃ w : Fin k → ℤ, (∑ i, w i • P i) = 0 ∧ B ≤ S w) := by
  intro G _ k hk S P v hv h B
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  refine ⟨fun j => ((B+1:ℕ):ℤ) * v j, ?_, ?_⟩
  · simp only [mul_smul, ← Finset.smul_sum,h,smul_zero]
  · unfold S
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    apply le_trans _ (Finset.single_le_sum (f := fun j => (((B+1:ℕ):ℤ) * v j).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    have t := Int.natAbs_pos.mpr hi
    exact le_trans ((Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ t)) (Nat.le_self_pow (by decide) _)


private theorem dyTrackThreshold : (by
  classical
  exact
    ∀ (k : ℕ) (R C : ℝ), 0 < k → 0 < R →
      ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ m : Fin k → ℕ, (∀ i, m i ≤ 2*n) →
        (∑ i, R * (m i:ℝ)) + C < 10 * (k:ℝ) * R * (n:ℝ)) := by
  intro k R C hk hR
  obtain ⟨B,h⟩ := exists_nat_gt (C / (8*k*R))
  refine ⟨B,fun n hn m hm => ?_⟩
  have a := (div_lt_iff₀ (by positivity : (0:ℝ) < 8*k*R)).mp (h.trans_le (Nat.cast_le.mpr hn))
  have b : (∑ i, R * (m i:ℝ)) ≤ ∑ _ : Fin k, R*(2*n) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm i) hR.le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  linarith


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

private theorem dyEnergyPayment : (by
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


theorem Conjectures.Bsd.PortC15TrackIndependent : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G], ∀ (k : ℕ), 0 < k →
    let S := fun w : Fin k → ℤ => 10 * (8*k) * ∑ i, (w i).natAbs ^ 2
    ∀ (R : ℝ) (c : Fin k → ℚ), 0 < R → (∀ i, 200 * (k:ℝ) * R ≤ (c i:ℝ)^2) →
    let Q := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (z y : Fin k → ℝ) =>
      (∑ i, (m i:ℝ) * (z i - (c i:ℝ) * y i)^2) + 8 * (k:ℝ) * (∑ i, (w i:ℝ) * z i)^2
    let bound := fun (w : Fin k → ℤ) (m : Fin k → ℕ) (h : ℝ) =>
      ∀ u : Fin k → ℝ, (∀ z y : Fin k → ℝ, 4 * (k:ℝ) * (∑ i, u i * y i)^2 ≤ Q w m z y) →
        4 * (k:ℝ) * (∑ i, (u i)^2) ≤ h
    ∀ (P : Fin k → G) (C : ℝ) (B : ℕ),
      (∀ w : Fin k → ℤ, (∑ i, w i • P i) = 0 → B ≤ S w →
        ∃ m : Fin k → ℕ, (∀ i, S w ≤ m i) ∧ (∀ i, m i ≤ 2 * S w) ∧
          bound w m ((∑ i, R * (m i:ℝ)) + C)) →
      ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) := by
  intro G _ k hk S R c hR hc Q bound P C B h v hv
  by_contra e
  obtain ⟨D,hd⟩ := dyTrackThreshold k R C hk hR
  obtain ⟨w,hw,hs⟩ := dyFreshRelation G k hk P v e hv (max B D)
  obtain ⟨m,lo,hi,he⟩ := h w hw (le_trans (le_max_left _ _) hs)
  exact (hd (S w) (le_trans (le_max_right _ _) hs) m hi).not_ge
    (dyEnergyPayment k hk R c hR hc w m _ lo he)

