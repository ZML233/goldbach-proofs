import Mathlib

theorem Conjectures.Bsd.ClosureBsdDuskRadixZero : (by classical exact ∀ {B P Q : ℤ} (hp : 0 < P) (hb : 0 < B) {N : ℕ} (large : P * B^N ≤ Q) (z : Fin N → ℤ) (b : ∀ i, |z i| < P * B) (lo : ∀ i, P ∣ z i) (hi : Q ∣ ∑ i : Fin N, B ^ i.val * z i) (i : Fin N), z i = 0) := by
  classical
  intro B P Q hp hb N large z b lo hi
  have hsum_bound : ∀ (n : ℕ) (y : Fin n → ℤ), (∀ j, |y j| < B) →
      |∑ j : Fin n, B ^ j.val * y j| < B ^ n := by
    intro n
    induction n with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      rw [Fin.sum_univ_succ]
      have htail : ∑ j : Fin m, B ^ (j.succ).val * y j.succ =
          B * ∑ j : Fin m, B ^ j.val * y j.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [pow_succ]; ring
      simp only [Fin.val_zero, pow_zero, one_mul, htail]
      have ht := ih (fun j => y j.succ) (fun j => hy j.succ)
      have h0 : |y 0| ≤ B - 1 := by linarith [hy 0]
      have ht' : |∑ j : Fin m, B ^ j.val * y j.succ| ≤ B ^ m - 1 := by linarith
      calc
        |y 0 + B * ∑ j : Fin m, B ^ j.val * y j.succ|
            ≤ |y 0| + |B * ∑ j : Fin m, B ^ j.val * y j.succ| := abs_add_le _ _
        _ = |y 0| + B * |∑ j : Fin m, B ^ j.val * y j.succ| := by
              rw [abs_mul, abs_of_pos hb]
        _ ≤ (B - 1) + B * (B ^ m - 1) := by nlinarith
        _ = B ^ (m + 1) - 1 := by rw [pow_succ]; ring
        _ < B ^ (m + 1) := by linarith
  have hzero_of_sum : ∀ (n : ℕ) (y : Fin n → ℤ), (∀ j, |y j| < B) →
      (∑ j : Fin n, B ^ j.val * y j) = 0 → ∀ j, y j = 0 := by
    intro n
    induction n with
    | zero => intro y _ _ j; exact j.elim0
    | succ m ih =>
      intro y hy hsum
      rw [Fin.sum_univ_succ] at hsum
      have htail : ∑ j : Fin m, B ^ (j.succ).val * y j.succ =
          B * ∑ j : Fin m, B ^ j.val * y j.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [pow_succ]; ring
      simp only [Fin.val_zero, pow_zero, one_mul, htail] at hsum
      have hdvd : B ∣ y 0 := ⟨-(∑ j : Fin m, B ^ j.val * y j.succ), by linarith⟩
      have hy0 : y 0 = 0 := by
        obtain ⟨k, hk⟩ := hdvd
        have hlt := hy 0
        rw [hk, abs_mul, abs_of_pos hb] at hlt
        have hk0 : k = 0 := by
          by_contra hne
          have h1 : 1 ≤ |k| := Int.one_le_abs hne
          nlinarith
        simp [hk, hk0]
      rw [hy0, zero_add] at hsum
      have hts : (∑ j : Fin m, B ^ j.val * y j.succ) = 0 :=
        (mul_eq_zero.mp hsum).resolve_left hb.ne'
      intro j
      refine Fin.cases hy0 ?_ j
      exact ih (fun k => y k.succ) (fun k => hy k.succ) hts
  choose y hy using lo
  have hylt : ∀ j, |y j| < B := by
    intro j
    have := b j
    rw [hy j, abs_mul, abs_of_pos hp] at this
    exact (mul_lt_mul_iff_right₀ hp).mp this
  have hsum_eq : (∑ j : Fin N, B ^ j.val * z j) = P * ∑ j : Fin N, B ^ j.val * y j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j]; ring
  have hbound : |∑ j : Fin N, B ^ j.val * z j| < Q := by
    rw [hsum_eq, abs_mul, abs_of_pos hp]
    calc
      P * |∑ j : Fin N, B ^ j.val * y j| < P * B ^ N :=
        mul_lt_mul_of_pos_left (hsum_bound N y hylt) hp
      _ ≤ Q := large
  have hsum_z0 : (∑ j : Fin N, B ^ j.val * z j) = 0 := by
    obtain ⟨k, hk⟩ := hi
    have hQ : 0 < Q := lt_of_le_of_lt (abs_nonneg _) hbound
    rw [hk, abs_mul, abs_of_pos hQ] at hbound
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : 1 ≤ |k| := Int.one_le_abs hne
      nlinarith
    simp [hk, hk0]
  rw [hsum_eq] at hsum_z0
  have hsum_y0 : (∑ j : Fin N, B ^ j.val * y j) = 0 :=
    (mul_eq_zero.mp hsum_z0).resolve_left hp.ne'
  intro i
  rw [hy i, hzero_of_sum N y hylt hsum_y0 i, mul_zero]
