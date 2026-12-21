import Mathlib

theorem Conjectures.Goldbach.RoughPairCountSeven : (by
  classical
  exact ∀ (S T : Finset ℕ) (u v : ℕ → ℝ) (a x g : ℝ),
    2 ≤ S.card →
    2 * a < x →
    3 * x ≤ 1 →
    4 + 5 * x ≤ 14 * g →
    a + (∑ i ∈ S, u i) + (∑ j ∈ T, v j) = 1 →
    (∀ i ∈ S, ∀ h ∈ S, i ≠ h → g - a < u i + u h ∧ u i + u h < x) →
    (∀ j ∈ T, g - a < v j ∧ v j < x) →
    1 + S.card + 2 * T.card = 7 ∧ 2 < 7 * x) := by
  classical
  intro S T u v a x g hS hax hx hg hsum hu hv
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs2 : (2:ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hin : ∀ i ∈ S, ∑ h ∈ S.erase i, (u i + u h)
      = ((S.card:ℝ) - 1) * u i + ((∑ k ∈ S, u k) - u i) := by
    intro i hi
    have hc : 1 ≤ S.card := by omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hi,
      Finset.sum_erase_eq_sub hi, nsmul_eq_mul, Nat.cast_sub hc, Nat.cast_one]
  have hene : ∀ i ∈ S, (S.erase i).Nonempty := by
    intro i hi
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hi]; omega
  have hlow : ∀ i ∈ S, ((S.card:ℝ) - 1) * (g - a)
      < ((S.card:ℝ) - 1) * u i + ((∑ k ∈ S, u k) - u i) := by
    intro i hi
    rw [← hin i hi]
    have hc : 1 ≤ S.card := by omega
    have h0 : ∑ h ∈ S.erase i, (g - a) < ∑ h ∈ S.erase i, (u i + u h) :=
      Finset.sum_lt_sum_of_nonempty (hene i hi)
        (fun h hh => (hu i hi h (Finset.mem_of_mem_erase hh) (Finset.ne_of_mem_erase hh).symm).1)
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub hc,
      Nat.cast_one] at h0
    exact h0
  have hhigh : ∀ i ∈ S, ((S.card:ℝ) - 1) * u i + ((∑ k ∈ S, u k) - u i)
      < ((S.card:ℝ) - 1) * x := by
    intro i hi
    rw [← hin i hi]
    have hc : 1 ≤ S.card := by omega
    have h0 : ∑ h ∈ S.erase i, (u i + u h) < ∑ h ∈ S.erase i, x :=
      Finset.sum_lt_sum_of_nonempty (hene i hi)
        (fun h hh => (hu i hi h (Finset.mem_of_mem_erase hh) (Finset.ne_of_mem_erase hh).symm).2)
    rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub hc,
      Nat.cast_one] at h0
    exact h0
  have h1 := Finset.sum_lt_sum_of_nonempty hSne hlow
  have h2 := Finset.sum_lt_sum_of_nonempty hSne hhigh
  have hcalc : ∑ i ∈ S, (((S.card:ℝ) - 1) * u i + ((∑ k ∈ S, u k) - u i))
      = 2 * ((S.card:ℝ) - 1) * (∑ k ∈ S, u k) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    ring
  rw [hcalc, Finset.sum_const, nsmul_eq_mul] at h1 h2
  have hs1 : (0:ℝ) < (S.card:ℝ) - 1 := by linarith
  have hU1 : (S.card:ℝ) * (g - a) < 2 * (∑ k ∈ S, u k) := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_left hc hs1.le
    linarith
  have hU2 : 2 * (∑ k ∈ S, u k) < (S.card:ℝ) * x := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_left hc hs1.le
    linarith
  have hV1 : (T.card:ℝ) * (g - a) ≤ ∑ j ∈ T, v j := by
    have h0 : ∑ j ∈ T, (g - a) ≤ ∑ j ∈ T, v j :=
      Finset.sum_le_sum (fun j hj => (hv j hj).1.le)
    rw [Finset.sum_const, nsmul_eq_mul] at h0
    exact h0
  have hV2 : ∑ j ∈ T, v j ≤ (T.card:ℝ) * x := by
    have h0 : ∑ j ∈ T, v j ≤ ∑ j ∈ T, x :=
      Finset.sum_le_sum (fun j hj => (hv j hj).2.le)
    rw [Finset.sum_const, nsmul_eq_mul] at h0
    exact h0
  have hNdef : (((S.card + 2 * T.card : ℕ)) : ℝ) = (S.card:ℝ) + 2 * (T.card:ℝ) := by
    push_cast; ring
  have hlo : ((S.card:ℝ) + 2 * (T.card:ℝ)) * (g - a) < 2 * (1 - a) := by linarith
  have hhi : 2 * (1 - a) < ((S.card:ℝ) + 2 * (T.card:ℝ)) * x := by linarith
  have hT0 : (0:ℝ) ≤ (T.card:ℝ) := Nat.cast_nonneg _
  have hge : 6 ≤ S.card + 2 * T.card := by
    by_contra hc
    have hc' : S.card + 2 * T.card ≤ 5 := by omega
    have hN5 : (((S.card + 2 * T.card : ℕ)) : ℝ) ≤ 5 := by exact_mod_cast hc'
    rw [hNdef] at hN5
    have hxpos : 0 < x := by
      by_contra hneg
      push_neg at hneg
      have : ((S.card:ℝ) + 2 * (T.card:ℝ)) * x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
      linarith
    have := mul_le_mul_of_nonneg_right hN5 hxpos.le
    linarith
  have hle : S.card + 2 * T.card ≤ 6 := by
    by_contra hc
    have hc' : 7 ≤ S.card + 2 * T.card := by omega
    have hN7 : (7:ℝ) ≤ (((S.card + 2 * T.card : ℕ)) : ℝ) := by exact_mod_cast hc'
    rw [hNdef] at hN7
    have e1 := mul_le_mul_of_nonneg_left hg
      (show (0:ℝ) ≤ (S.card:ℝ) + 2 * (T.card:ℝ) by linarith)
    have e2 := mul_le_mul_of_nonneg_left hax.le
      (show (0:ℝ) ≤ (S.card:ℝ) + 2 * (T.card:ℝ) - 2 by linarith)
    have e3 := mul_le_mul_of_nonneg_left hx
      (show (0:ℝ) ≤ (S.card:ℝ) + 2 * (T.card:ℝ) - 7 by linarith)
    nlinarith
  have heq : S.card + 2 * T.card = 6 := by omega
  have hN6 : (S.card:ℝ) + 2 * (T.card:ℝ) = 6 := by
    rw [← hNdef, heq]; norm_num
  refine ⟨by omega, ?_⟩
  rw [hN6] at hhi
  linarith
