import Mathlib

namespace Conjectures.TriangleLogSaving.Bg02.Thresholds

/-- Elementary telescoping lower bound on the sum of reciprocals of odd integers in [L, U]. -/
lemma sum_inv_odd_Icc_ge {L U : ℕ} (hL : 2 ≤ L) (hLU : L + 2 ≤ U) :
    (1 / 2 : ℝ) * Real.log ((U - 1 : ℝ) / (L + 1 : ℝ)) ≤
      ∑ a ∈ (Finset.Icc L U).filter Odd, (1 : ℝ) / (a : ℝ) := by
  let a0 := if Odd L then L else L + 1
  have ha0_odd : Odd a0 := by
    by_cases h : Odd L
    · simp [a0, h]
    · simp only [a0, h, ↓reduceIte]
      rw [Nat.odd_iff] at h ⊢; omega
  have ha0_ge : L ≤ a0 := by dsimp [a0]; split_ifs <;> omega
  have ha0_le : a0 ≤ L + 1 := by dsimp [a0]; split_ifs <;> omega
  let t := (U - a0) / 2 + 1
  have hsub : (Finset.range t).image (fun j => a0 + 2 * j) ⊆ (Finset.Icc L U).filter Odd := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rcases ha0_odd with ⟨m, hm⟩
    exact ⟨m + j, by omega⟩
  have hinj : Set.InjOn (fun j => a0 + 2 * j) (Finset.range t : Set ℕ) := by
    intro i _ j _ h; dsimp only at h; omega
  have htele : ∀ n : ℕ,
      Real.log ((a0 + 2 * (n : ℝ)) / (a0 : ℝ)) ≤
        ∑ j ∈ Finset.range n, (2 : ℝ) / (a0 + 2 * (j : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hpos1 : (0 : ℝ) < (a0 : ℝ) + 2 * (n : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < (a0 : ℝ) + 2 * ((n : ℝ) + 1) := by positivity
        have hpos0 : (0 : ℝ) < (a0 : ℝ) := by positivity
        have hstep : Real.log (((a0 : ℝ) + 2 * ((n : ℝ) + 1)) / ((a0 : ℝ) + 2 * (n : ℝ))) ≤
            (2 : ℝ) / ((a0 : ℝ) + 2 * (n : ℝ)) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
          have h2 : ((a0 : ℝ) + 2 * ((n : ℝ) + 1)) / ((a0 : ℝ) + 2 * (n : ℝ)) - 1 =
              (2 : ℝ) / ((a0 : ℝ) + 2 * (n : ℝ)) := by
            field_simp; ring
          linarith
        have hlog_add : Real.log (((a0 : ℝ) + 2 * ((n : ℝ) + 1)) / (a0 : ℝ)) =
            Real.log (((a0 : ℝ) + 2 * (n : ℝ)) / (a0 : ℝ)) +
            Real.log (((a0 : ℝ) + 2 * ((n : ℝ) + 1)) / ((a0 : ℝ) + 2 * (n : ℝ))) := by
          rw [← Real.log_mul (div_pos hpos1 hpos0).ne' (div_pos hpos2 hpos1).ne']
          congr 1; field_simp
        push_cast
        linarith
  have htop : (U - 1 : ℝ) ≤ (a0 : ℝ) + 2 * (t : ℝ) := by
    have : U ≤ a0 + 2 * t := by omega
    have hR : (U : ℝ) ≤ (a0 : ℝ) + 2 * (t : ℝ) := by exact_mod_cast this
    linarith
  have hbot : (a0 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast ha0_le
  have hlog_cmp : Real.log ((U - 1 : ℝ) / (L + 1 : ℝ)) ≤
      Real.log (((a0 : ℝ) + 2 * (t : ℝ)) / (a0 : ℝ)) := by
    apply Real.log_le_log
    · have : (1 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 1 < U)
      exact div_pos (by linarith) (by positivity)
    · exact div_le_div₀ (by positivity) htop (by positivity) hbot
  have hsum_cmp : ∑ j ∈ Finset.range t, (1 : ℝ) / ((a0 : ℝ) + 2 * (j : ℝ)) ≤
      ∑ a ∈ (Finset.Icc L U).filter Odd, (1 : ℝ) / (a : ℝ) := by
    calc ∑ j ∈ Finset.range t, (1 : ℝ) / ((a0 : ℝ) + 2 * (j : ℝ))
        = ∑ a ∈ (Finset.range t).image (fun j => a0 + 2 * j), (1 : ℝ) / (a : ℝ) := by
            symm
            rw [Finset.sum_image hinj]
            apply Finset.sum_congr rfl; intro j _; push_cast; rfl
      _ ≤ ∑ a ∈ (Finset.Icc L U).filter Odd, (1 : ℝ) / (a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have htwo : ∑ j ∈ Finset.range t, (2 : ℝ) / ((a0 : ℝ) + 2 * (j : ℝ)) =
      2 * ∑ j ∈ Finset.range t, (1 : ℝ) / ((a0 : ℝ) + 2 * (j : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  linarith [htele t]

/-- log 65 ≤ 5. -/
lemma log_65_le_5 : Real.log (65 : ℝ) ≤ 5 := by
  have : (65 : ℝ) ≤ Real.exp 5 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
    have hnum : (65 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
    linarith
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr this

/-- log 4 ≤ 2. -/
lemma log_4_le_2 : Real.log (4 : ℝ) ≤ 2 := by
  have : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    linarith
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr this

/-- (1 + log(65*M))^(3/50) < (ε/4) * log M for large M. -/
lemma exists_exp_gap_threshold {ε : ℝ} (hε0 : 0 < ε) :
    ∃ M₁ : ℕ, ∀ M ≥ M₁,
      (1 + Real.log (65 * (M : ℝ))) ^ (3 / 50 : ℝ) < (ε / 4) * Real.log (M : ℝ) := by
  let T : ℝ := max (8 / ε) 65
  refine ⟨Nat.ceil (Real.exp (T ^ 2 + 10)), fun M hM => ?_⟩
  have hM_ge : Real.exp (T ^ 2 + 10) ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hM)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM_ge
  have hlogM : T ^ 2 + 10 ≤ Real.log (M : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hM_ge
    rwa [Real.log_exp] at this
  have hlogM_ge10 : 10 ≤ Real.log (M : ℝ) := by nlinarith [sq_nonneg T]
  have h1log : 1 + Real.log (65 * (M : ℝ)) ≤ 2 * Real.log (M : ℝ) := by
    rw [Real.log_mul (by norm_num) hM_pos.ne']
    linarith [log_65_le_5]
  have h1log_nn : 0 ≤ 1 + Real.log (65 * (M : ℝ)) := by
    have hlog_ge : Real.log (M : ℝ) ≤ Real.log (65 * (M : ℝ)) :=
      Real.log_le_log hM_pos (by linarith)
    linarith
  have hpow_le : (1 + Real.log (65 * (M : ℝ))) ^ (3 / 50 : ℝ) ≤
      (2 * Real.log (M : ℝ)) ^ (1 / 2 : ℝ) :=
    le_trans (Real.rpow_le_rpow h1log_nn h1log (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hsqrt_lt : (2 * Real.log (M : ℝ)) ^ (1 / 2 : ℝ) < (ε / 4) * Real.log (M : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hlog_pos : 0 < Real.log (M : ℝ) := by linarith
    rw [Real.sqrt_lt' (mul_pos (by positivity) hlog_pos)]
    have hT_ge : 8 / ε ≤ T := le_max_left _ _
    have hεT : 8 ≤ ε * T := by
      have := mul_le_mul_of_nonneg_left hT_ge hε0.le
      field_simp at this; linarith
    have hsq : 64 ≤ ε ^ 2 * T ^ 2 := by
      have h1 : (8 : ℝ) ^ 2 ≤ (ε * T) ^ 2 := pow_le_pow_left₀ (by norm_num) hεT 2
      nlinarith
    have hmul : 64 < ε ^ 2 * Real.log (M : ℝ) := by
      have h1 : ε ^ 2 * (T ^ 2 + 10) ≤ ε ^ 2 * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_left hlogM (sq_nonneg ε)
      have h2 : 0 < 10 * ε ^ 2 := by positivity
      linarith
    have hlast : 2 * Real.log (M : ℝ) < (ε ^ 2 / 16) * (Real.log (M : ℝ)) ^ 2 := by
      have := mul_lt_mul_of_pos_right hmul hlog_pos
      linarith
    linarith [show ((ε / 4) * Real.log (M : ℝ)) ^ 2 = (ε ^ 2 / 16) * (Real.log (M : ℝ)) ^ 2 by ring]
  exact lt_of_le_of_lt hpow_le hsqrt_lt

/-- Constant thresholds on M^(...). -/
lemma exists_const_threshold {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) :
    ∃ M₂ : ℕ, ∀ M ≥ M₂,
      (4096 : ℝ) < (M : ℝ) ^ (ε / 4) ∧
      (65 * 64 ^ 2 : ℝ) < (M : ℝ) ^ (1 / 6 : ℝ) ∧
      (64 * 16 ^ 10 : ℝ) < (M : ℝ) ^ (1 / 2 : ℝ) ∧
      (64 * 65 : ℝ) < (1 + Real.log (M : ℝ)) ^ 12 ∧
      (32 : ℝ) ≤ (M : ℝ) ^ (ε / 8) ∧
      (16 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε) := by
  let B := max (4096 ^ (4 / ε)) (max ((65 * 64 ^ 2 : ℝ) ^ (6 : ℝ)) (max ((64 * 16 ^ 10 : ℝ) ^ (2 : ℝ))
    (max (Real.exp 100) (max (32 ^ (8 / ε)) (16 ^ (1 / (1 / 3 - ε)))))))
  refine ⟨Nat.ceil B + 16, fun M hM => ?_⟩
  have hM_gt : B < (M : ℝ) := lt_of_le_of_lt (Nat.le_ceil B) (by exact_mod_cast (by omega : Nat.ceil B < M))
  have h1 : (4096 : ℝ) < (M : ℝ) ^ (ε / 4) := by
    have hpow := Real.rpow_lt_rpow (by positivity) (lt_of_le_of_lt (le_max_left _ _) hM_gt) (by positivity : (0 : ℝ) < ε / 4)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    have : (4 / ε) * (ε / 4) = 1 := by field_simp
    rwa [this, Real.rpow_one] at hpow
  have h2 : (65 * 64 ^ 2 : ℝ) < (M : ℝ) ^ (1 / 6 : ℝ) := by
    have h0 : (65 * 64 ^ 2 : ℝ) ^ (6 : ℝ) < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hM_gt
    have hpow := Real.rpow_lt_rpow (by positivity) h0 (by norm_num : (0 : ℝ) < 1 / 6)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow ⊢; exact hpow
  have h3 : (64 * 16 ^ 10 : ℝ) < (M : ℝ) ^ (1 / 2 : ℝ) := by
    have h0 : ((64 * 16 ^ 10 : ℝ) ^ (2 : ℝ)) < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM_gt
    have hpow := Real.rpow_lt_rpow (by positivity) h0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow ⊢; exact hpow
  have h4 : (64 * 65 : ℝ) < (1 + Real.log (M : ℝ)) ^ 12 := by
    have h0 : Real.exp 100 ≤ (M : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hM_gt.le
    have hlog : 100 ≤ Real.log (M : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h0; rwa [Real.log_exp] at this
    have hpow : (101 : ℝ) ^ 12 ≤ (1 + Real.log (M : ℝ)) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 12
    have hnum : (64 * 65 : ℝ) < (101 : ℝ) ^ 12 := by norm_num
    linarith
  have h5 : (32 : ℝ) ≤ (M : ℝ) ^ (ε / 8) := by
    have h0 : (32 : ℝ) ^ (8 / ε) ≤ (M : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hM_gt.le
    have hpow := Real.rpow_le_rpow (by positivity) h0 (by positivity : (0 : ℝ) ≤ ε / 8)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    have : (8 / ε) * (ε / 8) = 1 := by field_simp
    rwa [this, Real.rpow_one] at hpow
  have h6 : (16 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε) := by
    have h0 : (16 : ℝ) ^ (1 / (1 / 3 - ε)) ≤ (M : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hM_gt.le
    have hpos : 0 < 1 / 3 - ε := by linarith
    have hpow := Real.rpow_le_rpow (by positivity) h0 hpos.le
    rw [← Real.rpow_mul (by norm_num)] at hpow
    have : (1 / (1 / 3 - ε)) * (1 / 3 - ε) = 1 := by exact one_div_mul_cancel hpos.ne'
    rwa [this, Real.rpow_one] at hpow
  exact ⟨h1, h2, h3, h4, h5, h6⟩


private lemma log_Q_le {β : ℝ} {M sc : ℕ} (hM_pos : (0 : ℝ) < (M : ℝ))
    (hM100 : (100 : ℝ) ≤ (M : ℝ)) (hlogM_ge : 100 ≤ Real.log (M : ℝ))
    (hsc_hi : (sc : ℝ) ≤ (M : ℝ) ^ 2) :
    let Q : ℕ := Nat.floor ((sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 /
        Real.exp (-((65 * (M : ℝ)) ^ β))) + 1
    Real.log (Q : ℝ) ≤ (65 * (M : ℝ)) ^ β + 5 * Real.log (M : ℝ) := by
  intro Q
  have harg_nn : 0 ≤ (sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 /
      Real.exp (-((65 * (M : ℝ)) ^ β)) := by positivity
  have hlog65M_ge1 : 1 ≤ Real.log (65 * (M : ℝ)) := by
    have : Real.log (M : ℝ) ≤ Real.log (65 * (M : ℝ)) := Real.log_le_log hM_pos (by linarith)
    linarith
  have hprod_ge1 : 1 ≤ (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2 *
      Real.exp ((65 * (M : ℝ)) ^ β) := by
    have ha1 : 1 ≤ (M : ℝ) ^ 2 := by nlinarith
    have hb1 : 1 ≤ (Real.log (65 * (M : ℝ))) ^ 2 := by nlinarith
    have hc1 : 1 ≤ Real.exp ((65 * (M : ℝ)) ^ β) := Real.one_le_exp (by positivity)
    have hab1 : 1 ≤ (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2 := by nlinarith
    nlinarith
  have hQ_ub : (Q : ℝ) ≤ 2 * (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2 *
      Real.exp ((65 * (M : ℝ)) ^ β) := by
    have h1 : (Nat.floor ((sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 /
        Real.exp (-((65 * (M : ℝ)) ^ β))) : ℝ) ≤
        (sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 * Real.exp ((65 * (M : ℝ)) ^ β) := by
      have hrew : (sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 / Real.exp (-((65 * (M : ℝ)) ^ β)) =
          (sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 * Real.exp ((65 * (M : ℝ)) ^ β) := by
        rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      calc (Nat.floor ((sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 /
            Real.exp (-((65 * (M : ℝ)) ^ β))) : ℝ)
          ≤ (sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 / Real.exp (-((65 * (M : ℝ)) ^ β)) :=
            Nat.floor_le harg_nn
        _ = (sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 * Real.exp ((65 * (M : ℝ)) ^ β) := hrew
    have h2 : (sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 * Real.exp ((65 * (M : ℝ)) ^ β) ≤
        (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2 * Real.exp ((65 * (M : ℝ)) ^ β) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right hsc_hi (sq_nonneg _)
    dsimp [Q]; push_cast; linarith
  have hlog65M_le : Real.log (65 * (M : ℝ)) ≤ 2 * Real.log (M : ℝ) := by
    rw [Real.log_mul (by norm_num) hM_pos.ne']; linarith [log_65_le_5]
  have hlog_le_M : Real.log (65 * (M : ℝ)) ≤ (M : ℝ) := by
    have hlog_m4 : Real.log ((M : ℝ) / 4) ≤ (M : ℝ) / 4 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hsp : Real.log (M : ℝ) = Real.log 4 + Real.log ((M : ℝ) / 4) := by
      rw [← Real.log_mul (by norm_num) (by linarith : (M : ℝ) / 4 ≠ 0)]; congr 1; ring
    linarith [log_4_le_2]
  have hsq : (Real.log (65 * (M : ℝ))) ^ 2 ≤ (M : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlog_le_M 2
  have hinside : 2 * (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2 ≤ (M : ℝ) ^ 5 :=
    calc 2 * (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2
        ≤ 2 * (M : ℝ) ^ 2 * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * (M : ℝ) ^ 4 := by ring
      _ ≤ (M : ℝ) * (M : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (M : ℝ) ^ 5 := by ring
  have hpos_in : 0 < 2 * (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2 := by
    have : 0 < (Real.log (65 * (M : ℝ))) ^ 2 := by nlinarith
    positivity
  have hlog_in : Real.log (2 * (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2) ≤
      5 * Real.log (M : ℝ) :=
    calc Real.log (2 * (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2)
        ≤ Real.log ((M : ℝ) ^ 5) := Real.log_le_log hpos_in hinside
      _ = 5 * Real.log (M : ℝ) := by rw [Real.log_pow]; ring
  have hpos_Q : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; positivity
  calc Real.log (Q : ℝ)
      ≤ Real.log (2 * (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2 *
          Real.exp ((65 * (M : ℝ)) ^ β)) := Real.log_le_log hpos_Q hQ_ub
    _ = Real.log (2 * (M : ℝ) ^ 2 * (Real.log (65 * (M : ℝ))) ^ 2) + (65 * (M : ℝ)) ^ β := by
          rw [Real.log_mul hpos_in.ne' (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ (65 * (M : ℝ)) ^ β + 5 * Real.log (M : ℝ) := by linarith

/-- Pigeonhole asymptotic threshold. -/
lemma exists_pig_threshold {β ε c : ℝ} (_hβ0 : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24)
    (hεβ : 2 / 3 + ε + β ≤ 1 - ε) (hc_pos : 0 < c) :
    ∃ M₃ : ℕ, ∀ M ≥ M₃,
      100 ≤ c * (M : ℝ) ∧
      ∀ (sc w : ℕ), c * (M : ℝ) ≤ (sc : ℝ) → (sc : ℝ) ≤ (M : ℝ) ^ 2 →
      (w : ℝ) ≤ 64 * (M : ℝ) ^ (2 / 3 + ε) →
      (((sc + 1) * (Nat.floor ((sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 /
          Real.exp (-((65 * (M : ℝ)) ^ β))) + 1)) ^ (2 * w) : ℝ) <
        (4 / 3 : ℝ) ^ sc / (sc + 1 : ℝ) := by
  let K_pig : ℝ := 128 * ((65 : ℝ) ^ β + 16)
  have hK_ge : 40 ≤ K_pig := by
    have : (0 : ℝ) ≤ (65 : ℝ) ^ β := by positivity
    dsimp [K_pig]; linarith
  let M_a : ℝ := max (max (Real.exp 100) (100 / c)) ((40 * K_pig / c) ^ (1 / ε))
  refine ⟨Nat.ceil M_a + 16, fun M hM => ?_⟩
  have hM_ge : M_a ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil M_a ≤ M))
  have hexp100 : Real.exp 100 ≤ (M : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM_ge)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexp100
  have hM100 : (100 : ℝ) ≤ (M : ℝ) := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hlogM_ge : 100 ≤ Real.log (M : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hexp100; rwa [Real.log_exp] at this
  have h100c : 100 ≤ c * (M : ℝ) := by
    have h0 : 100 / c ≤ (M : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM_ge)
    have := mul_le_mul_of_nonneg_left h0 hc_pos.le
    field_simp at this; linarith
  refine ⟨h100c, fun sc w hsc_lo hsc_hi hw => ?_⟩
  have hlog43_ge : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    have : Real.exp (1 / 4 : ℝ) ≤ (4 / 3 : ℝ) := by
      have h1 := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      rw [abs_le] at h1; linarith
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
  have hlog65M_le : Real.log (65 * (M : ℝ)) ≤ 2 * Real.log (M : ℝ) := by
    rw [Real.log_mul (by norm_num) hM_pos.ne']; linarith [log_65_le_5]
  have hlog_sc1 : Real.log ((sc + 1 : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have hle : ((sc + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by push_cast; nlinarith
    calc Real.log ((sc + 1 : ℕ) : ℝ)
        ≤ Real.log ((M : ℝ) ^ 3) := Real.log_le_log (by positivity) hle
      _ = 3 * Real.log (M : ℝ) := by rw [Real.log_pow]; ring
  set Q : ℕ := Nat.floor ((sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 /
      Real.exp (-((65 * (M : ℝ)) ^ β))) + 1
  have hlog_Q : Real.log (Q : ℝ) ≤ (65 * (M : ℝ)) ^ β + 5 * Real.log (M : ℝ) :=
    log_Q_le hM_pos hM100 hlogM_ge hsc_hi
  have hlog_lhs_le : Real.log ((((sc + 1) * Q) ^ (2 * w) : ℕ) : ℝ) ≤
      K_pig * (M : ℝ) ^ (1 - ε) := by
    have hcast : (((sc + 1) * Q : ℕ) : ℝ) = ((sc + 1 : ℕ) : ℝ) * (Q : ℝ) := by push_cast; rfl
    have hQpos : (0 : ℝ) < (Q : ℝ) := by dsimp [Q]; positivity
    have hsc1pos : (0 : ℝ) < ((sc + 1 : ℕ) : ℝ) := by positivity
    rw [Nat.cast_pow, Real.log_pow, hcast, Real.log_mul hsc1pos.ne' hQpos.ne']
    have h8log_le : 8 * Real.log (M : ℝ) ≤ 16 * (M : ℝ) ^ (1 / 3 - 2 * ε) := by
      have hlog_q : Real.log ((M : ℝ) ^ (1 / 4 : ℝ)) ≤ (M : ℝ) ^ (1 / 4 : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      rw [Real.log_rpow hM_pos] at hlog_q
      have hmono : (M : ℝ) ^ (1 / 4 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - 2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h8 : 8 * Real.log (M : ℝ) ≤ 32 * (M : ℝ) ^ (1 / 4 : ℝ) := by linarith
      -- Use 1/2 instead of 1/4? Better: log(M^(1/4)) = (1/4) log M ≤ M^(1/4) gives 8 log M ≤ 32 M^(1/4);
      -- actually log(M^(1/2)) isn't smaller, so just bound 8 log M ≤ 32 M^(1/3 - 2ε) and use K_pig ≥ 32!
      -- Even easier: log(M) ≤ M^(1/4) since log(M^(1/8)) ≤ M^(1/8) → log M ≤ 8 M^(1/8) ≤ M^(1/4) for M ≥ exp 100!
      have h18 : Real.log ((M : ℝ) ^ (1 / 8 : ℝ)) ≤ (M : ℝ) ^ (1 / 8 : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      rw [Real.log_rpow hM_pos] at h18
      have h18_ge8 : (8 : ℝ) ≤ (M : ℝ) ^ (1 / 8 : ℝ) := by
        have h1 : Real.exp (100 / 8) ≤ (M : ℝ) ^ (1 / 8 : ℝ) := by
          have htmp := Real.rpow_le_rpow (Real.exp_pos _).le hexp100 (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rw [← Real.exp_mul] at htmp
          have heq : (100 : ℝ) * (1 / 8 : ℝ) = 100 / 8 := by norm_num
          rwa [heq] at htmp
        linarith [Real.add_one_le_exp (100 / 8 : ℝ)]
      have hlog_le_14 : Real.log (M : ℝ) ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
        have hsq18 : (M : ℝ) ^ (1 / 8 : ℝ) * (M : ℝ) ^ (1 / 8 : ℝ) = (M : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hM_pos]; norm_num
        nlinarith
      linarith
    have h65b : (65 * (M : ℝ)) ^ β = (65 : ℝ) ^ β * (M : ℝ) ^ β :=
      Real.mul_rpow (by norm_num) hM_pos.le
    have hMb_le : (M : ℝ) ^ β ≤ (M : ℝ) ^ (1 / 3 - 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hcomb : Real.log ((sc + 1 : ℕ) : ℝ) + Real.log (Q : ℝ) ≤
        ((65 : ℝ) ^ β + 16) * (M : ℝ) ^ (1 / 3 - 2 * ε) := by
      rw [h65b] at hlog_Q
      have : (65 : ℝ) ^ β * (M : ℝ) ^ β ≤ (65 : ℝ) ^ β * (M : ℝ) ^ (1 / 3 - 2 * ε) :=
        mul_le_mul_of_nonneg_left hMb_le (by positivity)
      linarith
    have hsum_nn : 0 ≤ Real.log ((sc + 1 : ℕ) : ℝ) + Real.log (Q : ℝ) := by
      have h1 : 0 ≤ Real.log ((sc + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ sc + 1))
      have h2 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by dsimp [Q]; omega : 1 ≤ Q))
      linarith
    have hpow_add : (M : ℝ) ^ (2 / 3 + ε) * (M : ℝ) ^ (1 / 3 - 2 * ε) = (M : ℝ) ^ (1 - ε) := by
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    have hw_cast : ((2 * w : ℕ) : ℝ) ≤ 128 * (M : ℝ) ^ (2 / 3 + ε) := by push_cast; linarith
    calc ((2 * w : ℕ) : ℝ) * (Real.log ((sc + 1 : ℕ) : ℝ) + Real.log (Q : ℝ))
        ≤ (128 * (M : ℝ) ^ (2 / 3 + ε)) * (((65 : ℝ) ^ β + 16) * (M : ℝ) ^ (1 / 3 - 2 * ε)) :=
            mul_le_mul hw_cast hcomb hsum_nn (by positivity)
      _ = K_pig * ((M : ℝ) ^ (2 / 3 + ε) * (M : ℝ) ^ (1 / 3 - 2 * ε)) := by dsimp [K_pig]; ring
      _ = K_pig * (M : ℝ) ^ (1 - ε) := by rw [hpow_add]
  have hlog_rhs_gt : K_pig * (M : ℝ) ^ (1 - ε) <
      Real.log ((4 / 3 : ℝ) ^ sc / ((sc : ℝ) + 1)) := by
    have hne1 : (4 / 3 : ℝ) ^ sc ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsc1_pos : (0 : ℝ) < (sc : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg sc) zero_lt_one
    rw [Real.log_div hne1 hsc1_pos.ne', Real.log_pow]
    have h1 : (c / 4) * (M : ℝ) ≤ (sc : ℝ) * Real.log (4 / 3 : ℝ) := by
      have hmul : (c * (M : ℝ)) * (1 / 4 : ℝ) ≤ (sc : ℝ) * Real.log (4 / 3 : ℝ) :=
        mul_le_mul hsc_lo hlog43_ge (by norm_num) (Nat.cast_nonneg sc)
      linarith only [hmul]
    have hM_eps : 40 * K_pig / c ≤ (M : ℝ) ^ ε := by
      have h0 : (40 * K_pig / c) ^ (1 / ε) ≤ (M : ℝ) := le_trans (le_max_right _ _) hM_ge
      have hpow := Real.rpow_le_rpow (by positivity) h0 hε0.le
      rw [← Real.rpow_mul (by positivity)] at hpow
      have heq : (1 / ε) * ε = 1 := one_div_mul_cancel hε0.ne'
      rwa [heq, Real.rpow_one] at hpow
    have hM1e : (M : ℝ) ^ (1 - ε) * (M : ℝ) ^ ε = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have hK_le : K_pig * (M : ℝ) ^ (1 - ε) ≤ (c / 40) * (M : ℝ) := by
      have hK_M : K_pig ≤ (c / 40) * (M : ℝ) ^ ε := by
        have hmul := mul_le_mul_of_nonneg_left hM_eps (by positivity : (0 : ℝ) ≤ c / 40)
        have hrew : (c / 40) * (40 * K_pig / c) = K_pig := by
          have hcne : c ≠ 0 := hc_pos.ne'
          field_simp [hcne]
        rwa [hrew] at hmul
      calc K_pig * (M : ℝ) ^ (1 - ε)
          ≤ ((c / 40) * (M : ℝ) ^ ε) * (M : ℝ) ^ (1 - ε) :=
              mul_le_mul_of_nonneg_right hK_M (by positivity)
        _ = (c / 40) * ((M : ℝ) ^ (1 - ε) * (M : ℝ) ^ ε) := by ring
        _ = (c / 40) * (M : ℝ) := by rw [hM1e]
    have hlog_le_K : 3 * Real.log (M : ℝ) ≤ K_pig * (M : ℝ) ^ (1 - ε) := by
      have hlog_q : Real.log ((M : ℝ) ^ (1 - ε)) ≤ (M : ℝ) ^ (1 - ε) :=
        le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith only [])
      rw [Real.log_rpow hM_pos] at hlog_q
      have h12 : (1 / 2 : ℝ) ≤ 1 - ε := by linarith only [hε1]
      have hlog_pos : 0 ≤ Real.log (M : ℝ) := by linarith only [hlogM_ge]
      have h3 : 3 * Real.log (M : ℝ) ≤ 6 * ((1 - ε) * Real.log (M : ℝ)) := by
        nlinarith only [h12, hlog_pos]
      have h6 : 6 * (M : ℝ) ^ (1 - ε) ≤ K_pig * (M : ℝ) ^ (1 - ε) :=
        mul_le_mul_of_nonneg_right (by linarith only [hK_ge]) (Real.rpow_nonneg hM_pos.le _)
      linarith only [h3, hlog_q, h6]
    have hcM_pos : 0 < c * (M : ℝ) := mul_pos hc_pos hM_pos
    have hsc1_cast : Real.log ((sc : ℝ) + 1) = Real.log ((sc + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hsc1_cast]
    linarith only [h1, hK_le, hlog_le_K, hlog_sc1, hcM_pos]
  have hlog_lt : Real.log ((((sc + 1) * Q) ^ (2 * w) : ℕ) : ℝ) <
      Real.log ((4 / 3 : ℝ) ^ sc / ((sc : ℝ) + 1)) := lt_of_le_of_lt hlog_lhs_le hlog_rhs_gt
  have hQ_pos : 0 < Q := Nat.succ_pos _
  have h1_pos : (0 : ℝ) < ((((sc + 1) * Q) ^ (2 * w) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Nat.mul_pos (Nat.succ_pos sc) hQ_pos) (2 * w)
  have h2_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ sc / ((sc : ℝ) + 1) :=
    div_pos (pow_pos (by norm_num) sc) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg sc) zero_lt_one)
  have hfin := (Real.log_lt_log_iff h1_pos h2_pos).mp hlog_lt
  have hcast_lhs : ((((sc + 1) * Q) ^ (2 * w) : ℕ) : ℝ) =
      (((sc : ℝ) + 1) * ((Nat.floor ((sc : ℝ) * (Real.log (65 * (M : ℝ))) ^ 2 /
        Real.exp (-((65 * (M : ℝ)) ^ β))) : ℝ) + 1)) ^ (2 * w) := by
    dsimp [Q]; push_cast; rfl
  rwa [hcast_lhs] at hfin

end Conjectures.TriangleLogSaving.Bg02.Thresholds
