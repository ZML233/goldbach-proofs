import Conjectures.TriangleLogSaving.Fb09.Defs

noncomputable section

namespace Fb09

private lemma X_pos (k : ℕ) : (0 : ℝ) < (X k : ℝ) := by
  rw [X]
  positivity

private lemma exp_L (k : ℕ) : Real.exp (L k) = (X k : ℝ) := by
  rw [L, Real.exp_log (X_pos k)]

private lemma L_eq_mul_log_two (k : ℕ) : L k = (k : ℝ) * Real.log 2 := by
  rw [L, X, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum : ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx (n + 1)
  have hterm : x ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  exact le_trans hterm hsum

private lemma lt_log_of_inv_lt_pow {a b : ℝ} (ha : 0 < a) (m : ℕ) (hm : 0 < m)
    (hpos : 0 ≤ 1 - b / (m : ℝ)) (h : a⁻¹ < (1 - b / (m : ℝ)) ^ m) : b < Real.log a := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : (1 - b / (m : ℝ)) ^ m ≤ Real.exp (-b) := by
    calc (1 - b / (m : ℝ)) ^ m
        ≤ (Real.exp (-(b / (m : ℝ)))) ^ m := by
          gcongr
          have hle := Real.add_one_le_exp (-(b / (m : ℝ)))
          linarith only [hle]
      _ = Real.exp ((m : ℝ) * -(b / (m : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-b) := by
          congr 1
          field_simp [hm']
  have h2 : a⁻¹ < Real.exp (-b) := lt_of_lt_of_le h h1
  rw [Real.exp_neg] at h2
  have h3 : Real.exp b < a := by
    rw [inv_lt_inv₀ ha (Real.exp_pos b)] at h2
    exact h2
  rwa [Real.lt_log_iff_exp_lt ha]

private lemma log_lt_of_lt_exp_partial {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : a < 1 + b + b ^ 2 / 2 + b ^ 3 / 6) : Real.log a < b := by
  have h1 : 1 + b + b ^ 2 / 2 + b ^ 3 / 6 ≤ Real.exp b := by
    have hsum := Real.sum_le_exp_of_nonneg hb 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
      Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at hsum
    linarith only [hsum]
  rw [Real.log_lt_iff_lt_exp ha]
  exact lt_of_lt_of_le h h1

lemma log_four_thirds_gt : (28 : ℝ) / 100 < Real.log (4 / 3) := by
  apply lt_log_of_inv_lt_pow (by norm_num) 6 (by norm_num) (by norm_num)
  norm_num

lemma log_four_thirds_lt : Real.log (4 / 3) < (29 : ℝ) / 100 := by
  apply log_lt_of_lt_exp_partial (by norm_num) (by norm_num)
  norm_num

lemma log_three_halves_gt : (40 : ℝ) / 100 < Real.log (3 / 2) := by
  apply lt_log_of_inv_lt_pow (by norm_num) 20 (by norm_num) (by norm_num)
  norm_num

lemma log_three_halves_lt : Real.log (3 / 2) < (41 : ℝ) / 100 := by
  apply log_lt_of_lt_exp_partial (by norm_num) (by norm_num)
  norm_num

lemma log_two_gt : (69 : ℝ) / 100 < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith only [h]

lemma log_two_lt : Real.log 2 < (70 : ℝ) / 100 := by
  have h2 : (2 : ℝ) = (4 / 3 : ℝ) * (3 / 2 : ℝ) := by norm_num
  rw [h2, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [log_four_thirds_lt, log_three_halves_lt]

lemma margin_h0_pos :
    (1 : ℝ) / 50 + (1 : ℝ) / 20 ≤ ((40 : ℝ) / 100 - (1 : ℝ) / 20) * ((6 : ℝ) / 5 / 4) := by
  norm_num

lemma margin_h_pos :
    (1 : ℝ) / 50 + (1 : ℝ) / 20 ≤
      (1 + (40 : ℝ) / 100 - 3 * ((29 : ℝ) / 100) - (1 : ℝ) / 20) * ((6 : ℝ) / 5 / 4) := by
  norm_num

lemma gap_h_pos :
    (1 : ℝ) / 50 + (1 : ℝ) / 20 ≤
      (1 + 21 * ((28 : ℝ) / 100) - 9 * ((41 : ℝ) / 100) - (1 : ℝ) / 20) * ((6 : ℝ) / 5 / 4) := by
  norm_num

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h : (1 : ℝ) < Real.log 3 := by
    apply lt_log_of_inv_lt_pow (by norm_num) 6 (by norm_num) (by norm_num)
    norm_num
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mp h

private lemma tendsto_L_atTop : Filter.Tendsto L Filter.atTop Filter.atTop := by
  have hlog2 : 0 < Real.log 2 := by linarith only [log_two_gt]
  have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun k : ℕ => (k : ℝ) * Real.log 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hlog2 h1
  exact h2.congr (fun k => (L_eq_mul_log_two k).symm)

private lemma eventually_L_ge (M : ℝ) : ∀ᶠ k : ℕ in Filter.atTop, M ≤ L k :=
  tendsto_L_atTop.eventually (Filter.eventually_ge_atTop M)

private lemma rpow_mul_exp_neg_le_of_ge (A B ε x : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hx1 : 1 ≤ x)
    (hxM : (((⌈max A 0⌉₊ + 1).factorial : ℝ) / (B ^ (⌈max A 0⌉₊ + 1) * ε)) ≤ x) :
    x ^ A * Real.exp (-B * x) ≤ ε := by
  set m : ℕ := ⌈max A 0⌉₊
  have hx0 : 0 ≤ x := by linarith only [hx1]
  have hAm : A ≤ (m : ℝ) := le_trans (le_max_left A 0) (Nat.le_ceil (max A 0))
  have hrpow : x ^ A ≤ x ^ m := by
    calc x ^ A ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hAm
      _ = x ^ m := Real.rpow_natCast x m
  have hden_pos : 0 < B ^ (m + 1) * ε := by positivity
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
  have hfac_le : ((m + 1).factorial : ℝ) ≤ x * (B ^ (m + 1) * ε) :=
    (div_le_iff₀ hden_pos).mp hxM
  have hexp : (B * x) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp (B * x) :=
    pow_div_factorial_le_exp (mul_nonneg hB.le hx0) (m + 1)
  have hxm : x ^ m ≤ ε * Real.exp (B * x) := by
    have hstep : x ^ m ≤ ε * ((B * x) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hfac_pos]
      calc x ^ m * ((m + 1).factorial : ℝ)
          ≤ x ^ m * (x * (B ^ (m + 1) * ε)) := by gcongr
        _ = ε * (B * x) ^ (m + 1) := by rw [mul_pow, pow_succ]; ring
    exact le_trans hstep (mul_le_mul_of_nonneg_left hexp hε.le)
  calc x ^ A * Real.exp (-B * x)
      ≤ x ^ m * Real.exp (-B * x) :=
        mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
    _ ≤ (ε * Real.exp (B * x)) * Real.exp (-B * x) :=
        mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le
    _ = ε * (Real.exp (B * x) * Real.exp (-B * x)) := by ring
    _ = ε * Real.exp (B * x + (-B * x)) := by rw [← Real.exp_add]
    _ = ε := by simp

lemma log_pow_le_X_rpow (A B : ℝ) (hB : 0 < B) :
    ∀ᶠ k : ℕ in Filter.atTop, (L k) ^ A ≤ (X k : ℝ) ^ B := by
  set M : ℝ := max 1 (((⌈max A 0⌉₊ + 1).factorial : ℝ) / (B ^ (⌈max A 0⌉₊ + 1) * 1))
  filter_upwards [eventually_L_ge M] with k hk
  have hx1 : 1 ≤ L k := le_trans (le_max_left _ _) hk
  have hxM : (((⌈max A 0⌉₊ + 1).factorial : ℝ) / (B ^ (⌈max A 0⌉₊ + 1) * 1)) ≤ L k :=
    le_trans (le_max_right _ _) hk
  have hle := rpow_mul_exp_neg_le_of_ge A B 1 (L k) hB one_pos hx1 hxM
  have hXB : (X k : ℝ) ^ B = Real.exp (B * L k) := by
    rw [← exp_L k, ← Real.exp_mul, mul_comm]
  rw [hXB]
  calc (L k) ^ A
      = ((L k) ^ A * Real.exp (-B * L k)) * Real.exp (B * L k) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ 1 * Real.exp (B * L k) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (B * L k) := one_mul _

lemma four_pow_sqrt_L_le :
    ∀ᶠ k : ℕ in Filter.atTop, (4 : ℝ) ^ (Nat.sqrt ⌊L k⌋₊) ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) := by
  filter_upwards [eventually_L_ge 64] with k hk
  have hL0 : 0 ≤ L k := by linarith only [hk]
  set m : ℕ := Nat.sqrt ⌊L k⌋₊
  have hm_sq : (m : ℝ) ^ 2 ≤ L k := by
    have hnat : m * m ≤ ⌊L k⌋₊ := Nat.sqrt_le ⌊L k⌋₊
    have hcast : ((m * m : ℕ) : ℝ) ≤ (⌊L k⌋₊ : ℝ) := Nat.cast_le.mpr hnat
    have hfl : (⌊L k⌋₊ : ℝ) ≤ L k := Nat.floor_le hL0
    have hsq : (m : ℝ) ^ 2 = ((m * m : ℕ) : ℝ) := by push_cast; ring
    linarith only [hcast, hfl, hsq]
  have hm_le : (m : ℝ) ≤ Real.sqrt (L k) := Real.le_sqrt_of_sq_le hm_sq
  have hsqrt_ge : 8 ≤ Real.sqrt (L k) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hk]
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_lt]
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hexp_le : (m : ℝ) * Real.log 4 ≤ (1 / 4 : ℝ) * L k := by
    have h1 : (m : ℝ) * Real.log 4 ≤ Real.sqrt (L k) * 2 := by
      gcongr
    have h2 : Real.sqrt (L k) * 2 ≤ (1 / 4 : ℝ) * (Real.sqrt (L k) * Real.sqrt (L k)) := by
      nlinarith only [hsqrt_ge]
    rw [Real.mul_self_sqrt hL0] at h2
    linarith only [h1, h2]
  have h4pow : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hXpow : (X k : ℝ) ^ ((1 : ℝ) / 4) = Real.exp ((1 / 4 : ℝ) * L k) := by
    rw [← exp_L k, ← Real.exp_mul, mul_comm]
  rw [h4pow, hXpow]
  exact Real.exp_le_exp.mpr hexp_le

lemma brun_err_le_X_quarter :
    ∀ᶠ k : ℕ in Filter.atTop,
      (2 * Real.exp ((L k) ^ ((2 : ℝ) / 3))) ^ (2 * ⌈10 * Real.log (L k)⌉₊) ≤
        (X k : ℝ) ^ ((1 : ℝ) / 4) := by
  filter_upwards [eventually_L_ge (max (Real.exp 1) ((1056 : ℝ) ^ 6))] with k hk
  have hL_e : Real.exp 1 ≤ L k := le_trans (le_max_left _ _) hk
  have hL_big : (1056 : ℝ) ^ 6 ≤ L k := le_trans (le_max_right _ _) hk
  have hL_pos : 0 < L k := lt_of_lt_of_le (Real.exp_pos 1) hL_e
  have hL_ge1 : 1 ≤ L k := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith only [this]
    linarith only [he1, hL_e]
  have hlog_ge1 : 1 ≤ Real.log (L k) := by
    have h := Real.log_le_log (Real.exp_pos 1) hL_e
    rwa [Real.log_exp] at h
  have hlog_le : Real.log (L k) ≤ 6 * (L k) ^ ((1 : ℝ) / 6) := by
    have hrpos : 0 < (L k) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hL_pos _
    have h1 := Real.log_le_sub_one_of_pos hrpos
    rw [Real.log_rpow hL_pos] at h1
    linarith only [h1]
  set m : ℕ := 2 * ⌈10 * Real.log (L k)⌉₊
  have hm_le : (m : ℝ) ≤ 132 * (L k) ^ ((1 : ℝ) / 6) := by
    have hceil : (⌈10 * Real.log (L k)⌉₊ : ℝ) < 10 * Real.log (L k) + 1 :=
      Nat.ceil_lt_add_one (by linarith only [hlog_ge1])
    have hm_cast : (m : ℝ) = 2 * (⌈10 * Real.log (L k)⌉₊ : ℝ) := by
      simp only [m, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hm_cast, hceil, hlog_ge1, hlog_le]
  have hbase_le : Real.log 2 + (L k) ^ ((2 : ℝ) / 3) ≤ 2 * (L k) ^ ((2 : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (L k) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hL_ge1 (by norm_num)
    linarith only [log_two_lt, h1]
  have hbase_nonneg : 0 ≤ Real.log 2 + (L k) ^ ((2 : ℝ) / 3) := by
    have h1 : 0 ≤ (L k) ^ ((2 : ℝ) / 3) := (Real.rpow_pos_of_pos hL_pos _).le
    linarith only [log_two_gt, h1]
  have h1056_le : (1056 : ℝ) ≤ (L k) ^ ((1 : ℝ) / 6) := by
    have hpow := Real.rpow_le_rpow (by positivity) hL_big (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hsimpl : ((1056 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = 1056 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith only [hpow, hsimpl]
  have hprod_le : (m : ℝ) * (Real.log 2 + (L k) ^ ((2 : ℝ) / 3)) ≤ (1 / 4 : ℝ) * L k := by
    have hstep1 : (m : ℝ) * (Real.log 2 + (L k) ^ ((2 : ℝ) / 3)) ≤
        (132 * (L k) ^ ((1 : ℝ) / 6)) * (2 * (L k) ^ ((2 : ℝ) / 3)) := by
      gcongr
    have hcomb1 : (L k) ^ ((1 : ℝ) / 6) * (L k) ^ ((2 : ℝ) / 3) = (L k) ^ ((5 : ℝ) / 6) := by
      rw [← Real.rpow_add hL_pos]
      norm_num
    have hcomb2 : (L k) ^ ((1 : ℝ) / 6) * (L k) ^ ((5 : ℝ) / 6) = L k := by
      rw [← Real.rpow_add hL_pos]
      norm_num
    have hstep2 : 264 * (L k) ^ ((5 : ℝ) / 6) ≤ (1 / 4 : ℝ) * L k := by
      have hnonneg : 0 ≤ (L k) ^ ((5 : ℝ) / 6) := (Real.rpow_pos_of_pos hL_pos _).le
      have hmul : 1056 * (L k) ^ ((5 : ℝ) / 6) ≤ (L k) ^ ((1 : ℝ) / 6) * (L k) ^ ((5 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_right h1056_le hnonneg
      rw [hcomb2] at hmul
      linarith only [hmul]
    calc (m : ℝ) * (Real.log 2 + (L k) ^ ((2 : ℝ) / 3))
        ≤ (132 * (L k) ^ ((1 : ℝ) / 6)) * (2 * (L k) ^ ((2 : ℝ) / 3)) := hstep1
      _ = 264 * ((L k) ^ ((1 : ℝ) / 6) * (L k) ^ ((2 : ℝ) / 3)) := by ring
      _ = 264 * (L k) ^ ((5 : ℝ) / 6) := by rw [hcomb1]
      _ ≤ (1 / 4 : ℝ) * L k := hstep2
  have hlhs : (2 * Real.exp ((L k) ^ ((2 : ℝ) / 3))) ^ m =
      Real.exp ((m : ℝ) * (Real.log 2 + (L k) ^ ((2 : ℝ) / 3))) := by
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num)]
  have hrhs : (X k : ℝ) ^ ((1 : ℝ) / 4) = Real.exp ((1 / 4 : ℝ) * L k) := by
    rw [← exp_L k, ← Real.exp_mul, mul_comm]
  rw [hlhs, hrhs]
  exact Real.exp_le_exp.mpr hprod_le

lemma exp_neg_sqrt_L_mul_pow_le (c : ℝ) (hc : 0 < c) (A : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, (L k) ^ A * Real.exp (-c * Real.sqrt (L k)) ≤ ε := by
  set M : ℝ := max 1 (((⌈max (2 * A) 0⌉₊ + 1).factorial : ℝ) / (c ^ (⌈max (2 * A) 0⌉₊ + 1) * ε))
  filter_upwards [eventually_L_ge (M ^ 2)] with k hk
  have hM1 : 1 ≤ M := le_max_left _ _
  have hsqrt_ge : M ≤ Real.sqrt (L k) := Real.le_sqrt_of_sq_le hk
  have hy1 : 1 ≤ Real.sqrt (L k) := le_trans hM1 hsqrt_ge
  have hyM : (((⌈max (2 * A) 0⌉₊ + 1).factorial : ℝ) / (c ^ (⌈max (2 * A) 0⌉₊ + 1) * ε)) ≤
      Real.sqrt (L k) := le_trans (le_max_right _ _) hsqrt_ge
  have hL0 : 0 ≤ L k := le_trans (sq_nonneg M) hk
  have hrpow_eq : (L k) ^ A = (Real.sqrt (L k)) ^ (2 * A) := by
    calc (L k) ^ A
        = ((Real.sqrt (L k)) ^ (2 : ℝ)) ^ A := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hL0]
      _ = (Real.sqrt (L k)) ^ (2 * A) := by
          rw [← Real.rpow_mul (Real.sqrt_nonneg (L k))]
  rw [hrpow_eq]
  exact rpow_mul_exp_neg_le_of_ge (2 * A) c ε (Real.sqrt (L k)) hc hε hy1 hyM

lemma stirling_tail_le :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ S : ℝ, 0 ≤ S → S ≤ 2 * Real.log (L k) →
        S ^ (2 * ⌈10 * Real.log (L k)⌉₊) / ((2 * ⌈10 * Real.log (L k)⌉₊).factorial : ℝ) ≤
          (L k) ^ (-(2 : ℝ)) := by
  filter_upwards [eventually_L_ge (Real.exp 1)] with k hk S hS0 hSle
  have hLpos : 0 < L k := lt_of_lt_of_le (Real.exp_pos 1) hk
  set t : ℝ := Real.log (L k)
  have ht1 : 1 ≤ t := by
    have h := Real.log_le_log (Real.exp_pos 1) hk
    rwa [Real.log_exp] at h
  set m : ℕ := 2 * ⌈10 * t⌉₊
  have hm_ge : 20 * t ≤ (m : ℝ) := by
    have hceil : 10 * t ≤ (⌈10 * t⌉₊ : ℝ) := Nat.le_ceil (10 * t)
    have hm_cast : (m : ℝ) = 2 * (⌈10 * t⌉₊ : ℝ) := by
      simp only [m, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hceil, hm_cast]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [ht1, hm_ge]
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hdiv_le : S / (m : ℝ) ≤ 1 / 10 := by
    rw [div_le_iff₀ hm_pos]
    linarith only [hSle, hm_ge]
  have hbase_nonneg : 0 ≤ Real.exp 1 * (S / (m : ℝ)) := by positivity
  have hbase_le : Real.exp 1 * (S / (m : ℝ)) ≤ Real.exp (-1) := by
    have h1 : Real.exp 1 * (S / (m : ℝ)) ≤ 3 / 10 := by
      have he3 : Real.exp 1 ≤ 3 := exp_one_lt_three.le
      have hmul : Real.exp 1 * (S / (m : ℝ)) ≤ 3 * (1 / 10) := by
        gcongr
      linarith only [hmul]
    have h2 : (3 : ℝ) / 10 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      have he3 := exp_one_lt_three
      linarith only [he3]
    exact le_trans h1 h2
  have hfac_bound : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    pow_div_factorial_le_exp hm_pos.le m
  calc S ^ m / (m.factorial : ℝ)
      = (S / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
        rw [div_pow]
        field_simp [hm_ne]
    _ ≤ (S / (m : ℝ)) ^ m * Real.exp (m : ℝ) :=
        mul_le_mul_of_nonneg_left hfac_bound (pow_nonneg (div_nonneg hS0 hm_pos.le) m)
    _ = (Real.exp 1 * (S / (m : ℝ))) ^ m := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]
    _ ≤ (Real.exp (-1)) ^ m :=
        pow_le_pow_left₀ hbase_nonneg hbase_le m
    _ = Real.exp (-(m : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ Real.exp (-2 * t) := by
        apply Real.exp_le_exp.mpr
        linarith only [ht1, hm_ge]
    _ = (L k) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_def_of_pos hLpos]
        congr 1
        ring

private lemma hoeffding_term1_lt_half {k : ℕ} (hk : 360000000 ≤ L k) :
    ((X k : ℝ) * (L k) ^ 2) *
        (2 * Real.exp (-2 * (((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2) ^ 2 / (X k : ℝ))) <
      1 / 2 := by
  have hLpos : 0 < L k := by linarith only [hk]
  have hXpos : 0 < (X k : ℝ) := X_pos k
  have hXne : (X k : ℝ) ≠ 0 := hXpos.ne'
  have hexp_eq : -2 * (((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2) ^ 2 / (X k : ℝ) =
      -((1 : ℝ) / 8) * (L k) ^ 4 := by
    have hsq : Real.sqrt (X k) ^ 2 = (X k : ℝ) := Real.sq_sqrt hXpos.le
    calc -2 * (((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2) ^ 2 / (X k : ℝ)
        = -2 * (((1 : ℝ) / 16) * Real.sqrt (X k) ^ 2 * (L k) ^ 4) / (X k : ℝ) := by ring
      _ = -2 * (((1 : ℝ) / 16) * (X k : ℝ) * (L k) ^ 4) / (X k : ℝ) := by rw [hsq]
      _ = -((1 : ℝ) / 8) * (L k) ^ 4 := by field_simp [hXne]; ring
  rw [hexp_eq]
  have hrewrite :
      ((X k : ℝ) * (L k) ^ 2) * (2 * Real.exp (-((1 : ℝ) / 8) * (L k) ^ 4)) =
        2 * (L k) ^ 2 * Real.exp (L k - ((1 : ℝ) / 8) * (L k) ^ 4) := by
    rw [← exp_L k]
    calc (Real.exp (L k) * (L k) ^ 2) * (2 * Real.exp (-((1 : ℝ) / 8) * (L k) ^ 4))
        = 2 * (L k) ^ 2 * (Real.exp (L k) * Real.exp (-((1 : ℝ) / 8) * (L k) ^ 4)) := by ring
      _ = 2 * (L k) ^ 2 * Real.exp (L k + (-((1 : ℝ) / 8) * (L k) ^ 4)) := by rw [← Real.exp_add]
      _ = 2 * (L k) ^ 2 * Real.exp (L k - ((1 : ℝ) / 8) * (L k) ^ 4) := by ring_nf
  rw [hrewrite]
  have hexp_le : L k - ((1 : ℝ) / 8) * (L k) ^ 4 ≤ -(L k) := by
    have hL4 : 64 * L k ≤ (L k) ^ 4 := by
      have hge4 : 4 ≤ L k := by linarith only [hk]
      have hcube : (4 : ℝ) ^ 3 ≤ (L k) ^ 3 := pow_le_pow_left₀ (by norm_num) hge4 3
      have hmul : 64 * L k ≤ (L k) ^ 3 * L k :=
        mul_le_mul_of_nonneg_right (by linarith only [hcube]) hLpos.le
      have hpow4 : (L k) ^ 3 * L k = (L k) ^ 4 := by ring
      linarith only [hmul, hpow4]
    linarith only [hL4, hLpos]
  have h3 : (L k) ^ 3 / 6 ≤ Real.exp (L k) := by
    have h := pow_div_factorial_le_exp hLpos.le 3
    norm_num [Nat.factorial] at h
    exact h
  have hexp_neg_le : Real.exp (-(L k)) ≤ 6 / (L k) ^ 3 := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hLpos 3)]
    have hinv : (Real.exp (L k))⁻¹ ≤ ((L k) ^ 3 / 6)⁻¹ :=
      inv_anti₀ (by positivity) h3
    calc (Real.exp (L k))⁻¹ * (L k) ^ 3
        ≤ ((L k) ^ 3 / 6)⁻¹ * (L k) ^ 3 := mul_le_mul_of_nonneg_right hinv (pow_nonneg hLpos.le 3)
      _ = 6 := by field_simp [hLpos.ne']
  calc 2 * (L k) ^ 2 * Real.exp (L k - ((1 : ℝ) / 8) * (L k) ^ 4)
      ≤ 2 * (L k) ^ 2 * Real.exp (-(L k)) := by
        gcongr
    _ ≤ 2 * (L k) ^ 2 * (6 / (L k) ^ 3) := by
        gcongr
    _ = 12 / L k := by field_simp [hLpos.ne']; ring
    _ < 1 / 2 := by
        rw [div_lt_div_iff₀ hLpos (by norm_num)]
        linarith only [hk]

private lemma hoeffding_term2_lt_half {k : ℕ} (hk : 360000000 ≤ L k) :
    (4 * (H k : ℝ) + 4) *
        (2 * Real.exp (-2 * (((1 : ℝ) / 1000) * scale (X k)) ^ 2 / (X k : ℝ))) <
      1 / 2 := by
  have hLpos : 0 < L k := by linarith only [hk]
  have hXpos : 0 < (X k : ℝ) := X_pos k
  have hXne : (X k : ℝ) ≠ 0 := hXpos.ne'
  have hLne : L k ≠ 0 := hLpos.ne'
  have hexp_eq : -2 * (((1 : ℝ) / 1000) * scale (X k)) ^ 2 / (X k : ℝ) =
      -(((1 : ℝ) / 500000) * ((X k : ℝ) / (L k) ^ 4)) := by
    have hsc : scale (X k) = (X k : ℝ) / (L k) ^ 2 := rfl
    rw [hsc]
    field_simp [hXne, hLne]
    ring
  rw [hexp_eq]
  have h6 : (L k) ^ 6 / 720 ≤ (X k : ℝ) := by
    have h := pow_div_factorial_le_exp hLpos.le 6
    norm_num [Nat.factorial] at h
    rwa [exp_L k] at h
  have hX_ge : 500000 * (L k) ^ 5 ≤ (X k : ℝ) := by
    have hL5_nonneg : 0 ≤ (L k) ^ 5 := pow_nonneg hLpos.le 5
    have h1 : 500000 * 720 * (L k) ^ 5 ≤ L k * (L k) ^ 5 :=
      mul_le_mul_of_nonneg_right (by linarith only [hk]) hL5_nonneg
    have h2 : L k * (L k) ^ 5 = (L k) ^ 6 := by ring
    linarith only [h1, h2, h6]
  have hexp_le : -(((1 : ℝ) / 500000) * ((X k : ℝ) / (L k) ^ 4)) ≤ -(L k) := by
    have hdiv : L k ≤ ((1 : ℝ) / 500000) * ((X k : ℝ) / (L k) ^ 4) := by
      have hpos : 0 < 500000 * (L k) ^ 4 := by positivity
      have heq : ((1 : ℝ) / 500000) * ((X k : ℝ) / (L k) ^ 4) =
          (X k : ℝ) / (500000 * (L k) ^ 4) := by ring
      rw [heq, le_div_iff₀ hpos]
      have hmul : L k * (500000 * (L k) ^ 4) = 500000 * (L k) ^ 5 := by ring
      linarith only [hmul, hX_ge]
    linarith only [hdiv]
  have hH_le : 4 * (H k : ℝ) + 4 ≤ 12 * (L k) ^ 2 := by
    have hceil : (H k : ℝ) < (L k) ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg (L k))
    have hsq1 : 1 ≤ (L k) ^ 2 := by nlinarith only [hk]
    linarith only [hceil, hsq1]
  have h3 : (L k) ^ 3 / 6 ≤ Real.exp (L k) := by
    have h := pow_div_factorial_le_exp hLpos.le 3
    norm_num [Nat.factorial] at h
    exact h
  have hexp_neg_le : Real.exp (-(L k)) ≤ 6 / (L k) ^ 3 := by
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hLpos 3)]
    have hinv : (Real.exp (L k))⁻¹ ≤ ((L k) ^ 3 / 6)⁻¹ :=
      inv_anti₀ (by positivity) h3
    calc (Real.exp (L k))⁻¹ * (L k) ^ 3
        ≤ ((L k) ^ 3 / 6)⁻¹ * (L k) ^ 3 := mul_le_mul_of_nonneg_right hinv (pow_nonneg hLpos.le 3)
      _ = 6 := by field_simp [hLne]
  have hpref_nonneg : 0 ≤ 4 * (H k : ℝ) + 4 := by positivity
  calc (4 * (H k : ℝ) + 4) * (2 * Real.exp (-(((1 : ℝ) / 500000) * ((X k : ℝ) / (L k) ^ 4))))
      ≤ (12 * (L k) ^ 2) * (2 * Real.exp (-(L k))) := by
        gcongr
    _ ≤ (12 * (L k) ^ 2) * (2 * (6 / (L k) ^ 3)) := by
        gcongr
    _ = 144 / L k := by field_simp [hLne]; ring
    _ < 1 / 2 := by
        rw [div_lt_div_iff₀ hLpos (by norm_num)]
        linarith only [hk]

lemma hoeffding_union_lt_one :
    ∀ᶠ k : ℕ in Filter.atTop,
      ((X k : ℝ) * (L k) ^ 2) *
          (2 * Real.exp (-2 * (((1 : ℝ) / 4) * Real.sqrt (X k) * (L k) ^ 2) ^ 2 / (X k : ℝ))) +
        ((4 * (H k : ℝ) + 4) *
          (2 * Real.exp (-2 * (((1 : ℝ) / 1000) * scale (X k)) ^ 2 / (X k : ℝ)))) < 1 := by
  filter_upwards [eventually_L_ge 360000000] with k hk
  have h1 := hoeffding_term1_lt_half hk
  have h2 := hoeffding_term2_lt_half hk
  linarith only [h1, h2]

end Fb09
