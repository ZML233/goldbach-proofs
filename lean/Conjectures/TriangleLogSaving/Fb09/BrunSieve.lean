import Conjectures.TriangleLogSaving.Fb09.Defs
import Conjectures.TriangleLogSaving.Fb09.Primorial
import Conjectures.TriangleLogSaving.Fb09.Constants
import Conjectures.TriangleLogSaving.Fb09.CrtCount
import Conjectures.TriangleLogSaving.Fb09.Mertens
import Conjectures.TriangleLogSaving.Fb09.RoughDecomp
import Conjectures.TriangleLogSaving.Fb09.BrunSieveCore

noncomputable section

namespace Fb09

open scoped Classical

private def sieveY2 (k : ℕ) : ℕ :=
  ⌊Real.exp ((L k) ^ ((2 : ℝ) / 3))⌋₊

private def sieveP (k : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 * H k) (sieveY2 k)).filter Nat.Prime

private def sieveR (k : ℕ) : ℕ :=
  ⌈10 * Real.log (L k)⌉₊

private def sieveS (k : ℕ) : ℝ :=
  ∑ p ∈ sieveP k, (2 : ℝ) / (p : ℝ)

private lemma X_pos_real (k : ℕ) : (0 : ℝ) < (X k : ℝ) := by
  rw [X]
  positivity

private lemma exp_L_eq_X (k : ℕ) : Real.exp (L k) = (X k : ℝ) := by
  rw [L, Real.exp_log (X_pos_real k)]

private lemma eventually_L_ge_val (M : ℝ) : ∀ᶠ k : ℕ in Filter.atTop, M ≤ L k :=
  tendsto_L.eventually_ge_atTop M

private lemma eventually_log_L_ge_val (M : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, M ≤ Real.log (L k) :=
  (Real.tendsto_log_atTop.comp tendsto_L).eventually_ge_atTop M

private lemma log_le_rpow_inv {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  have hcomm : Real.log x * α = α * Real.log x := mul_comm _ _
  have h2 : α * Real.log x ≤ x ^ α := by linarith only [h1, hcomm]
  calc
    Real.log x = (1 / α) * (α * Real.log x) := by field_simp [hα.ne']
    _ ≤ (1 / α) * x ^ α := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma rpow_pow_cancel {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : n ≠ 0) :
    (x ^ n) ^ ((1 : ℝ) / (n : ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_one_div_cancel hn', Real.rpow_one]

private lemma sieve_bounds_of_large_L {k : ℕ} (hL : 1000 ≤ L k) :
    3 ≤ 2 * H k ∧
    2 * H k + 1 ≤ sieveY2 k ∧
    (1 / 2 : ℝ) * Real.exp ((L k) ^ ((2 : ℝ) / 3)) ≤ (sieveY2 k : ℝ) ∧
    (sieveY2 k : ℝ) ≤ Real.exp ((L k) ^ ((2 : ℝ) / 3)) ∧
    2 * Real.log (L k) ≤ Real.log ((2 * H k : ℕ) : ℝ) ∧
    Real.log ((2 * H k : ℕ) : ℝ) ≤ 3 * Real.log (L k) ∧
    (1 / 2 : ℝ) * (L k) ^ ((2 : ℝ) / 3) ≤ Real.log (sieveY2 k : ℝ) ∧
    Real.log (sieveY2 k : ℝ) ≤ (L k) ^ ((2 : ℝ) / 3) := by
  have hLpos : 0 < L k := by linarith only [hL]
  have hH_lo : (L k) ^ 2 ≤ (H k : ℝ) := Nat.le_ceil ((L k) ^ 2)
  have hH_hi : (H k : ℝ) < (L k) ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg (L k))
  have h3_real : (3 : ℝ) ≤ ((2 * H k : ℕ) : ℝ) := by
    push_cast
    nlinarith only [hL, hH_lo]
  have h3 : 3 ≤ 2 * H k := by exact_mod_cast h3_real
  set u : ℝ := (L k) ^ ((2 : ℝ) / 3)
  have hu100 : 100 ≤ u := by
    have hpow := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h1000 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
    have hsimpl : ((10 : ℝ) ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1000, hsimpl] at hpow
    exact hpow
  have hu_pos : 0 < u := by linarith only [hu100]
  have hu4_eq : u ^ 4 = u * (L k) ^ 2 := by
    have h4 : u ^ 4 = (L k) ^ ((8 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      norm_num
    have h2 : (L k) ^ 2 = (L k) ^ ((2 : ℝ)) := (Real.rpow_natCast (L k) 2).symm
    rw [h4, h2, ← Real.rpow_add hLpos]
    norm_num
  have hexp_ge_4L2 : 4 * (L k) ^ 2 ≤ Real.exp u := by
    have h4fac := Real.pow_div_factorial_le_exp u hu_pos.le 4
    norm_num [Nat.factorial] at h4fac
    rw [hu4_eq] at h4fac
    have hL2_nn : 0 ≤ (L k) ^ 2 := sq_nonneg (L k)
    have hmul : 100 * (L k) ^ 2 ≤ u * (L k) ^ 2 := mul_le_mul_of_nonneg_right hu100 hL2_nn
    linarith only [h4fac, hmul, hL2_nn]
  have h2H_plus_le : ((2 * H k + 1 : ℕ) : ℝ) + 1 ≤ Real.exp u := by
    push_cast
    nlinarith only [hL, hH_hi, hexp_ge_4L2]
  have h2H_le_Y2 : 2 * H k + 1 ≤ sieveY2 k := by
    unfold sieveY2
    exact Nat.le_floor (by linarith only [h2H_plus_le])
  have hY2_lo : (1 / 2 : ℝ) * Real.exp u ≤ (sieveY2 k : ℝ) := by
    have hlt : Real.exp u < (sieveY2 k : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u)
    have hexp2 : 2 ≤ Real.exp u := by nlinarith only [hL, hexp_ge_4L2]
    linarith only [hlt, hexp2]
  have hY2_hi : (sieveY2 k : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_nonneg u)
  have hY2_pos : (0 : ℝ) < (sieveY2 k : ℝ) := by
    have : 1 ≤ sieveY2 k := by omega
    exact_mod_cast this
  have hlog2H_lo : 2 * Real.log (L k) ≤ Real.log ((2 * H k : ℕ) : ℝ) := by
    have hle : (L k) ^ 2 ≤ ((2 * H k : ℕ) : ℝ) := by
      push_cast
      nlinarith only [hL, hH_lo]
    have h := Real.log_le_log (sq_pos_of_pos hLpos) hle
    rw [Real.log_pow] at h
    have h2 : ((2 : ℕ) : ℝ) * Real.log (L k) = 2 * Real.log (L k) := by norm_num
    linarith only [h, h2]
  have hlog2H_hi : Real.log ((2 * H k : ℕ) : ℝ) ≤ 3 * Real.log (L k) := by
    have hle : ((2 * H k : ℕ) : ℝ) ≤ (L k) ^ 3 := by
      push_cast
      nlinarith only [hL, hH_hi]
    have hpos2H : (0 : ℝ) < ((2 * H k : ℕ) : ℝ) := by linarith only [h3_real]
    have h := Real.log_le_log hpos2H hle
    rw [Real.log_pow] at h
    have h3c : ((3 : ℕ) : ℝ) * Real.log (L k) = 3 * Real.log (L k) := by norm_num
    linarith only [h, h3c]
  have hlogY2_lo : (1 / 2 : ℝ) * u ≤ Real.log (sieveY2 k : ℝ) := by
    have h := Real.log_le_log (by positivity) hY2_lo
    rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp] at h
    have hdiv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hdiv] at h
    linarith only [h, log_two_lt, hu100]
  have hlogY2_hi : Real.log (sieveY2 k : ℝ) ≤ u := by
    have h := Real.log_le_log hY2_pos hY2_hi
    rwa [Real.log_exp] at h
  exact ⟨h3, h2H_le_Y2, hY2_lo, hY2_hi, hlog2H_lo, hlog2H_hi, hlogY2_lo, hlogY2_hi⟩

private lemma sieveP_props {k h : ℕ} (hL : 1000 ≤ L k) (hh : h ∈ Finset.Icc 1 (H k)) :
    ∀ p ∈ sieveP k, Nat.Prime p ∧ ¬ p ∣ 2 * h ∧ 2 < p ∧ p ∈ Finset.Icc 2 (X k) ∧ p ^ 3 ≤ X k := by
  have hb := sieve_bounds_of_large_L hL
  have hLpos : 0 < L k := by linarith only [hL]
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
  have hhH : h ≤ H k := (Finset.mem_Icc.mp hh).2
  intro p hp
  have hp_mem := Finset.mem_filter.mp hp
  have hp_Ioc := Finset.mem_Ioc.mp hp_mem.1
  have hprime : Nat.Prime p := hp_mem.2
  have h2lt : 2 < p := by omega
  have hndvd : ¬ p ∣ 2 * h := by
    intro hdvd
    have hle : p ≤ 2 * h := Nat.le_of_dvd (by omega) hdvd
    omega
  have hp_real : (p : ℝ) ≤ Real.exp ((L k) ^ ((2 : ℝ) / 3)) :=
    le_trans (Nat.cast_le.mpr hp_Ioc.2) hb.2.2.2.1
  have h3_le_cbrt : (3 : ℝ) ≤ (L k) ^ ((1 : ℝ) / 3) := by
    have h27 : (3 : ℝ) ^ (3 : ℕ) ≤ L k := by norm_num; linarith only [hL]
    have hpow := Real.rpow_le_rpow (by positivity) h27 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hsimpl : ((3 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 3 := by
      simpa only [Nat.cast_ofNat] using rpow_pow_cancel (by norm_num : (0 : ℝ) ≤ 3) 3 (by norm_num)
    linarith only [hpow, hsimpl]
  have hp3_real : (p : ℝ) ^ 3 ≤ (X k : ℝ) := by
    have h1 : (p : ℝ) ^ 3 ≤ (Real.exp ((L k) ^ ((2 : ℝ) / 3))) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg p) hp_real 3
    have h2 : (Real.exp ((L k) ^ ((2 : ℝ) / 3))) ^ 3 =
        Real.exp (3 * (L k) ^ ((2 : ℝ) / 3)) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h3 : 3 * (L k) ^ ((2 : ℝ) / 3) ≤ L k := by
      have hnn : 0 ≤ (L k) ^ ((2 : ℝ) / 3) := (Real.rpow_pos_of_pos hLpos _).le
      have hmul := mul_le_mul_of_nonneg_right h3_le_cbrt hnn
      rw [← Real.rpow_add hLpos] at hmul
      norm_num at hmul
      exact hmul
    rw [← exp_L_eq_X k]
    exact le_trans h1 (h2 ▸ Real.exp_le_exp.mpr h3)
  have hp3 : p ^ 3 ≤ X k := by exact_mod_cast hp3_real
  have hpX : p ≤ X k := le_trans (Nat.le_self_pow (by norm_num) p) hp3
  exact ⟨hprime, hndvd, h2lt, Finset.mem_Icc.mpr ⟨by omega, hpX⟩, hp3⟩

private lemma sieveS_eq_two_mul (k : ℕ) :
    sieveS k = 2 * ∑ p ∈ sieveP k, (1 : ℝ) / (p : ℝ) := by
  unfold sieveS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

private lemma sieveS_upper_eventually :
    ∀ᶠ k : ℕ in Filter.atTop, sieveS k ≤ 2 * Real.log (L k) := by
  rcases sum_inv_primes_upper with ⟨C₂, hC₂, hupper⟩
  filter_upwards [eventually_L_ge_val 1000,
    eventually_log_L_ge_val (max 1 (3 * C₂))] with k hL hlogL
  have hLpos : 0 < L k := by linarith only [hL]
  have hlog1 : 1 ≤ Real.log (L k) := le_trans (le_max_left _ _) hlogL
  have hlogC : 3 * C₂ ≤ Real.log (L k) := le_trans (le_max_right _ _) hlogL
  have hb := sieve_bounds_of_large_L hL
  have hsum_le := hupper (2 * H k) (sieveY2 k) hb.1 (by omega)
  have hlog2H_ge1 : 1 ≤ Real.log ((2 * H k : ℕ) : ℝ) := by linarith only [hb.2.2.2.2.1, hlog1]
  have hlogY2_pos : 0 < Real.log (sieveY2 k : ℝ) := by
    have hpos : 0 < (L k) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hLpos _
    linarith only [hb.2.2.2.2.2.2.1, hpos]
  have hquot_le : Real.log (sieveY2 k : ℝ) / Real.log ((2 * H k : ℕ) : ℝ) ≤
      (L k) ^ ((2 : ℝ) / 3) := by
    calc
      Real.log (sieveY2 k : ℝ) / Real.log ((2 * H k : ℕ) : ℝ)
          ≤ Real.log (sieveY2 k : ℝ) := div_le_self hlogY2_pos.le hlog2H_ge1
      _ ≤ (L k) ^ ((2 : ℝ) / 3) := hb.2.2.2.2.2.2.2
  have hlog_quot : Real.log (Real.log (sieveY2 k : ℝ) / Real.log ((2 * H k : ℕ) : ℝ)) ≤
      ((2 : ℝ) / 3) * Real.log (L k) := by
    have hpos : 0 < Real.log (sieveY2 k : ℝ) / Real.log ((2 * H k : ℕ) : ℝ) :=
      div_pos hlogY2_pos (by linarith only [hlog2H_ge1])
    have h := Real.log_le_log hpos hquot_le
    rw [Real.log_rpow hLpos] at h
    have hcomm : Real.log (L k) * ((2 : ℝ) / 3) = ((2 : ℝ) / 3) * Real.log (L k) := mul_comm _ _
    linarith only [h, hcomm]
  rw [sieveS_eq_two_mul k]
  change 2 * ∑ p ∈ (Finset.Ioc (2 * H k) (sieveY2 k)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
    2 * Real.log (L k)
  linarith only [hsum_le, hlog_quot, hlogC, hC₂]

private lemma exp_neg_sieveS_eventually :
    ∀ᶠ k : ℕ in Filter.atTop, Real.exp (- sieveS k) ≤ 1 / (L k) ^ ((6 : ℝ) / 5) := by
  rcases sum_inv_primes_lower with ⟨C₁, hC₁, hlower⟩
  filter_upwards [eventually_L_ge_val 1000,
    eventually_log_L_ge_val (max 1 (15 * (2 * Real.log 180 + 2 * C₁)))] with k hL hlogL
  have hLpos : 0 < L k := by linarith only [hL]
  have hlog1 : 1 ≤ Real.log (L k) := le_trans (le_max_left _ _) hlogL
  have hlogC : 15 * (2 * Real.log 180 + 2 * C₁) ≤ Real.log (L k) :=
    le_trans (le_max_right _ _) hlogL
  have hb := sieve_bounds_of_large_L hL
  have hsum_ge := hlower (2 * H k) (sieveY2 k) hb.1 (by omega)
  have hlog2H_pos : 0 < Real.log ((2 * H k : ℕ) : ℝ) := by linarith only [hb.2.2.2.2.1, hlog1]
  have hlogL_le : Real.log (L k) ≤ 30 * (L k) ^ ((1 : ℝ) / 30) := by
    have h := log_le_rpow_inv hLpos (by norm_num : (0 : ℝ) < 1 / 30)
    norm_num at h
    exact h
  have hlog2H_le : Real.log ((2 * H k : ℕ) : ℝ) ≤ 90 * (L k) ^ ((1 : ℝ) / 30) := by
    linarith only [hb.2.2.2.2.2.1, hlogL_le]
  have hquot_ge : (L k) ^ ((19 : ℝ) / 30) / 180 ≤
      Real.log (sieveY2 k : ℝ) / Real.log ((2 * H k : ℕ) : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * (L k) ^ ((2 : ℝ) / 3)) / (90 * (L k) ^ ((1 : ℝ) / 30)) ≤
        Real.log (sieveY2 k : ℝ) / Real.log ((2 * H k : ℕ) : ℝ) := by
      have hnum_nn : 0 ≤ (1 / 2 : ℝ) * (L k) ^ ((2 : ℝ) / 3) := by positivity
      calc
        ((1 / 2 : ℝ) * (L k) ^ ((2 : ℝ) / 3)) / (90 * (L k) ^ ((1 : ℝ) / 30))
            ≤ ((1 / 2 : ℝ) * (L k) ^ ((2 : ℝ) / 3)) / Real.log ((2 * H k : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left hnum_nn hlog2H_pos hlog2H_le
        _ ≤ Real.log (sieveY2 k : ℝ) / Real.log ((2 * H k : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hb.2.2.2.2.2.2.1 hlog2H_pos.le
    have hsplit : (L k) ^ ((2 : ℝ) / 3) = (L k) ^ ((19 : ℝ) / 30) * (L k) ^ ((1 : ℝ) / 30) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    have hpow_ne : (L k) ^ ((1 : ℝ) / 30) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
    have heq : ((1 / 2 : ℝ) * (L k) ^ ((2 : ℝ) / 3)) / (90 * (L k) ^ ((1 : ℝ) / 30)) =
        (L k) ^ ((19 : ℝ) / 30) / 180 := by
      rw [hsplit]
      field_simp [hpow_ne]
      ring
    linarith only [h1, heq]
  have hlog_quot : ((19 : ℝ) / 30) * Real.log (L k) - Real.log 180 ≤
      Real.log (Real.log (sieveY2 k : ℝ) / Real.log ((2 * H k : ℕ) : ℝ)) := by
    have hpos : 0 < (L k) ^ ((19 : ℝ) / 30) / 180 := by
      have := Real.rpow_pos_of_pos hLpos ((19 : ℝ) / 30)
      positivity
    have h := Real.log_le_log hpos hquot_ge
    rw [Real.log_div (Real.rpow_pos_of_pos hLpos _).ne' (by norm_num),
      Real.log_rpow hLpos] at h
    have hcomm : Real.log (L k) * ((19 : ℝ) / 30) = ((19 : ℝ) / 30) * Real.log (L k) :=
      mul_comm _ _
    linarith only [h, hcomm]
  have hS_ge : ((6 : ℝ) / 5) * Real.log (L k) ≤ sieveS k := by
    rw [sieveS_eq_two_mul k]
    change ((6 : ℝ) / 5) * Real.log (L k) ≤
      2 * ∑ p ∈ (Finset.Ioc (2 * H k) (sieveY2 k)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    linarith only [hsum_ge, hlog_quot, hlogC, hC₁]
  have hexp_eq : Real.exp (- (((6 : ℝ) / 5) * Real.log (L k))) =
      1 / (L k) ^ ((6 : ℝ) / 5) := by
    rw [one_div, Real.rpow_def_of_pos hLpos, ← Real.exp_neg]
    congr 1
    ring
  rw [← hexp_eq]
  exact Real.exp_le_exp.mpr (by linarith only [hS_ge])

private lemma tail_bound_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      2 * (sieveS k) ^ (2 * sieveR k + 1) / (((2 * sieveR k + 1).factorial : ℝ)) ≤
        1 / (L k) ^ ((6 : ℝ) / 5) := by
  filter_upwards [eventually_L_ge_val 1000, eventually_log_L_ge_val 1,
    sieveS_upper_eventually, stirling_tail_le] with k hL hlogL hSu hst
  have hLpos : 0 < L k := by linarith only [hL]
  have hS0 : 0 ≤ sieveS k := Finset.sum_nonneg fun p _ => by positivity
  have hr_ge : 10 * Real.log (L k) ≤ (sieveR k : ℝ) := Nat.le_ceil _
  have hS_le_r : sieveS k ≤ (sieveR k : ℝ) := by linarith only [hSu, hr_ge, hlogL]
  set m : ℕ := 2 * sieveR k
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hsplit : 2 * (sieveS k) ^ (m + 1) / (((m + 1).factorial : ℝ)) =
      (2 * sieveS k / ((m + 1 : ℕ) : ℝ)) * ((sieveS k) ^ m / (m.factorial : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp [hm1_pos.ne', hfac_pos.ne']
  have hratio : 2 * sieveS k / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hm1_pos]
    have hm_cast : ((m + 1 : ℕ) : ℝ) = 2 * (sieveR k : ℝ) + 1 := by
      simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [hS_le_r, hm_cast]
  have hst' : (sieveS k) ^ m / (m.factorial : ℝ) ≤ (L k) ^ (-(2 : ℝ)) :=
    hst (sieveS k) hS0 hSu
  have hst_nn : 0 ≤ (sieveS k) ^ m / (m.factorial : ℝ) := by positivity
  have hrpow_le : (L k) ^ (-(2 : ℝ)) ≤ 1 / (L k) ^ ((6 : ℝ) / 5) := by
    rw [one_div, ← Real.rpow_neg hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL]) (by norm_num)
  calc
    2 * (sieveS k) ^ (m + 1) / (((m + 1).factorial : ℝ))
        = (2 * sieveS k / ((m + 1 : ℕ) : ℝ)) * ((sieveS k) ^ m / (m.factorial : ℝ)) := hsplit
    _ ≤ 1 * ((sieveS k) ^ m / (m.factorial : ℝ)) := mul_le_mul_of_nonneg_right hratio hst_nn
    _ = (sieveS k) ^ m / (m.factorial : ℝ) := one_mul _
    _ ≤ (L k) ^ (-(2 : ℝ)) := hst'
    _ ≤ 1 / (L k) ^ ((6 : ℝ) / 5) := hrpow_le

private lemma err_bound_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      (∑ T ∈ (sieveP k).powerset with T.card ≤ 2 * sieveR k, (2 : ℝ) ^ T.card) ≤
        (1 / 3 : ℝ) * ((X k : ℝ) / (L k) ^ ((6 : ℝ) / 5)) := by
  filter_upwards [eventually_L_ge_val 1000, Filter.eventually_ge_atTop 7,
    brun_err_le_X_quarter, log_pow_le_X_rpow ((6 : ℝ) / 5) ((1 : ℝ) / 2) (by norm_num)] with
    k hL hk7 herr hlogX
  have hLpos : 0 < L k := by linarith only [hL]
  have hXpos : (0 : ℝ) < (X k : ℝ) := X_pos_real k
  have hb := sieve_bounds_of_large_L hL
  set Y : ℕ := sieveY2 k - 2 * H k
  have hPY : (sieveP k).card ≤ Y := by
    calc
      (sieveP k).card ≤ (Finset.Ioc (2 * H k) (sieveY2 k)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = Y := Nat.card_Ioc _ _
  have hY : 1 ≤ Y := by omega
  have hY_le_exp : 2 * (Y : ℝ) + 1 ≤ 2 * Real.exp ((L k) ^ ((2 : ℝ) / 3)) := by
    have hY_add : Y + 1 ≤ sieveY2 k := by omega
    have hY_real : (Y : ℝ) + 1 ≤ (sieveY2 k : ℝ) := by exact_mod_cast hY_add
    linarith only [hY_real, hb.2.2.2.1]
  have hsum_le_X4 :
      (∑ T ∈ (sieveP k).powerset with T.card ≤ 2 * sieveR k, (2 : ℝ) ^ T.card) ≤
        (X k : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      (∑ T ∈ (sieveP k).powerset with T.card ≤ 2 * sieveR k, (2 : ℝ) ^ T.card)
          ≤ (2 * (Y : ℝ) + 1) ^ (2 * sieveR k) := sum_powerset_le_card_two_pow hPY hY
      _ ≤ (2 * Real.exp ((L k) ^ ((2 : ℝ) / 3))) ^ (2 * sieveR k) :=
          pow_le_pow_left₀ (by positivity) hY_le_exp _
      _ ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) := herr
  have h3_le_X4 : (3 : ℝ) ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) := by
    have h81_nat : 81 ≤ X k := by
      unfold X
      have h7 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk7
      norm_num at h7 ⊢
      omega
    have h81_real : (3 : ℝ) ^ (4 : ℕ) ≤ (X k : ℝ) := by
      norm_num
      exact_mod_cast h81_nat
    have hpow := Real.rpow_le_rpow (by positivity) h81_real (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hsimpl : ((3 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 3 := by
      simpa only [Nat.cast_ofNat] using rpow_pow_cancel (by norm_num : (0 : ℝ) ≤ 3) 4 (by norm_num)
    linarith only [hpow, hsimpl]
  have hX4_le : (X k : ℝ) ^ ((1 : ℝ) / 4) ≤ (1 / 3 : ℝ) * ((X k : ℝ) / (L k) ^ ((6 : ℝ) / 5)) := by
    have hLpow_pos : 0 < (L k) ^ ((6 : ℝ) / 5) := Real.rpow_pos_of_pos hLpos _
    have hX4_nn : 0 ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) := (Real.rpow_pos_of_pos hXpos _).le
    have hmul : 3 * (X k : ℝ) ^ ((1 : ℝ) / 4) * (L k) ^ ((6 : ℝ) / 5) ≤ (X k : ℝ) := by
      calc
        3 * (X k : ℝ) ^ ((1 : ℝ) / 4) * (L k) ^ ((6 : ℝ) / 5)
            ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) * (X k : ℝ) ^ ((1 : ℝ) / 4) * (X k : ℝ) ^ ((1 : ℝ) / 2) := by
              have h1 : 3 * (X k : ℝ) ^ ((1 : ℝ) / 4) ≤
                  (X k : ℝ) ^ ((1 : ℝ) / 4) * (X k : ℝ) ^ ((1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_right h3_le_X4 hX4_nn
              exact mul_le_mul h1 hlogX hLpow_pos.le (by positivity)
        _ = (X k : ℝ) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
              norm_num
    have hden_pos : 0 < 3 * (L k) ^ ((6 : ℝ) / 5) := by positivity
    have hrew : (1 / 3 : ℝ) * ((X k : ℝ) / (L k) ^ ((6 : ℝ) / 5)) =
        (X k : ℝ) / (3 * (L k) ^ ((6 : ℝ) / 5)) := by ring
    rw [hrew, le_div_iff₀ hden_pos]
    linarith only [hmul]
  exact le_trans hsum_le_X4 hX4_le

theorem brun_2d_rough_pair_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.Icc 1 (H k),
        (((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
          rough (X k) x ∧ rough (X k) (x + 2 * h)).card : ℝ) ≤
            (X k : ℝ) / (L k) ^ ((6 : ℝ) / 5) := by
  filter_upwards [eventually_L_ge_val 1000, eventually_log_L_ge_val 1,
    Filter.eventually_ge_atTop 4, sieveS_upper_eventually, exp_neg_sieveS_eventually,
    tail_bound_eventually, err_bound_eventually] with
    k hL hlogL hk4 hSu hexp htail herr h hh
  have hP_all := sieveP_props hL hh
  have hsub :
      ((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
        rough (X k) x ∧ rough (X k) (x + 2 * h)) ⊆
      ((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
        ∀ p ∈ sieveP k, ¬ p ∣ x ∧ ¬ p ∣ x + 2 * h) := by
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, fun p hp => ?_⟩
    have hpp := hP_all p hp
    exact ⟨hx.2.1 p hpp.2.2.2.1 hpp.1 hpp.2.2.2.2, hx.2.2 p hpp.2.2.2.1 hpp.1 hpp.2.2.2.2⟩
  have hcard_le :
      (((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
        rough (X k) x ∧ rough (X k) (x + 2 * h)).card : ℝ) ≤
      (((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
        ∀ p ∈ sieveP k, ¬ p ∣ x ∧ ¬ p ∣ x + 2 * h).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hP_brun : ∀ p ∈ sieveP k, Nat.Prime p ∧ ¬ p ∣ 2 * h ∧ 2 < p :=
    fun p hp => ⟨(hP_all p hp).1, (hP_all p hp).2.1, (hP_all p hp).2.2.1⟩
  have hS_brun : ∑ p ∈ sieveP k, (2 : ℝ) / (p : ℝ) ≤ (sieveR k : ℝ) := by
    have hr_ge : 10 * Real.log (L k) ≤ (sieveR k : ℝ) := Nat.le_ceil _
    change sieveS k ≤ (sieveR k : ℝ)
    linarith only [hSu, hr_ge, hlogL]
  have hCrt_brun : ∀ T ∈ (sieveP k).powerset,
      |(((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
          (∏ p ∈ T, p) ∣ x * (x + 2 * h)).card : ℝ) -
        (2 : ℝ) ^ T.card *
          (((X k / 2 + 1 - X k / 4 : ℕ) : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))| ≤
          (2 : ℝ) ^ T.card := by
    intro T hT
    have hTP : T ⊆ sieveP k := Finset.mem_powerset.mp hT
    exact card_Icc_dvd_shift_prod fun p hp => ⟨(hP_all p (hTP hp)).1, (hP_all p (hTP hp)).2.1⟩
  have hbrun := brun_2d_upper_bound (A := X k / 4) (B := X k / 2) (h := h) (r := sieveR k)
    (P := sieveP k) hP_brun hS_brun hCrt_brun
  have hN_le : ((X k / 2 + 1 - X k / 4 : ℕ) : ℝ) ≤ (X k : ℝ) / 3 := by
    have hX16 : 16 ≤ X k := by
      unfold X
      have h4 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk4
      norm_num at h4 ⊢
      omega
    have hnat : 3 * (X k / 2 + 1 - X k / 4) ≤ X k := by omega
    have hreal : 3 * ((X k / 2 + 1 - X k / 4 : ℕ) : ℝ) ≤ (X k : ℝ) := by exact_mod_cast hnat
    linarith only [hreal]
  have hLpos : 0 < L k := by linarith only [hL]
  have hLpow_nn : 0 ≤ 1 / (L k) ^ ((6 : ℝ) / 5) := by
    have := Real.rpow_pos_of_pos hLpos ((6 : ℝ) / 5)
    positivity
  have hmain_le :
      ((X k / 2 + 1 - X k / 4 : ℕ) : ℝ) *
        (Real.exp (- sieveS k) +
          2 * (sieveS k) ^ (2 * sieveR k + 1) / (((2 * sieveR k + 1).factorial : ℝ))) ≤
        (2 / 3 : ℝ) * ((X k : ℝ) / (L k) ^ ((6 : ℝ) / 5)) := by
    have hsum_bd :
        Real.exp (- sieveS k) +
          2 * (sieveS k) ^ (2 * sieveR k + 1) / (((2 * sieveR k + 1).factorial : ℝ)) ≤
          2 * (1 / (L k) ^ ((6 : ℝ) / 5)) := by
      linarith only [hexp, htail]
    have hsum_nn :
        0 ≤ Real.exp (- sieveS k) +
          2 * (sieveS k) ^ (2 * sieveR k + 1) / (((2 * sieveR k + 1).factorial : ℝ)) := by
      have hS0 : 0 ≤ sieveS k := Finset.sum_nonneg fun p _ => by positivity
      positivity
    have hmul :
        ((X k / 2 + 1 - X k / 4 : ℕ) : ℝ) *
          (Real.exp (- sieveS k) +
            2 * (sieveS k) ^ (2 * sieveR k + 1) / (((2 * sieveR k + 1).factorial : ℝ))) ≤
          ((X k : ℝ) / 3) * (2 * (1 / (L k) ^ ((6 : ℝ) / 5))) :=
      mul_le_mul hN_le hsum_bd hsum_nn (by positivity)
    have hrew : ((X k : ℝ) / 3) * (2 * (1 / (L k) ^ ((6 : ℝ) / 5))) =
        (2 / 3 : ℝ) * ((X k : ℝ) / (L k) ^ ((6 : ℝ) / 5)) := by ring
    linarith only [hmul, hrew]
  change (((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
      rough (X k) x ∧ rough (X k) (x + 2 * h)).card : ℝ) ≤ _
  have hbrun' :
      (((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
        ∀ p ∈ sieveP k, ¬ p ∣ x ∧ ¬ p ∣ x + 2 * h).card : ℝ) ≤
      ((X k / 2 + 1 - X k / 4 : ℕ) : ℝ) *
        (Real.exp (- sieveS k) +
          2 * (sieveS k) ^ (2 * sieveR k + 1) / (((2 * sieveR k + 1).factorial : ℝ))) +
        ∑ T ∈ (sieveP k).powerset with T.card ≤ 2 * sieveR k, (2 : ℝ) ^ T.card := hbrun
  linarith only [hcard_le, hbrun', hmain_le, herr]

private lemma card_keep_inter_Z0_le (k h : ℕ) :
    ((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card ≤
      ((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
        rough (X k) x ∧ rough (X k) (x + 2 * h)).card := by
  refine Finset.card_le_card_of_injOn (fun q => X k - q) ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_inter, keep, Z0, Finset.mem_filter] at hq
    rcases hq with ⟨⟨_, hrough_c⟩, ⟨_, hq_win, hrough_X, _⟩⟩
    rcases win_reflect_mem hq_win with ⟨h4, h2, hq_lt⟩
    have hIcc : X k - q ∈ Finset.Icc (X k / 4) (X k / 2) := by
      rw [Finset.mem_Icc]
      omega
    have hsub_eq : center k h - q = (X k - q) + 2 * h := by
      unfold center
      omega
    have hrough_shift : rough (X k) ((X k - q) + 2 * h) := by
      rw [← hsub_eq]
      exact rough_mono (by unfold center; omega) hrough_c
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hIcc, hrough_X, hrough_shift⟩)
  · intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_inter, Z0, Finset.mem_filter] at hq₁ hq₂
    have h1 : q₁ < X k := (win_reflect_mem hq₁.2.2.1).2.2
    have h2 : q₂ < X k := (win_reflect_mem hq₂.2.2.1).2.2
    omega

theorem brun_Z0_overlap_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.Icc 1 (H k),
        (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ) ≤
          (X k : ℝ) / (L k) ^ ((6 : ℝ) / 5) := by
  filter_upwards [brun_2d_rough_pair_eventually] with k hk h hh
  have hle :
      (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ) ≤
        (((Finset.Icc (X k / 4) (X k / 2)).filter fun x =>
          rough (X k) x ∧ rough (X k) (x + 2 * h)).card : ℝ) :=
    Nat.cast_le.mpr (card_keep_inter_Z0_le k h)
  exact le_trans hle (hk h hh)

private lemma scale_center_ge {k h : ℕ} (hL : 2 ≤ L k) (hhi : hi k < (X k : ℝ))
    (hh : h ∈ Finset.Icc 1 (H k)) :
    (X k : ℝ) / (4 * (L k) ^ 2) ≤ scale (center k h) := by
  have hXpos : (0 : ℝ) < (X k : ℝ) := X_pos_real k
  have hLpos : 0 < L k := by linarith only [hL]
  have hhH : (h : ℝ) ≤ (H k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hh).2
  have h2H_le : 2 * (H k : ℝ) ≤ (X k : ℝ) := by
    unfold hi at hhi
    linarith only [hhi, hXpos]
  have hc_ge : (X k : ℝ) ≤ (center k h : ℝ) := by
    unfold center
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) h]
  have hc_le : (center k h : ℝ) ≤ 2 * (X k : ℝ) := by
    unfold center
    push_cast
    linarith only [hhH, h2H_le]
  have hlog_ge : L k ≤ Real.log (center k h : ℝ) := Real.log_le_log hXpos hc_ge
  have hlog_pos : 0 < Real.log (center k h : ℝ) := by linarith only [hLpos, hlog_ge]
  have hlog_le : Real.log (center k h : ℝ) ≤ 2 * L k := by
    have h1 := Real.log_le_log (by linarith only [hXpos, hc_ge]) hc_le
    rw [Real.log_mul (by norm_num) hXpos.ne'] at h1
    change Real.log (center k h : ℝ) ≤ Real.log 2 + L k at h1
    linarith only [h1, log_two_lt, hL]
  have hsq_le : (Real.log (center k h : ℝ)) ^ 2 ≤ 4 * (L k) ^ 2 := by
    nlinarith only [hlog_pos, hlog_le, hLpos]
  unfold scale
  calc
    (X k : ℝ) / (4 * (L k) ^ 2)
        ≤ (X k : ℝ) / (Real.log (center k h : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hXpos.le (sq_pos_of_pos hlog_pos) hsq_le
    _ ≤ (center k h : ℝ) / (Real.log (center k h : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hc_ge (sq_nonneg _)

theorem brun_Z0_weighted_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.Icc 1 (H k),
        (2 * ((W k : ℝ) / ((W k).totient * L k))) *
          (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ) ≤
            ε * scale (center k h) := by
  filter_upwards [brun_Z0_overlap_eventually, W_div_totient_le_w, eventually_params,
    eventually_L_ge_val (max 2 ((80 / ε) ^ (10 : ℕ)))] with k hoverlap hWtot hparams hL h hh
  have hL2 : 2 ≤ L k := le_trans (le_max_left _ _) hL
  have hL_eps : (80 / ε) ^ (10 : ℕ) ≤ L k := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L k := by linarith only [hL2]
  have hlogL_nn : 0 ≤ Real.log (L k) := Real.log_nonneg (by linarith only [hL2])
  have hw_le : (w k : ℝ) ≤ Real.log (L k) := Nat.floor_le hlogL_nn
  have hpref_le : 2 * ((W k : ℝ) / (((W k).totient : ℝ) * L k)) ≤ 2 * Real.log (L k) / L k := by
    have heq : (W k : ℝ) / (((W k).totient : ℝ) * L k) =
        ((W k : ℝ) / ((W k).totient : ℝ)) / L k := (div_div _ _ _).symm
    rw [heq, mul_div_assoc]
    have hdiv : ((W k : ℝ) / ((W k).totient : ℝ)) / L k ≤ Real.log (L k) / L k :=
      div_le_div_of_nonneg_right (le_trans hWtot hw_le) hLpos.le
    linarith only [hdiv]
  have hpref_nn : 0 ≤ 2 * ((W k : ℝ) / (((W k).totient : ℝ) * L k)) := by positivity
  have hcard_nn : 0 ≤ (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ) :=
    Nat.cast_nonneg _
  have hprod1 :
      (2 * ((W k : ℝ) / (((W k).totient : ℝ) * L k))) *
        (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ) ≤
        (2 * Real.log (L k) / L k) * ((X k : ℝ) / (L k) ^ ((6 : ℝ) / 5)) :=
    mul_le_mul hpref_le (hoverlap h hh) hcard_nn (by positivity)
  have hrearr :
      (2 * Real.log (L k) / L k) * ((X k : ℝ) / (L k) ^ ((6 : ℝ) / 5)) =
        (2 * Real.log (L k) / (L k) ^ ((1 : ℝ) / 5)) * ((X k : ℝ) / (L k) ^ 2) := by
    have hpow1 : L k * (L k) ^ ((6 : ℝ) / 5) = (L k) ^ ((11 : ℝ) / 5) := by
      nth_rw 1 [← Real.rpow_one (L k)]
      rw [← Real.rpow_add hLpos]
      norm_num
    have hpow2 : (L k) ^ ((1 : ℝ) / 5) * (L k) ^ 2 = (L k) ^ ((11 : ℝ) / 5) := by
      have h2 : (L k) ^ 2 = (L k) ^ (2 : ℝ) := (Real.rpow_natCast (L k) 2).symm
      rw [h2, ← Real.rpow_add hLpos]
      norm_num
    have hden : L k * (L k) ^ ((6 : ℝ) / 5) = (L k) ^ ((1 : ℝ) / 5) * (L k) ^ 2 := by
      rw [hpow1, hpow2]
    calc
      (2 * Real.log (L k) / L k) * ((X k : ℝ) / (L k) ^ ((6 : ℝ) / 5))
          = (2 * Real.log (L k) * (X k : ℝ)) / (L k * (L k) ^ ((6 : ℝ) / 5)) := by ring
      _ = (2 * Real.log (L k) * (X k : ℝ)) / ((L k) ^ ((1 : ℝ) / 5) * (L k) ^ 2) := by rw [hden]
      _ = (2 * Real.log (L k) / (L k) ^ ((1 : ℝ) / 5)) * ((X k : ℝ) / (L k) ^ 2) := by ring
  have hratio_le : 2 * Real.log (L k) / (L k) ^ ((1 : ℝ) / 5) ≤ ε / 4 := by
    have hlogL_le : Real.log (L k) ≤ 10 * (L k) ^ ((1 : ℝ) / 10) := by
      have h := log_le_rpow_inv hLpos (by norm_num : (0 : ℝ) < 1 / 10)
      norm_num at h
      exact h
    have hsplit : (L k) ^ ((1 : ℝ) / 5) = (L k) ^ ((1 : ℝ) / 10) * (L k) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    have h10_pos : 0 < (L k) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hLpos _
    have h80_le : 80 / ε ≤ (L k) ^ ((1 : ℝ) / 10) := by
      have hpow := Real.rpow_le_rpow (by positivity) hL_eps (by norm_num : (0 : ℝ) ≤ 1 / 10)
      have hsimpl : ((80 / ε) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) = 80 / ε := by
        simpa only [Nat.cast_ofNat] using
          rpow_pow_cancel (by positivity : (0 : ℝ) ≤ 80 / ε) 10 (by norm_num)
      linarith only [hpow, hsimpl]
    calc
      2 * Real.log (L k) / (L k) ^ ((1 : ℝ) / 5)
          ≤ 2 * (10 * (L k) ^ ((1 : ℝ) / 10)) / (L k) ^ ((1 : ℝ) / 5) :=
            div_le_div_of_nonneg_right (by linarith only [hlogL_le]) (Real.rpow_pos_of_pos hLpos _).le
      _ = 20 / (L k) ^ ((1 : ℝ) / 10) := by
            rw [hsplit]
            field_simp [h10_pos.ne']
            ring
      _ ≤ 20 / (80 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h80_le
      _ = ε / 4 := by field_simp [hε.ne']; ring
  have hscale_ge := scale_center_ge hL2 hparams.2.2.2.2.2.1 hh
  have hX_div_le : (X k : ℝ) / (L k) ^ 2 ≤ 4 * scale (center k h) := by
    have heq : (X k : ℝ) / (4 * (L k) ^ 2) = (1 / 4 : ℝ) * ((X k : ℝ) / (L k) ^ 2) := by ring
    linarith only [hscale_ge, heq]
  calc
    (2 * ((W k : ℝ) / (((W k).totient : ℝ) * L k))) *
      (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ)
        ≤ (2 * Real.log (L k) / (L k) ^ ((1 : ℝ) / 5)) * ((X k : ℝ) / (L k) ^ 2) :=
          hrearr ▸ hprod1
    _ ≤ (ε / 4) * ((X k : ℝ) / (L k) ^ 2) :=
          mul_le_mul_of_nonneg_right hratio_le (by positivity)
    _ ≤ (ε / 4) * (4 * scale (center k h)) :=
          mul_le_mul_of_nonneg_left hX_div_le (by positivity)
    _ = ε * scale (center k h) := by ring

end Fb09
