import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeDual
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeSix
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeSeven

/- LargeDispatch -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Bound VI now pays for the full degree of the varying shift. The remaining bounds use only small common divisors.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

private lemma smallSumN_P2_small_pow_d_le_ne_zero' (h : F[X]) (n d_b d_d ℓ r_d_cut : ℕ) :
    smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤ smallSumN_P2_ne_zero (F := F) h n d_b d_d ℓ := by
  unfold smallSumN_P2_small_pow_d smallSumN_P2_ne_zero smallN_P2_coprime_ne_zero
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have hsub : {q ∈ smallQuads F h n d_b d_d |
      (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
      wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ⊆
      {q ∈ smallQuads F h n d_b d_d |
      IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} := fun _ hq ↦ ⟨hq.1, hq.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub ((smallQuads_finite h n d_b d_d).subset fun _ hq ↦ hq.1)

private lemma smallSumN_P2_ne_zero_le_smallSumN_P2' (h : F[X]) (n d_b d_d ℓ : ℕ) :
    smallSumN_P2_ne_zero (F := F) h n d_b d_d ℓ ≤ smallSumN_P2 (F := F) h n d_b d_d ℓ := by
  unfold smallSumN_P2_ne_zero smallSumN_P2 smallN_P2_coprime_ne_zero smallN_P2_coprime
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have hsub : {q ∈ smallQuads F h n d_b d_d |
      IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} ⊆
      {q ∈ smallQuads F h n d_b d_d |
      IsCoprime P (q.2.1 * q.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} :=
    fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.2⟩
  exact_mod_cast Set.ncard_le_ncard hsub ((smallQuads_finite h n d_b d_d).subset fun _ hq ↦ hq.1)

/-- Helper: `betaTwo 2 = 8` and `Real.logb 2 (betaTwo 2) = 3`. -/
private lemma logb_two_betaTwo_two : Real.logb 2 (betaTwo 2) = 3 := by
  have hb2 : betaTwo 2 = (2 : ℝ) ^ (3 : ℕ) := by
    unfold betaTwo
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, Real.one_rpow, div_one]
    have h2 : (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by simp
    rw [h2]; norm_num
  rw [hb2, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  norm_num

set_option maxHeartbeats 2000000 in
/-- Helper: Bound II* closure for `smallSumN_P2_small_pow_d`. -/
private lemma sum3_closeII_max2 {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut : ℕ}
    (hn_big : 1000000 ≤ n) (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hbII : boundIIStar ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)) ≤ -(3 / 1000)) :
    smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      12 * (Fintype.card F : ℝ) ^ (shiftCap n + 1) * (Fintype.card F : ℝ) ^ (shiftCap n + 1) *
        ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  set ab : ℝ := (d_b : ℝ) / (n : ℝ)
  set ad : ℝ := (d_d : ℝ) / (n : ℝ)
  set x : ℝ := (ℓ : ℝ) / (n : ℝ)
  have hdb_eq : (d_b : ℝ) = (n : ℝ) * ab := by simp only [ab]; field_simp [hn_pos.ne']
  have hdd_eq : (d_d : ℝ) = (n : ℝ) * ad := by simp only [ad]; field_simp [hn_pos.ne']
  have hℓ_eq : (ℓ : ℝ) = (n : ℝ) * x := by simp only [x]; field_simp [hn_pos.ne']
  set PrefU : ℝ := 12 * q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4
  have hbase1_U : (1 : ℝ) ≤ q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1) (one_le_pow₀ hq1))
      (one_le_pow₀ (by linarith))
  have h1 := (smallSumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
    ((smallSumN_P2_ne_zero_le_smallSumN_P2' h n d_b d_d ℓ).trans (boundIIStar_count_le hh hbd hsum))
  unfold boundIIStar at hbII
  have hb1 : x - (ad - ab) ≤ -(3 / 1000 : ℝ) := (le_max_left _ _).trans hbII
  have hb2 : -x ≤ -(3 / 1000 : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hbII
  have hb3 : x - (1 - (ad - ab)) / 2 ≤ -(3 / 1000 : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hbII
  have hx_le_du : ℓ ≤ d_d - d_b := by
    have : (ℓ : ℝ) ≤ (d_d : ℝ) - (d_b : ℝ) := by nlinarith only [hb1, hdb_eq, hdd_eq, hℓ_eq, hn_pos]
    have : (ℓ + d_b : ℝ) ≤ (d_d : ℝ) := by linarith
    have : ℓ + d_b ≤ d_d := by exact_mod_cast this
    omega
  have hexp1 : ((n + ℓ - (d_d - d_b) : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hbd]
    nlinarith only [hb1, hdb_eq, hdd_eq, hℓ_eq, hnR]
  have hexp2 : ((n + ℓ - min (2 * ℓ) ((n - d_d + d_b) / 2) : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
    have hle_sub : min (2 * ℓ) ((n - d_d + d_b) / 2) ≤ n + ℓ := le_trans (min_le_right _ _) (by omega)
    rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
    have hK2 : (n : ℝ) * (1 - (ad - ab)) / 2 - 1 / 2 ≤ (((n - d_d + d_b) / 2 : ℕ) : ℝ) := by
      have hdivR : ((n - d_d + d_b : ℕ) : ℝ) ≤ 2 * (((n - d_d + d_b) / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n - d_d + d_b ≤ 2 * ((n - d_d + d_b) / 2) + 1 by omega)
      have hc : ((n - d_d + d_b : ℕ) : ℝ) = (n : ℝ) - (d_d : ℝ) + (d_b : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]
      have hlin : (n : ℝ) - (d_d : ℝ) + (d_b : ℝ) = (n : ℝ) * (1 - (ad - ab)) := by
        rw [hdb_eq, hdd_eq]; ring
      linarith
    rcases le_total (2 * (ℓ : ℝ)) (((n - d_d + d_b) / 2 : ℕ) : ℝ) with hmin | hmin
    · rw [min_eq_left hmin]; nlinarith only [hb2, hℓ_eq, hnR]
    · rw [min_eq_right hmin]; nlinarith only [hb3, hK2, hℓ_eq, hnR]
  have hcoeff : (1 : ℝ) + 3 * q ^ (shiftCap n + 1) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) ≤ PrefU := by
    have hdb_le : (d_b : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := by
      have h0 : (d_b : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : (d_b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d_b ≤ n by omega)
        linarith
      have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by decide : 1 ≤ 4)
      linarith
    have hqpow : q ^ (shiftCap n) ≤ q ^ (shiftCap n + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
    have hterm_le : q ^ (shiftCap n + 1) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) ≤
        q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 := by
      have h1 := mul_le_mul hdb_le hqpow (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ q ^ (shiftCap n + 1))
      linarith
    dsimp only [PrefU]; linarith
  calc smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
      ≤ q ^ ((n + ℓ - (d_d - d_b) : ℕ) : ℝ) +
        3 * q ^ (shiftCap n + 1) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) *
          q ^ ((n + ℓ - min (2 * ℓ) ((n - d_d + d_b) / 2) : ℕ) : ℝ) := h1
    _ ≤ q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
        3 * q ^ (shiftCap n + 1) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) *
          q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
        exact add_le_add (Real.rpow_le_rpow_of_exponent_le hq1 hexp1)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by positivity))
    _ = (1 + 3 * q ^ (shiftCap n + 1) * ((d_b : ℝ) + 1) * q ^ (shiftCap n)) *
          q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by ring
    _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)

set_option maxHeartbeats 2000000 in
private lemma sum3_closeVI_max2 {a : ℕ} (hcard : Fintype.card F = 2 ^ a) (ha : 19 ≤ a)
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut : ℕ}
    (hn_big : 1000000 ≤ n) (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ)) (hℓ_pos : 1 ≤ ℓ)
    (hhn : h.natDegree < n)
    (hv : 28 / 100 ≤ (d_d : ℝ) / n - (d_b : ℝ) / n)
    (hx : 21 / 100 ≤ (ℓ : ℝ) / n) :
    smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      12 * (Fintype.card F : ℝ) ^ (shiftCap n + 1) * (Fintype.card F : ℝ) ^ (shiftCap n + 1) *
        ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  set aBits : ℝ := (a : ℝ)
  have haBits : (19 : ℝ) ≤ aBits := by simp only [aBits]; exact_mod_cast ha
  set PrefU : ℝ := 12 * q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4
  have h1 := (smallSumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
    (boundVI_count_le hh hbd hsum hℓ_pos)
  have hexp1 : ((n - (n - d_d + d_b) / 2 : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
    have hle : (n - d_d + d_b) / 2 ≤ n := by omega
    rw [Nat.cast_sub hle]
    have hdivR : ((n - d_d + d_b : ℕ) : ℝ) ≤ 2 * (((n - d_d + d_b) / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n - d_d + d_b ≤ 2 * ((n - d_d + d_b) / 2) + 1 by omega)
    have hc : ((n - d_d + d_b : ℕ) : ℝ) = (n : ℝ) - (d_d : ℝ) + (d_b : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
    have hdb0 : (0 : ℝ) ≤ (d_b : ℝ) := Nat.cast_nonneg _
    linarith
  set E2 : ℕ := min ℓ ((n - d_d + d_b) / 2) + (d_d - n / 2)
  -- The shift contributes at most another half-degree in the Frobenius kernel.
  -- The degree restrictions in this regime leave a margin of 6n/100.
  set E : ℕ := h.natDegree / 2 + 2 + E2
  have hpow2 : (2 : ℝ) ^ E = q ^ ((E : ℝ) / aBits) := by
    rw [← Real.rpow_natCast (2 : ℝ) E]
    exact two_rpow_eq_card_rpow (F := F) hcard (by omega) (E : ℝ)
  have hexp2 : (n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) +
      (E : ℝ) / aBits ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
    rw [← sub_div, le_div_iff₀ hn_pos] at hv
    rw [le_div_iff₀ hn_pos] at hx
    have hdd' : 100 * d_d ≤ 55 * n := by
      exact_mod_cast (show (100 : ℝ) * d_d ≤ 55 * n by linarith)
    have hv' : 28 * n + 100 * d_b ≤ 100 * d_d := by
      exact_mod_cast (show (28 : ℝ) * n + 100 * d_b ≤ 100 * d_d by linarith)
    have hE : (E : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show E ≤ n by omega)
    have hdiv : (E : ℝ) / aBits ≤ (n : ℝ) / 19 :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) haBits).trans
        (div_le_div_of_nonneg_right hE (by norm_num))
    have hK : (100 : ℝ) * (((n - d_d + d_b) / 2 : ℕ) : ℝ) ≤ 36 * (n : ℝ) := by
      exact_mod_cast (show 100 * ((n - d_d + d_b) / 2) ≤ 36 * n by omega)
    have hmax : max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) ≤
        2 * ℓ - (6 / 100 : ℝ) * n := max_le (by linarith) (by linarith)
    linarith
  have hcoeff : (n : ℝ) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) +
      ((n : ℝ) + 1) ^ 4 * q ≤ PrefU := by
    have h1 : (n : ℝ) * ((d_b : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 4 := by
      have hdb_n : (d_b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d_b ≤ n by omega)
      have hsq : (n : ℝ) * ((d_b : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
        simpa [sq] using mul_le_mul (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) (by linarith : (d_b : ℝ) + 1 ≤ (n : ℝ) + 1)
          (by positivity) (by positivity)
      have h24 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 :=
        pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4)
      linarith
    have h2 : q ^ (shiftCap n) ≤ q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) := by
      have ha1 : (1 : ℝ) ≤ q ^ (shiftCap n + 1) := one_le_pow₀ hq1
      have ha2 : q ^ (shiftCap n) ≤ q ^ (shiftCap n + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
      calc q ^ (shiftCap n) = 1 * q ^ (shiftCap n) := (one_mul _).symm
        _ ≤ _ := mul_le_mul ha1 ha2 (by positivity) (by positivity)
    have ht1 : (n : ℝ) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) ≤
        q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 := by
      have := mul_le_mul h1 h2 (by positivity) (by positivity); linarith
    have ht2 : ((n : ℝ) + 1) ^ 4 * q ≤
        q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h4 : q ≤ q ^ (shiftCap n + 1) := by
        simpa using pow_le_pow_right₀ hq1 (show 1 ≤ shiftCap n + 1 by omega)
      simpa using mul_le_mul (one_le_pow₀ (n := shiftCap n + 1) hq1) h4 hqpos.le (by positivity)
    have hnn : (0 : ℝ) ≤ q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 := by positivity
    dsimp only [PrefU]; linarith only [ht1, ht2, hnn]
  have hterm2_eq : ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
        q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ)) * (2 : ℝ) ^ E2 =
      ((n : ℝ) + 1) ^ 4 * q *
        q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) + (E : ℝ) / aBits) := by
    rw [Real.rpow_add hqpos, ← hpow2, show E = h.natDegree / 2 + 2 + E2 from rfl, pow_add (2 : ℝ) (h.natDegree / 2 + 2) E2]
    ring
  calc smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
      ≤ _ := h1
    _ = (n : ℝ) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) * q ^ ((n - (n - d_d + d_b) / 2 : ℕ) : ℝ) +
        ((n : ℝ) + 1) ^ 4 * q *
          q ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ) + (E : ℝ) / aBits) := by
        rw [Real.rpow_natCast, hterm2_eq]
    _ ≤ (n : ℝ) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
        ((n : ℝ) + 1) ^ 4 * q * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp1) (by positivity))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by positivity))
    _ = ((n : ℝ) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) +
          ((n : ℝ) + 1) ^ 4 * q) *
          q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by ring
    _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)

set_option maxHeartbeats 2000000 in
/-- Helper: Branch 5 (Bound VII with max-2 guard) for `sum3_large_prime_per_ell_max2_le`. -/
private lemma sum3_large_prime_branch5_max2_le {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBoundMax2 F a) {h : F[X]} (hh : h ≠ 0)
    {n d_b d_d ℓ : ℕ}
    (hhn : h.natDegree < n)
    (hn : max 1000000 (2000 * (shiftCap n) + 10000) ≤ n)
    (hbd : d_b ≤ d_d)
    (hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ))
    (hsumR : (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ))
    (hℓ_lo : Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) < ℓ)
    (hD_lo : 73 / 1000 < dStar ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)))
    (had_sub_D : 21 / 2000 < (d_d : ℝ) / (n : ℝ) - dStar ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)))
    (hbVII : boundVII (a : ℝ) ((d_b : ℝ) / (n : ℝ)) ((d_d : ℝ) / (n : ℝ)) ((ℓ : ℝ) / (n : ℝ)) ≤ -(3 / 1000)) :
    let m := n - d_b - d_d
    let T_pow := Nat.ceil ((1 / 500 : ℝ) * ((m : ℝ) / 4))
    let r_d_cut := T_pow / 4
    smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      12 * (Fintype.card F : ℝ) ^ (shiftCap n + 1) * (Fintype.card F : ℝ) ^ (shiftCap n + 1) *
        ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
  intro m T_pow r_d_cut
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hn_big : 1000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_h : 2000 * (shiftCap n) + 10000 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith
    exact_mod_cast this
  have hsum : d_b + d_d ≤ n := by omega
  set aBits : ℝ := (a : ℝ)
  set ab : ℝ := (d_b : ℝ) / (n : ℝ)
  set ad : ℝ := (d_d : ℝ) / (n : ℝ)
  set x : ℝ := (ℓ : ℝ) / (n : ℝ)
  have haBits : (19 : ℝ) ≤ aBits := by simp only [aBits]; exact_mod_cast ha
  have hab0 : (0 : ℝ) ≤ ab := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have had : ad ≤ 55 / 100 := (div_le_iff₀ hn_pos).mpr hdd
  have hℓ_R : (3 / 1000 : ℝ) * (n : ℝ) ≤ (ℓ : ℝ) := by
    have h1 := Nat.le_ceil ((3 / 1000 : ℝ) * (n : ℝ))
    have h2 : (Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_lo
    linarith
  have hx : 3 / 1000 ≤ x := (le_div_iff₀ hn_pos).mpr hℓ_R
  have hℓ_pos : 1 ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast h1
  have hT_lt : (T_pow : ℝ) < (m : ℝ) / 2000 + 1 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / 500 : ℝ) * ((m : ℝ) / 4)); linarith
  have hrd_R : (r_d_cut : ℝ) ≤ (n : ℝ) / 8000 + 1 := by
    have h1R : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast Nat.mul_div_le T_pow 4
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    linarith
  have hrd_half_R : ((r_d_cut / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 16000 + 1 := by
    have h1R : 2 * ((r_d_cut / 2 : ℕ) : ℝ) ≤ (r_d_cut : ℝ) := by exact_mod_cast Nat.mul_div_le r_d_cut 2
    linarith
  have hrd_le_n : r_d_cut ≤ n := by
    have : (r_d_cut : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hhn_R : ((shiftCap n) : ℝ) ≤ (n : ℝ) / 2000 := by
    have : (2000 * (shiftCap n) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2000 * (shiftCap n) ≤ n by omega)
    linarith
  set PrefU : ℝ := 12 * q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4
  have hqh_le_U : q ^ (shiftCap n) ≤ q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 := by
    have h1 : (1 : ℝ) ≤ q ^ (shiftCap n + 1) := one_le_pow₀ hq1
    have h2 : q ^ (shiftCap n) ≤ q ^ (shiftCap n + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    calc q ^ (shiftCap n) = 1 * q ^ (shiftCap n) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
  have hdb_eq : (d_b : ℝ) = (n : ℝ) * ab := by simp only [ab]; field_simp [hn_pos.ne']
  have hdd_eq : (d_d : ℝ) = (n : ℝ) * ad := by simp only [ad]; field_simp [hn_pos.ne']
  have hℓ_eq : (ℓ : ℝ) = (n : ℝ) * x := by simp only [x]; field_simp [hn_pos.ne']
  by_cases hRegA : 28 / 100 ≤ ad - ab
  · by_cases hx21 : x ≤ 21 / 100
    · refine sum3_closeII_max2 hh hn_big hbd hsum ?_
      change boundIIStar ab ad x ≤ -(3 / 1000)
      unfold boundIIStar
      exact max_le (by linarith only [hRegA, hx21])
        (max_le (by linarith only [hx]) (by linarith only [hab0, had, hx21]))
    · push Not at hx21
      exact sum3_closeVI_max2 hcard ha hh hn_big hbd hsum hdd hℓ_pos hhn hRegA hx21.le
  · push Not at hRegA
    by_cases hx_du : x ≤ ad - ab - 3 / 1000
    · refine sum3_closeII_max2 hh hn_big hbd hsum ?_
      change boundIIStar ab ad x ≤ -(3 / 1000)
      unfold boundIIStar
      exact max_le (by linarith only [hx_du])
        (max_le (by linarith only [hx]) (by linarith only [hRegA, hx_du]))
    · push Not at hx_du
      by_cases hdb_lt_d : d_b + r_d_cut + (shiftCap n) < d_d
      · set D_R : ℝ := (n : ℝ) * dStar ab ad x
        set D_star : ℕ := Nat.ceil D_R
        have hDR_pos : (0 : ℝ) < D_R := mul_pos hn_pos (by linarith)
        have hDR_le_D : D_R ≤ (D_star : ℝ) := Nat.le_ceil D_R
        have hD_lt_DR : (D_star : ℝ) < D_R + 1 := Nat.ceil_lt_add_one hDR_pos.le
        have hD_pos : 1 ≤ D_star := by
          have : (1 : ℝ) ≤ (D_star : ℝ) := by nlinarith only [hD_lo, hnR, hDR_le_D]
          exact_mod_cast this
        have hD_hi : D_star + r_d_cut / 2 + 2 * ℓ ≤ (n - d_b + d_d) / 2 := by
          have hK1_ge : ((n - d_b + d_d : ℕ) : ℝ) / 2 - 1 / 2 ≤ (((n - d_b + d_d) / 2 : ℕ) : ℝ) := by
            have hdivR : ((n - d_b + d_d : ℕ) : ℝ) ≤ 2 * (((n - d_b + d_d) / 2 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show n - d_b + d_d ≤ 2 * ((n - d_b + d_d) / 2) + 1 by omega)
            linarith
          have hK1_eq : ((n - d_b + d_d : ℕ) : ℝ) = (n : ℝ) * (1 + (ad - ab)) := by
            rw [Nat.cast_add, Nat.cast_sub (by omega), hdb_eq, hdd_eq]; ring
          have hDR_eq : D_R = (n : ℝ) * (1 + (ad - ab)) / 2 - 2 * (ℓ : ℝ) - (n : ℝ) / 1000 := by
            dsimp only [D_R]; unfold dStar; rw [hℓ_eq]; ring
          have hR : ((D_star + r_d_cut / 2 + 2 * ℓ : ℕ) : ℝ) ≤ (((n - d_b + d_d) / 2 : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast hR
        have hD_lt_d : D_star + r_d_cut + (shiftCap n) < d_d := by
          have hR : ((D_star + r_d_cut + (shiftCap n) : ℕ) : ℝ) < (d_d : ℝ) := by
            push_cast
            have hsub : (21 / 2000 : ℝ) * (n : ℝ) < (d_d : ℝ) - D_R := by
              have heq : (d_d : ℝ) - D_R = (n : ℝ) * (ad - dStar ab ad x) := by
                dsimp only [D_R]; rw [hdd_eq]; ring
              nlinarith only [heq, had_sub_D, hn_pos]
            linarith
          exact_mod_cast hR
        have h7 := boundVII_count_le_of_as_bound_max2 hcard hAS hh hbd hsum hD_pos hD_hi hD_lt_d hdb_lt_d
        unfold boundVII at hbVII; dsimp only at hbVII
        have hb1 : -x ≤ -(3 / 1000 : ℝ) := (le_max_left _ _).trans hbVII
        have hb2 : dStar ab ad x - ab - x ≤ -(3 / 1000 : ℝ) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hbVII
        have hb3_orig : (ad - ab) - x -
            dStar ab ad x * (1 / 2 - Real.logb 2 (betaTwo (ad / dStar ab ad x)) / aBits) ≤ -(3 / 1000 : ℝ) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hbVII
        set α_max : ℝ := max 2 (ad / dStar ab ad x)
        set saveMax : ℝ := dStar ab ad x * (1 / 2 - Real.logb 2 (betaTwo α_max) / aBits)
        have hb3 : (ad - ab) - x - saveMax ≤ -(3 / 1000 : ℝ) := by
          by_cases h2le : 2 ≤ ad / dStar ab ad x
          · have hEq : α_max = ad / dStar ab ad x := max_eq_right h2le
            simpa only [saveMax, hEq] using hb3_orig
          · have hEq : α_max = 2 := max_eq_left (le_of_not_ge h2le)
            have hlog3 : Real.logb 2 (betaTwo α_max) = 3 := by rw [hEq]; exact logb_two_betaTwo_two
            have hdiv_le : 3 / aBits ≤ 3 / 19 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) haBits
            dsimp only [saveMax]; rw [hlog3]
            nlinarith only [hx_du, hD_lo, hdiv_le]
        have hexp1 : ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
          by_cases hle : ℓ ≤ n + r_d_cut / 2
          · rw [Nat.cast_sub hle, Nat.cast_add]; nlinarith only [hb1, hℓ_eq, hrd_half_R, hnR]
          · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; linarith
        have hexp2 : ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
          by_cases hle : d_b + ℓ ≤ n + D_star + r_d_cut / 2
          · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]
            nlinarith only [hb2, hdb_eq, hℓ_eq, hD_lt_DR, hrd_half_R, hnR]
          · rw [show n + D_star + r_d_cut / 2 - d_b - ℓ = 0 by omega, Nat.cast_zero]; linarith
        have hD_posR : (0 : ℝ) < (D_star : ℝ) := by exact_mod_cast hD_pos
        have hr_disc_gt1 : (1 : ℝ) < max 2 ((d_d : ℝ) / (D_star : ℝ)) :=
          lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
        have hr_cont_gt1 : (1 : ℝ) < α_max :=
          lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
        have hratio_le : max 2 ((d_d : ℝ) / (D_star : ℝ)) ≤ α_max := by
          refine max_le_max_left 2 ?_
          have heq : ad / dStar ab ad x = (d_d : ℝ) / D_R := by
            dsimp only [D_R, ad]; field_simp [hn_pos.ne', (show dStar ab ad x ≠ 0 by linarith)]
          rw [heq]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDR_pos hDR_le_D
        have hbeta_le : betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ))) ≤ betaTwo α_max :=
          betaTwo_mono hr_disc_gt1 hr_cont_gt1 hratio_le
        have hlogb_le : Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ≤
            Real.logb 2 (betaTwo α_max) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (betaTwo_pos hr_disc_gt1) hbeta_le
        have hlogb_lt6 : Real.logb 2 (betaTwo α_max) < 6 := by
          have hlt8 : α_max < 8 := max_lt (by norm_num)
            ((div_lt_iff₀ (by linarith only [hD_lo])).mpr (by linarith only [had, hD_lo]))
          exact (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (betaTwo_pos hr_cont_gt1)
            (betaTwo_strictMono hr_cont_gt1 (by norm_num : (1 : ℝ) < 8) hlt8)).trans
            logb_two_betaTwo_eight_lt_six
        have hrate_nn : (0 : ℝ) ≤ 1 / 2 - Real.logb 2 (betaTwo α_max) / aBits := by
          have hdiv_lt : Real.logb 2 (betaTwo α_max) / aBits < 6 / 19 := by
            rw [div_lt_iff₀ (by linarith only [haBits] : (0 : ℝ) < aBits)]
            linarith only [hlogb_lt6, haBits]
          linarith only [hdiv_lt]
        have hsave_ge : (n : ℝ) * saveMax ≤
            (D_star : ℝ) * (1 / 2 - Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits) := by
          have h1 : (n : ℝ) * saveMax = D_R * (1 / 2 - Real.logb 2 (betaTwo α_max) / aBits) := by
            dsimp only [D_R, saveMax]; ring
          have h2 := mul_le_mul_of_nonneg_right hDR_le_D hrate_nn
          have h3 : 1 / 2 - Real.logb 2 (betaTwo α_max) / aBits ≤
              1 / 2 - Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits := by
            have h4 := div_le_div_of_nonneg_right hlogb_le (by linarith only [haBits] : (0 : ℝ) ≤ aBits)
            linarith only [h4]
          exact (h1 ▸ h2).trans (mul_le_mul_of_nonneg_left h3 hD_posR.le)
        have hbeta_pow : (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star =
            q ^ ((D_star : ℝ) * Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits) :=
          rpow_eq_card_rpow_logb (F := F) hcard (by omega) (betaTwo_pos hr_disc_gt1) D_star
        have hexp3 : (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2) +
            (D_star : ℝ) * Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits ≤
            (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
          have hc : ((n + d_d - d_b : ℕ) : ℝ) = (n : ℝ) + (d_d : ℝ) - (d_b : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add]
          have hrew : (D_star : ℝ) * (1 / 2 - Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits) =
              (D_star : ℝ) / 2 - (D_star : ℝ) * Real.logb 2 (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) / aBits := by
            ring
          rw [hc]; nlinarith only [hb3, hdb_eq, hdd_eq, hℓ_eq, hsave_ge, hrew, hnR]
        have ht3_le : ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
              q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) ≤
            ((D_star : ℝ) + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
          rw [hbeta_pow, mul_assoc, ← Real.rpow_add hqpos]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hexp3]))
            (by positivity)
        have hcoeff : ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
            (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) ≤ PrefU := by
          have h1 : (r_d_cut : ℝ) + 1 ≤ (n : ℝ) + 1 := by
            have : (r_d_cut : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrd_le_n
            linarith only [this]
          have h2 : 1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1) ≤ 3 * ((n : ℝ) + 1) := by
            have hd_n : (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show d_d ≤ n by omega)
            have hD_n : (D_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show D_star ≤ n by omega)
            linarith only [hd_n, hD_n]
          have hpoly : ((r_d_cut : ℝ) + 1) * (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) ≤
              3 * ((n : ℝ) + 1) ^ 4 := by
            have hsq : ((r_d_cut : ℝ) + 1) * (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) ≤
                3 * ((n : ℝ) + 1) ^ 2 := by
              have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
              have hr : ((n : ℝ) + 1) * (3 * ((n : ℝ) + 1)) = 3 * ((n : ℝ) + 1) ^ 2 := by ring
              linarith only [hm, hr]
            have h24 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 :=
              pow_le_pow_right₀ (by linarith only [hnR]) (by decide : 2 ≤ 4)
            linarith only [hsq, h24]
          have hqpow : q ^ (shiftCap n) ≤ q ^ (shiftCap n + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
          have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul hqpow hpoly (by positivity) (by positivity))
            (by positivity : (0 : ℝ) ≤ q ^ (shiftCap n + 1))
          have hnn : (0 : ℝ) ≤ q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 := by positivity
          dsimp only [PrefU]
          have hr1 : ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
                (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) =
              q ^ (shiftCap n + 1) * (q ^ (shiftCap n) * (((r_d_cut : ℝ) + 1) *
                (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)))) := by ring
          have hr2 : q ^ (shiftCap n + 1) * (q ^ (shiftCap n + 1) * (3 * ((n : ℝ) + 1) ^ 4)) =
              3 * (q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4) := by ring
          linarith only [hmul2, hnn, hr1, hr2]
        calc smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
            ≤ _ := h7
          _ ≤ ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
                (q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
                 ((d_d : ℝ) + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) +
                 ((D_star : ℝ) + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add
                (add_le_add (Real.rpow_le_rpow_of_exponent_le hq1 hexp1)
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by positivity)))
                ht3_le) (by positivity)
          _ = ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
                (1 + ((d_d : ℝ) + 1) + ((D_star : ℝ) + 1)) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by ring
          _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)
      · have h1 := (smallSumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
          (boundIV_count_le hq4 hh hbd hsum)
        have hexp : ((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]
          have hdd_le : (d_d : ℝ) ≤ (d_b : ℝ) + (r_d_cut : ℝ) + ((shiftCap n) : ℝ) := by
            exact_mod_cast (show d_d ≤ d_b + r_d_cut + (shiftCap n) by omega)
          linarith
        have hcoeff : 2 * q ^ (shiftCap n) ≤ PrefU := by
          have hnn : (0 : ℝ) ≤ q ^ (shiftCap n) := by positivity
          have hr : PrefU = 12 * (q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4) := by
            dsimp only [PrefU]; ring
          linarith only [hqh_le_U, hnn, hr]
        calc smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
            ≤ 2 * q ^ (shiftCap n) * q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := h1
          _ ≤ 2 * q ^ (shiftCap n) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by positivity)
          _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)

set_option maxHeartbeats 2000000 in
/-- **Per-degree 5-bound dispatch using `ASVandermondeBoundMax2`** (exact mirror of
`LargePrimeMeasure.sum3_large_prime_per_ell_le`, handling the `ad / dStar < 2` subcase cleanly). -/
lemma sum3_large_prime_per_ell_max2_le {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBoundMax2 F a) {h : F[X]} (hh : h ≠ 0)
    {n d_b d_d ℓ : ℕ}
    (hhn : h.natDegree < n)
    (hn : max 1000000 (2000 * (shiftCap n) + 10000) ≤ n)
    (hbd : d_b ≤ d_d)
    (hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ))
    (hsumR : (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ))
    (hℓ_lo : Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) < ℓ) :
    let m := n - d_b - d_d
    let T_pow := Nat.ceil ((1 / 500 : ℝ) * ((m : ℝ) / 4))
    let r_d_cut := T_pow / 4
    smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      12 * (Fintype.card F : ℝ) ^ (shiftCap n + 1) * (Fintype.card F : ℝ) ^ (shiftCap n + 1) *
        ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := by
  intro m T_pow r_d_cut
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hn_big : 1000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith
    exact_mod_cast this
  have hsum : d_b + d_d ≤ n := by omega
  set aBits : ℝ := (a : ℝ)
  set ab : ℝ := (d_b : ℝ) / (n : ℝ)
  set ad : ℝ := (d_d : ℝ) / (n : ℝ)
  set x : ℝ := (ℓ : ℝ) / (n : ℝ)
  have haBits : (19 : ℝ) ≤ aBits := by simp only [aBits]; exact_mod_cast ha
  have hab0 : (0 : ℝ) ≤ ab := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have habd : ab ≤ ad := div_le_div_of_nonneg_right (by exact_mod_cast hbd) hn_pos.le
  have had : ad ≤ 55 / 100 := (div_le_iff₀ hn_pos).mpr hdd
  have hsum_ab : ab + ad ≤ 969 / 1000 := by
    rw [show ab + ad = ((d_b : ℝ) + (d_d : ℝ)) / (n : ℝ) by ring, div_le_iff₀ hn_pos]; exact hsumR
  have hℓ_R : (3 / 1000 : ℝ) * (n : ℝ) ≤ (ℓ : ℝ) := by
    have h1 := Nat.le_ceil ((3 / 1000 : ℝ) * (n : ℝ))
    have h2 : (Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ)) : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_lo
    linarith
  have hx : 3 / 1000 ≤ x := (le_div_iff₀ hn_pos).mpr hℓ_R
  have hℓ_pos : 1 ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast h1
  set PrefU : ℝ := 12 * q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4
  have hbase1_U : (1 : ℝ) ≤ q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1) (one_le_pow₀ hq1))
      (one_le_pow₀ (by linarith))
  have hPrefU_ge1 : (1 : ℝ) ≤ PrefU := by dsimp only [PrefU]; linarith
  have hqh_le_U : q ^ (shiftCap n) ≤ q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 := by
    have h1 : (1 : ℝ) ≤ q ^ (shiftCap n + 1) := one_le_pow₀ hq1
    have h2 : q ^ (shiftCap n) ≤ q ^ (shiftCap n + 1) := pow_le_pow_right₀ hq1 (Nat.le_succ _)
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    calc q ^ (shiftCap n) = 1 * q ^ (shiftCap n) * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
  have hdb_eq : (d_b : ℝ) = (n : ℝ) * ab := by simp only [ab]; field_simp [hn_pos.ne']
  have hdd_eq : (d_d : ℝ) = (n : ℝ) * ad := by simp only [ad]; field_simp [hn_pos.ne']
  have hℓ_eq : (ℓ : ℝ) = (n : ℝ) * x := by simp only [x]; field_simp [hn_pos.ne']
  rcases lemma1_five_bound_cases haBits hab0 habd had hsum_ab hx with
    ⟨_, hbI⟩ | ⟨_, _, hbII⟩ | ⟨_, hbIV⟩ | ⟨hvVI, hxVI, _⟩ | ⟨hD_lo, had_sub_D, hbVII⟩
  · -- Branch 1: Bound I
    have h1 := (smallSumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
      ((smallSumN_P2_ne_zero_le_smallSumN_P2' h n d_b d_d ℓ).trans (boundI_count_le hsum))
    have hexp : ((n + ℓ - min (2 * ℓ) (m / 2) : ℕ) : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      have hle_sub : min (2 * ℓ) (m / 2) ≤ n + ℓ := le_trans (min_le_right _ _) (by omega)
      rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
      have hm_cast : (m : ℝ) = (n : ℝ) * (1 - ab - ad) := by
        rw [show (m : ℝ) = (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)],
          hdb_eq, hdd_eq]; ring
      have hm2 : (n : ℝ) * (1 - ab - ad) / 2 - 1 / 2 ≤ ((m / 2 : ℕ) : ℝ) := by
        have hdivR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
        linarith
      unfold boundI at hbI
      have hb1 : -x ≤ -(3 / 1000 : ℝ) := (le_max_left _ _).trans hbI
      have hb2 : x - (1 - ab - ad) / 2 ≤ -(3 / 1000 : ℝ) := (le_max_right _ _).trans hbI
      rcases le_total (2 * (ℓ : ℝ)) ((m / 2 : ℕ) : ℝ) with hmin | hmin
      · rw [min_eq_left hmin]; nlinarith only [hb1, hℓ_eq, hnR]
      · rw [min_eq_right hmin]; nlinarith only [hb2, hm2, hℓ_eq, hnR]
    calc smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
        ≤ q ^ ((n + ℓ - min (2 * ℓ) (m / 2) : ℕ) : ℝ) := h1
      _ ≤ q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1 hexp
      _ = 1 * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) := (one_mul _).symm
      _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hPrefU_ge1 (Real.rpow_nonneg hqpos.le _)
  · exact sum3_closeII_max2 hh hn_big hbd hsum hbII
  · -- Branch 3: Bound IV
    have h1 := (smallSumN_P2_small_pow_d_le_ne_zero' h n d_b d_d ℓ r_d_cut).trans
      (boundIV_count_le hq4 hh hbd hsum)
    unfold boundIV at hbIV
    have hexp : ((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) ≤ (1 - 1 / 1000 : ℝ) * (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; nlinarith only [hbIV, hdb_eq, hdd_eq, hℓ_eq, hnR]
    have hcoeff : 2 * q ^ (shiftCap n) ≤ PrefU := by
      have hnn : (0 : ℝ) ≤ q ^ (shiftCap n) := by positivity
      have hr : PrefU = 12 * (q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4) := by
        dsimp only [PrefU]; ring
      linarith only [hqh_le_U, hnn, hr]
    calc smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
        ≤ 2 * q ^ (shiftCap n) * q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := h1
      _ ≤ 2 * q ^ (shiftCap n) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by positivity)
      _ ≤ PrefU * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hqpos.le _)
  · exact sum3_closeVI_max2 hcard ha hh hn_big hbd hsum hdd hℓ_pos hhn hvVI hxVI
  · exact sum3_large_prime_branch5_max2_le hcard ha hAS hh hhn hn hbd hdd hsumR hℓ_lo hD_lo had_sub_D hbVII

end ChowlaAndTwinPrimeOverFqT
end
