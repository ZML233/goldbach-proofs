import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarData
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeThreshold

/- NearRate -/
section
/-
Adapted for the pinned compiler version 4.36 from Zach Conn, char2-chowla-twin-primes db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn.
Apache License 2.0. See LICENSE and the notices in SignBStatements.
Changes include splitting modules, adjusting dependencies and resource limits,
and restricting to the lemmas needed here.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

set_option maxHeartbeats 1000000 in
/-- Exact Fourier expansion for the count of `d ∈ monicOfDegree F d_d` with `a' ∣ c' * d + h'`
when `d_d < d_a'`. -/
lemma sum2_card_Dfin_lt {a d_a' d_d : ℕ} (ha0 : a ≠ 0) (hdd_lt : d_d < d_a')
    {a' c' h' : (GaloisField 2 a)[X]}
    (ha' : a' ∈ monicOfDegree (GaloisField 2 a) d_a') (hcop : IsCoprime c' a') :
    let F := GaloisField 2 a
    ((2 ^ a : ℕ) : ℤ) ^ (d_a' - d_d) *
      (((monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h')).card : ℤ) =
    ∑ r ∈ (finite_degree_lt (F := F) (d_a' - d_d)).toFinset,
      psi2 a (resMod a' (r * Polynomial.X ^ d_d)) *
      psi2 a (resMod a' (r * h' * polyInvMod a' c')) := by
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ a := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a ha0]
  set d₀ := (h' * polyInvMod a' c') %ₘ a'
  have hd₀_lt : d₀.degree < (d_a' : WithBot ℕ) := by
    have h := Polynomial.degree_modByMonic_lt (h' * polyInvMod a' c') ha'.1
    rwa [Polynomial.degree_eq_natDegree ha'.1.ne_zero, ha'.2] at h
  have hset_eq : (monicOfDegree_finite (F := F) d_d).toFinset.filter (fun d ↦ a' ∣ c' * d + h') =
      if d₀ ∈ monicOfDegree F d_d then {d₀} else ∅ := by
    ext d
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, dvd_mul_add_iff_dvd_add_mod ha'.1 hcop]
    constructor
    · rintro ⟨hd, hdvd⟩
      have hdeg_sum : (d + d₀).degree < a'.degree := by
        rw [Polynomial.degree_eq_natDegree ha'.1.ne_zero, ha'.2]
        refine lt_of_le_of_lt (Polynomial.degree_add_le d d₀) (max_lt ?_ hd₀_lt)
        rw [Polynomial.degree_eq_natDegree hd.1.ne_zero, hd.2]; exact_mod_cast hdd_lt
      have hsum0 : d + d₀ = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_sum
      have hd_eq : d = d₀ := by
        calc d = d + (d₀ + d₀) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = (d + d₀) + d₀ := by ring
          _ = d₀ := by rw [hsum0, zero_add]
      subst hd_eq
      simp [hd]
    · intro hmem
      split_ifs at hmem with hd₀m
      · rw [Finset.mem_singleton.mp hmem]
        exact ⟨hd₀m, by rw [CharTwo.add_self_eq_zero]; exact dvd_zero _⟩
      · simp at hmem
  have hcard_eq : (((monicOfDegree_finite (F := F) d_d).toFinset.filter
      (fun d ↦ a' ∣ c' * d + h')).card : ℤ) =
      if (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) then 1 else 0 := by
    rw [hset_eq]
    have hiff : d₀ ∈ monicOfDegree F d_d ↔ (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) := by
      constructor
      · intro hd₀m
        have hlt := Polynomial.degree_sub_lt_left (p := d₀) (q := Polynomial.X ^ d_d)
          (by rw [Polynomial.degree_eq_natDegree hd₀m.1.ne_zero, hd₀m.2, Polynomial.degree_X_pow])
          hd₀m.1.ne_zero (by rw [hd₀m.1.leadingCoeff, (Polynomial.monic_X_pow d_d).leadingCoeff])
        rw [CharTwo.sub_eq_add, Polynomial.degree_eq_natDegree hd₀m.1.ne_zero, hd₀m.2] at hlt
        exact hlt
      · intro hlt
        have hX : (Polynomial.X ^ d_d : F[X]) ∈ monicOfDegree F d_d :=
          ⟨Polynomial.monic_X_pow d_d, Polynomial.natDegree_X_pow d_d⟩
        have hltX : (d₀ + Polynomial.X ^ d_d).degree < (Polynomial.X ^ d_d : F[X]).degree := by
          rwa [Polynomial.degree_X_pow]
        have heq : d₀ = Polynomial.X ^ d_d + (d₀ + Polynomial.X ^ d_d) := by
          rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
        rw [heq]
        refine ⟨hX.1.add_of_left hltX, ?_⟩
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hltX, Polynomial.natDegree_X_pow]
    by_cases h1 : d₀ ∈ monicOfDegree F d_d
    · simp [h1, hiff.mp h1]
    · simp [h1, show ¬ (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) from fun h ↦ h1 (hiff.mpr h)]
  have hR_lt : (d₀ + Polynomial.X ^ d_d).degree < (d_a' : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hd₀_lt ?_)
    rw [Polynomial.degree_X_pow]; exact_mod_cast hdd_lt
  have hfour := sum_psi2_resMod_degreeLT hcard ha' hdd_lt hR_lt
  dsimp only
  rw [hcard_eq]
  have hLHS_eq : ((2 ^ a : ℕ) : ℤ) ^ (d_a' - d_d) *
      (if (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) then (1 : ℤ) else 0) =
      if (d₀ + Polynomial.X ^ d_d).degree < (d_d : WithBot ℕ) then ((Fintype.card F ^ (d_a' - d_d) : ℕ) : ℤ) else 0 := by
    rw [hcard]; split_ifs <;> simp
  rw [hLHS_eq, ← hfour]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hres_eq : resMod a' (r * (d₀ + Polynomial.X ^ d_d)) =
      resMod a' (r * Polynomial.X ^ d_d) + resMod a' (r * h' * polyInvMod a' c') := by
    rw [mul_add, resMod_add, add_comm]
    congr 1
    have hdvd : a' ∣ r * h' * polyInvMod a' c' - r * d₀ := by
      have hdiv := Polynomial.modByMonic_add_div (h' * polyInvMod a' c') a'
      have h1 : a' ∣ h' * polyInvMod a' c' - d₀ :=
        ⟨(h' * polyInvMod a' c') /ₘ a', by linear_combination hdiv.symm⟩
      have h2 : r * h' * polyInvMod a' c' - r * d₀ = r * (h' * polyInvMod a' c' - d₀) := by ring
      rw [h2]; exact dvd_mul_of_dvd_right h1 r
    exact (resMod_congr ha'.1 hdvd).symm
  rw [hres_eq, psi2_add a _ _ (pow_two_pow_eq_self_of_card (GaloisField.card 2 a ha0) _)
    (pow_two_pow_eq_self_of_card (GaloisField.card 2 a ha0) _)]



set_option maxHeartbeats 2000000 in
/-- Pure real-arithmetic heart of `sum2_rawQuads_bound`: bounds `q^(n - d_b) * InnerRHS`
using `sum2_region_bounds` and `sum2_rate_of_le_slack`. -/
lemma sum2_rate_algebra {q : ℝ} (hq_ge : ((2 : ℝ) ^ (19 : ℕ)) ≤ q)
    {n d_b d_d d_g : ℕ}
    (hn_ge1 : 1000000 ≤ n) (hn_dg : 4000 * d_g + 10000 ≤ n)
    (hdd_le_db : d_d ≤ d_b)
    (hsum_gt : (969 / 1000 : ℝ) * (n : ℝ) < (d_b : ℝ) + (d_d : ℝ))
    (hsum_lt : d_b + d_d < n) :
    let d_c' := n - d_d - d_g
    let D_c := (d_c' + 3) / 4
    let D_v := (d_c' + 1) / 4
    q ^ (n - d_b) *
      ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) +
        2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ))) ≤
      (20 * q * ((n : ℝ) + 1) ^ 2 + 2) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
  dsimp only
  have hqpos : (0 : ℝ) < q := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (19 : ℕ) by positivity]
  have hq1 : (1 : ℝ) ≤ q := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set d_c' := n - d_d - d_g
  set D_c := (d_c' + 3) / 4
  set D_v := (d_c' + 1) / 4
  have hDc_pos : 1 ≤ D_c := by omega
  have hDc_R_pos : (0 : ℝ) < (D_c : ℝ) := by exact_mod_cast hDc_pos
  have hDc_le_n : (D_c : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : D_c ≤ n)
  have hDc_lo : (1 / 10 : ℝ) * (n : ℝ) ≤ (D_c : ℝ) := by
    have h1 : n ≤ 10 * D_c := by omega
    have h1R : (n : ℝ) ≤ 10 * (D_c : ℝ) := by exact_mod_cast h1
    linarith only [h1R]
  have hpiece1 :
      q ^ (n - d_b) * ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
        q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) ≤
      20 * q * ((n : ℝ) + 1) ^ 2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
    have hbeta_ge1 : (1 : ℝ) ≤ betaTwo (601 / 100) := by
      have h := two_mul_lt_betaTwo (by norm_num : (1 : ℝ) < 601 / 100)
      linarith only [h]
    have hpref : 10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q ≤
        20 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c := by
      have h2 : (1 : ℝ) ≤ (betaTwo (601 / 100)) ^ D_c := one_le_pow₀ hbeta_ge1
      have h3 : ((D_c : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        nlinarith only [hDc_R_pos, hDc_le_n]
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hn_pos]
      have hA : 10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c ≤
          10 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
          (pow_nonneg (by linarith only [hbeta_ge1]) _)
      have hB : 10 * q ≤ 10 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c := by
        calc 10 * q = 10 * q * 1 * 1 := by ring
          _ ≤ 10 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by norm_num) (by positivity)
      linarith only [hA, hB]
    set E2' : ℝ := ((n : ℝ) - (((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2)) / (D_c : ℝ)
    have hE2'_ge : 535 / 2062 - 1 / 2000 ≤ E2' := by
      set b_frac : ℝ := (d_b : ℝ) / (n : ℝ)
      set d_frac : ℝ := (d_d : ℝ) / (n : ℝ)
      have hreg := sum2_region_bounds (b_frac := b_frac) (d_frac := d_frac)
        (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast hdd_le_db) hn_pos.le)
        (by rw [← add_div, le_div_iff₀ hn_pos]; linarith only [hsum_gt])
        (by rw [← add_div, div_le_one hn_pos]; exact_mod_cast hsum_lt.le)
      have hE2_lo : 535 / 2062 ≤ 4 * (b_frac / (1 - d_frac) - 1) + 1 / 2 := hreg.2.2.2
      have hdd_lt_nR : (d_d : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : d_d < n)
      have hnd_pos : (0 : ℝ) < (n : ℝ) - (d_d : ℝ) := by linarith only [hdd_lt_nR]
      have hsum_leR : (d_b : ℝ) + (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsum_lt.le
      have hM_nonneg : (0 : ℝ) ≤ (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) := by linarith only [hsum_leR]
      have hM_le : (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) ≤ (31 / 1000 : ℝ) * (n : ℝ) := by linarith only [hsum_gt]
      have h1d_eq : 1 - d_frac = ((n : ℝ) - (d_d : ℝ)) / (n : ℝ) := by
        simp only [d_frac]; field_simp [hn_pos.ne']
      have hE2_eq : 4 * (b_frac / (1 - d_frac) - 1) + 1 / 2 =
          1 / 2 - 4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ)) := by
        rw [h1d_eq]; simp only [b_frac]
        field_simp [hn_pos.ne', hnd_pos.ne']; ring
      have hE2'_ge_M : 1 / 2 - ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / (D_c : ℝ) ≤ E2' := by
        have hndbR : ((n - d_b : ℕ) : ℝ) = (n : ℝ) - (d_b : ℝ) := by rw [Nat.cast_sub (by omega)]
        have hdc'R : (d_c' : ℝ) = (n : ℝ) - (d_d : ℝ) - (d_g : ℝ) := by
          simp only [d_c']; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have hdg0 : (0 : ℝ) ≤ (d_g : ℝ) := Nat.cast_nonneg _
        have hnum_le : (n : ℝ) - (((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2) =
            (D_c : ℝ) / 2 - ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) + (d_g : ℝ) := by
          rw [hndbR, hdc'R]; ring
        simp only [E2']; rw [hnum_le]
        have hstep : ((D_c : ℝ) / 2 - ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ))) / (D_c : ℝ) =
            1 / 2 - ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / (D_c : ℝ) := by field_simp [hDc_R_pos.ne']
        rw [← hstep]
        exact div_le_div_of_nonneg_right (by linarith only [hdg0]) hDc_R_pos.le
      have hDc_ge_qtr : ((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) / 4 ≤ (D_c : ℝ) := by
        have h1 : n - d_d - d_g ≤ 4 * D_c := by omega
        have hR : ((n - d_d - d_g : ℕ) : ℝ) ≤ 4 * (D_c : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hR; linarith only [hR]
      have h1R : 2 * (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * d_d ≤ n)
      have h2R : 4000 * (d_g : ℝ) + 10000 ≤ (n : ℝ) := by exact_mod_cast hn_dg
      have hndg_pos : (499 / 1000 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (d_d : ℝ) - (d_g : ℝ) := by
        linarith only [h1R, h2R]
      have hnd_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (d_d : ℝ) := by linarith only [h1R]
      have hdg_le_n : 4000 * (d_g : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4000 * d_g ≤ n)
      have hdg0 : (0 : ℝ) ≤ (d_g : ℝ) := Nat.cast_nonneg _
      have hndg_gt0 : (0 : ℝ) < (n : ℝ) - (d_d : ℝ) - (d_g : ℝ) := by linarith only [hndg_pos, hn_pos]
      have hdiff_le : ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / (D_c : ℝ) -
          4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ)) ≤ 1 / 2000 := by
        have h1 : ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / (D_c : ℝ) ≤
            4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) := by
          rw [div_le_div_iff₀ hDc_R_pos hndg_gt0]
          nlinarith only [hM_nonneg, hDc_ge_qtr]
        have h2 : 4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) -
            4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) / ((n : ℝ) - (d_d : ℝ)) =
            4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) * (d_g : ℝ) /
              (((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) * ((n : ℝ) - (d_d : ℝ))) := by
          field_simp [hnd_pos.ne', hndg_gt0.ne']; ring
        have h3 : 4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) * (d_g : ℝ) /
            (((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) * ((n : ℝ) - (d_d : ℝ))) ≤ 1 / 2000 := by
          rw [div_le_iff₀ (mul_pos hndg_gt0 hnd_pos)]
          have hnum_ub : 4 * ((n : ℝ) - (d_b : ℝ) - (d_d : ℝ)) * (d_g : ℝ) ≤
              (31 / 1000000 : ℝ) * (n : ℝ) ^ 2 := by
            nlinarith only [hM_nonneg, hM_le, hdg0, hdg_le_n, hn_pos]
          have hden_lb : (499 / 2000 : ℝ) * (n : ℝ) ^ 2 ≤
              ((n : ℝ) - (d_d : ℝ) - (d_g : ℝ)) * ((n : ℝ) - (d_d : ℝ)) := by
            nlinarith only [hndg_pos, hnd_ge, hn_pos]
          nlinarith only [hnum_ub, hden_lb, hn_pos]
        linarith only [h1, h2, h3]
      linarith only [hE2_lo, hE2_eq, hE2'_ge_M, hdiff_le]
    have hrate : betaTwo (601 / 100) * q ^ (-E2') ≤ q ^ (-(1 / 2000 : ℝ)) :=
      sum2_rate_of_le_slack hq_ge (by norm_num) le_rfl hE2'_ge
    have hpow_rate : (betaTwo (601 / 100)) ^ D_c * q ^ ((((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2)) ≤
        q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
      have hrew : (betaTwo (601 / 100)) ^ D_c * q ^ ((((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2)) =
          (betaTwo (601 / 100) * q ^ (-E2')) ^ D_c * q ^ (n : ℝ) := by
        rw [mul_pow, mul_assoc, ← Real.rpow_natCast (q ^ (-E2')) D_c, ← Real.rpow_mul hqpos.le,
          ← Real.rpow_add hqpos]
        congr 2
        simp only [E2']; field_simp [hDc_R_pos.ne']; ring
      rw [hrew]
      calc (betaTwo (601 / 100) * q ^ (-E2')) ^ D_c * q ^ (n : ℝ)
          ≤ (q ^ (-(1 / 2000 : ℝ))) ^ D_c * q ^ (n : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀
              (mul_nonneg (betaTwo_pos (by norm_num)).le (Real.rpow_nonneg hqpos.le _)) hrate D_c)
              (Real.rpow_nonneg hqpos.le _)
        _ = q ^ ((n : ℝ) - (D_c : ℝ) / 2000) := by
            rw [← Real.rpow_natCast (q ^ (-(1 / 2000 : ℝ))) D_c, ← Real.rpow_mul hqpos.le,
              ← Real.rpow_add hqpos]
            congr 1; ring
        _ ≤ q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hDc_lo])
    calc q ^ (n - d_b) * ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2))
        ≤ q ^ (n - d_b) * ((20 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hqpos.le _))
            (pow_nonneg hqpos.le _)
      _ = 20 * q * ((n : ℝ) + 1) ^ 2 *
          ((betaTwo (601 / 100)) ^ D_c * q ^ (((n - d_b : ℕ) : ℝ) + (d_c' : ℝ) - (D_c : ℝ) / 2)) := by
          rw [← Real.rpow_natCast q (n - d_b)]
          have h1 : q ^ ((n - d_b : ℕ) : ℝ) * ((20 * q * ((n : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c) *
              q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) =
              20 * q * ((n : ℝ) + 1) ^ 2 * ((betaTwo (601 / 100)) ^ D_c *
                (q ^ ((n - d_b : ℕ) : ℝ) * q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2))) := by ring
          rw [h1, ← Real.rpow_add hqpos]; congr 3; ring
      _ ≤ 20 * q * ((n : ℝ) + 1) ^ 2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_rate (by positivity)
  have hpiece2 :
      q ^ (n - d_b) * (2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ))) ≤
      2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by
    have h12_le : (12 : ℝ) ≤ q ^ (4 / 19 : ℝ) := by
      have h2_le : (2 : ℝ) ≤ q ^ (1 / 19 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ)) hq_ge (by norm_num : (0 : ℝ) ≤ 1 / 19)
        rwa [← Real.rpow_natCast (2 : ℝ) 19, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (19 : ℕ) * (1 / 19 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      calc (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (q ^ (1 / 19 : ℝ)) ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) h2_le (by norm_num)
        _ = q ^ (4 / 19 : ℝ) := by rw [← Real.rpow_mul hqpos.le]; norm_num
    have h12_pow : (12 : ℝ) ^ D_v ≤ q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) := by
      calc (12 : ℝ) ^ D_v ≤ (q ^ (4 / 19 : ℝ)) ^ D_v := pow_le_pow_left₀ (by norm_num) h12_le D_v
        _ = q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) := by
            rw [← Real.rpow_natCast (q ^ (4 / 19 : ℝ)) D_v, ← Real.rpow_mul hqpos.le]
    have hDv_lo : (1 / 9 : ℝ) * (n : ℝ) ≤ (D_v : ℝ) := by
      have h1 : n ≤ 9 * D_v := by omega
      have h1R : (n : ℝ) ≤ 9 * (D_v : ℝ) := by exact_mod_cast h1
      linarith only [h1R]
    have hexp2 : (4 / 19 : ℝ) * (D_v : ℝ) + ((n - d_b : ℕ) : ℝ) + ((d_c' : ℝ) - (D_v : ℝ)) ≤
        (1 - 1 / 20000 : ℝ) * (n : ℝ) := by
      have hndbR : ((n - d_b : ℕ) : ℝ) = (n : ℝ) - (d_b : ℝ) := by rw [Nat.cast_sub (by omega)]
      have hdc'R : (d_c' : ℝ) ≤ (n : ℝ) - (d_d : ℝ) := by
        have hle : d_c' + d_d ≤ n := by omega
        have hR : (d_c' : ℝ) + (d_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
        linarith only [hR]
      linarith only [hDv_lo, hndbR, hdc'R, hsum_gt]
    calc q ^ (n - d_b) * (2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)))
        ≤ q ^ (n - d_b) * (2 * q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) * q ^ ((d_c' : ℝ) - (D_v : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12_pow (by norm_num))
              (Real.rpow_nonneg hqpos.le _))
            (pow_nonneg hqpos.le _)
      _ = 2 * q ^ ((4 / 19 : ℝ) * (D_v : ℝ) + ((n - d_b : ℕ) : ℝ) + ((d_c' : ℝ) - (D_v : ℝ))) := by
          rw [← Real.rpow_natCast q (n - d_b)]
          have h1 : q ^ ((n - d_b : ℕ) : ℝ) *
              (2 * q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) * q ^ ((d_c' : ℝ) - (D_v : ℝ))) =
              2 * (q ^ ((4 / 19 : ℝ) * (D_v : ℝ)) * q ^ ((n - d_b : ℕ) : ℝ) *
                q ^ ((d_c' : ℝ) - (D_v : ℝ))) := by ring
          rw [h1, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      _ ≤ 2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) (by norm_num)
  calc q ^ (n - d_b) * ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
        q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2) + 2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ)))
      = q ^ (n - d_b) * ((10 * q * ((D_c : ℝ) + 1) ^ 2 * (betaTwo (601 / 100)) ^ D_c + 10 * q) *
          q ^ ((d_c' : ℝ) - (D_c : ℝ) / 2)) +
        q ^ (n - d_b) * (2 * (12 : ℝ) ^ D_v * q ^ ((d_c' : ℝ) - (D_v : ℝ))) := by ring
    _ ≤ 20 * q * ((n : ℝ) + 1) ^ 2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) +
        2 * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := add_le_add hpiece1 hpiece2
    _ = (20 * q * ((n : ℝ) + 1) ^ 2 + 2) * q ^ ((1 - 1 / 20000 : ℝ) * (n : ℝ)) := by ring

end ChowlaAndTwinPrimeOverFqT
end
