import Mathlib
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.TriangleLogSaving.X05.MacroBase
import Conjectures.TriangleLogSaving.X05.PrimeBounds


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Semi

open Finset Filter
open AM110Seed AM110Tent AM110Proof
open AnalyticNumberTheory.RiemannZeta
open X05Tents X05Macro X05Prime
open scoped Classical ArithmeticFunction

/-! ### 1. Semiprime Band Definitions & Elementary Size Bounds -/

/-- Lower prime cutoff `P1 n = ⌊(2 * N)^(1/3)⌋₊`. Every `p > P1 n` satisfies `2 * N < p^3`. -/
def P1 (n : ℕ) : ℕ := ⌊(2 * (N05 n : ℝ)) ^ (1 / 3 : ℝ)⌋₊

/-- Upper prime cutoff `P2 n = ⌊2^(10*n) / (L05 n)^3⌋₊`. -/
def P2 (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ (10 * n) / (L05 n) ^ 3⌋₊

/-- Band of primes `p ∈ (P1 n, P2 n]`. -/
def pBand (n : ℕ) : Finset ℕ := (Ioc (P1 n) (P2 n)).filter Nat.Prime

/-- Target semiprime set `semiSet n ⊆ Icc 1 (N05 n)`: shifts `i` such that `N05 n + i = p * q`
with `p ∈ pBand n` and `q` prime. -/
def semiSet (n : ℕ) : Finset ℕ :=
  (Icc 1 (N05 n)).filter (fun i => ∃ p ∈ pBand n, ∃ q : ℕ, q.Prime ∧ N05 n + i = p * q)

/-- Lower density proxy `μQ_lo n = ∑ p ∈ pBand n, 1 / (p * log(2*N / p))`. -/
def μQ_lo (n : ℕ) : ℝ :=
  ∑ p ∈ pBand n, (1 : ℝ) / ((p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ)))

/-- Upper density proxy `μQ_hi n = ∑ p ∈ pBand n, 1 / (p * log(N / p))`. -/
def μQ_hi (n : ℕ) : ℝ :=
  ∑ p ∈ pBand n, (1 : ℝ) / ((p : ℝ) * Real.log ((N05 n : ℝ) / (p : ℝ)))

lemma semiSet_sub (n : ℕ) : semiSet n ⊆ Icc 1 (N05 n) := filter_subset _ _

lemma pBand_coprime (n : ℕ) :
    ∀ p₁ ∈ pBand n, ∀ p₂ ∈ pBand n, p₁ ≠ p₂ → Nat.Coprime p₁ p₂ := by
  intro p₁ h1 p₂ h2 hne
  exact (Nat.coprime_primes (mem_filter.mp h1).2 (mem_filter.mp h2).2).mpr hne

lemma eight_thousand_cube_le_pow {n : ℕ} (hn : 20 ≤ n) :
    (8000 : ℝ) * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k : ℝ) + 1) ^ 3 ≤ 4 * (k : ℝ) ^ 3 := by
      have h1 : (k : ℝ) + 1 ≤ (3 / 2 : ℝ) * (k : ℝ) := by linarith only [hkR]
      have h2 : ((k : ℝ) + 1) ^ 3 ≤ ((3 / 2 : ℝ) * (k : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith only [hkR]) h1 3
      have h3 : ((3 / 2 : ℝ) * (k : ℝ)) ^ 3 = (27 / 8 : ℝ) * (k : ℝ) ^ 3 := by ring
      have hk3 : 0 ≤ (k : ℝ) ^ 3 := pow_nonneg (by linarith only [hkR]) 3
      linarith only [h2, h3, hk3]
    have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
    push_cast; rw [hpow]; linarith only [ih, hstep]

lemma P1_bounds {n : ℕ} (hn : 10 ≤ n) :
    2 ^ (6 * n) ≤ P1 n ∧ P1 n ≤ 2 ^ (7 * n) ∧ 2 * N05 n < (P1 n + 1) ^ 3 ∧
    (P1 n : ℝ) ≤ (2 * (N05 n : ℝ)) ^ (1 / 3 : ℝ) ∧
    (2 * (N05 n : ℝ)) ^ (1 / 3 : ℝ) < (P1 n : ℝ) + 1 := by
  have h2N_pos : (0 : ℝ) < 2 * (N05 n : ℝ) := by exact_mod_cast (by have := N05_pos n; omega : 0 < 2 * N05 n)
  have hfl_le : (P1 n : ℝ) ≤ (2 * (N05 n : ℝ)) ^ (1 / 3 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg h2N_pos.le _)
  have hfl_lt : (2 * (N05 n : ℝ)) ^ (1 / 3 : ℝ) < (P1 n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcube : ((2 * (N05 n : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 = 2 * (N05 n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]
    norm_num
  have hlo_R : ((2 ^ (6 * n) : ℕ) : ℝ) ≤ (2 * (N05 n : ℝ)) ^ (1 / 3 : ℝ) := by
    have h1 : ((2 ^ (6 * n) : ℕ) : ℝ) ^ 3 ≤ 2 * (N05 n : ℝ) := by
      unfold N05; push_cast; rw [← pow_mul]
      have hle : (2 : ℝ) ^ (6 * n * 3) ≤ (2 : ℝ) ^ (20 * n) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 * n * 3 ≤ 20 * n)
      linarith only [hle, show (0 : ℝ) < (2 : ℝ) ^ (20 * n) by positivity]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2; push_cast; exact h2
  have hhi_R : (2 * (N05 n : ℝ)) ^ (1 / 3 : ℝ) ≤ ((2 ^ (7 * n) : ℕ) : ℝ) := by
    have h1 : 2 * (N05 n : ℝ) ≤ ((2 ^ (7 * n) : ℕ) : ℝ) ^ 3 := by
      unfold N05; push_cast; rw [← pow_mul]
      have h21 : 2 * (2 : ℝ) ^ (20 * n) = (2 : ℝ) ^ (20 * n + 1) := by rw [pow_succ]; ring
      rw [h21]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 * n + 1 ≤ 7 * n * 3)
    have h2 := Real.rpow_le_rpow h2N_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2; push_cast; exact h2
  have hlo : 2 ^ (6 * n) ≤ P1 n := (Nat.le_floor_iff (Real.rpow_nonneg h2N_pos.le _)).mpr hlo_R
  have hhi : P1 n ≤ 2 ^ (7 * n) := by
    have : (P1 n : ℝ) ≤ ((2 ^ (7 * n) : ℕ) : ℝ) := hfl_le.trans hhi_R
    exact_mod_cast this
  have hlt_cube : 2 * N05 n < (P1 n + 1) ^ 3 := by
    have hR : 2 * (N05 n : ℝ) < ((P1 n : ℝ) + 1) ^ 3 := by
      rw [← hcube]; exact pow_lt_pow_left₀ hfl_lt (Real.rpow_nonneg h2N_pos.le _) (by decide)
    exact_mod_cast hR
  exact ⟨hlo, hhi, hlt_cube, hfl_le, hfl_lt⟩

lemma P2_bounds {n : ℕ} (hn : 20 ≤ n) :
    2 ^ (8 * n) ≤ P2 n ∧
    (1 / 2 : ℝ) * (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3 ≤ (P2 n : ℝ) ∧
    (P2 n : ℝ) ≤ (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3 ∧
    P1 n < P2 n ∧ (P2 n) ^ 2 < N05 n := by
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLhi := (L05_bounds hn10).2
  have hLlo := (L05_bounds hn10).1
  have hL3 : (L05 n) ^ 3 ≤ (2 : ℝ) ^ (2 * n) := by
    have h1 : (L05 n) ^ 3 ≤ (20 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ hLpos.le hLhi 3
    have h2 : (20 * (n : ℝ)) ^ 3 = 8000 * (n : ℝ) ^ 3 := by ring
    linarith only [h1, h2, eight_thousand_cube_le_pow hn]
  have hratio_ge : (2 : ℝ) ^ (8 * n) ≤ (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ (8 * n) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (10 * n) := by
      rw [← pow_add]; congr 1; omega
    calc
      (2 : ℝ) ^ (8 * n) * (L05 n) ^ 3 ≤ (2 : ℝ) ^ (8 * n) * (2 : ℝ) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left hL3 (by positivity)
      _ = (2 : ℝ) ^ (10 * n) := hpow
  have hlo : 2 ^ (8 * n) ≤ P2 n := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    exact_mod_cast hratio_ge
  have hhi : (P2 n : ℝ) ≤ (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3 := Nat.floor_le (by positivity)
  have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3 ≤ (P2 n : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3)
    have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (8 * n) := by
      have : 2 ^ 1 ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact_mod_cast this
    have hrew : (1 / 2 : ℝ) * (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3 = (1 / 2 : ℝ) * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) := by ring
    dsimp only [P2]; linarith only [hlt, hratio_ge, h2_ge, hrew]
  have hP1_lt : P1 n < P2 n := by
    have h1 := (P1_bounds hn10).2.1
    have h2 : 2 ^ (7 * n) < 2 ^ (8 * n) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    omega
  have hP2_sq : (P2 n) ^ 2 < N05 n := by
    have hR : ((P2 n : ℝ)) ^ 2 < (N05 n : ℝ) := by
      have hsq : ((P2 n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
      have hL1 : (1 : ℝ) < L05 n := by
        have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hLlo, hnR]
      have hL6 : (1 : ℝ) < (L05 n) ^ 6 := one_lt_pow₀ hL1 (by decide)
      have heq : ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) ^ 2 = (N05 n : ℝ) / (L05 n) ^ 6 := by
        unfold N05; rw [div_pow, ← pow_mul, ← pow_mul]; push_cast; congr 1
        · congr 1; omega
      rw [heq] at hsq
      have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
      have hdiv : (N05 n : ℝ) / (L05 n) ^ 6 < (N05 n : ℝ) :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hL6, hNpos])
      exact hsq.trans_lt hdiv
    exact_mod_cast hR
  exact ⟨hlo, hhalf, hhi, hP1_lt, hP2_sq⟩

/-! ### 2. Unique Factorization & Exact Interval Counting -/

lemma semiSet_mem_props {n : ℕ} (hn : 20 ≤ n) {i : ℕ} (hi : i ∈ semiSet n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * N05 n < p ^ 3 ∧ 2 * N05 n < q ^ 3 ∧ N05 n + i = p * q := by
  obtain ⟨hi_Icc, p, hp_band, q, hq_prime, hmul⟩ := mem_filter.mp hi
  have hi1 : 1 ≤ i := (mem_Icc.mp hi_Icc).1
  obtain ⟨hp_Ioc, hp_prime⟩ := mem_filter.mp hp_band
  obtain ⟨hp_gt, hp_le⟩ := mem_Ioc.mp hp_Ioc
  obtain ⟨_, _, hP1_cube, _, _⟩ := P1_bounds (by omega : 10 ≤ n)
  obtain ⟨_, _, _, hP1_lt, hP2_sq⟩ := P2_bounds hn
  have hp3 : 2 * N05 n < p ^ 3 :=
    lt_of_lt_of_le hP1_cube (Nat.pow_le_pow_left (by omega : P1 n + 1 ≤ p) 3)
  have hq_gt_P2 : P2 n < q := by
    by_contra hle; push Not at hle
    have h1 : p * q ≤ P2 n * P2 n := Nat.mul_le_mul hp_le hle
    have h2 : P2 n * P2 n = (P2 n) ^ 2 := by ring
    omega
  have hq3 : 2 * N05 n < q ^ 3 :=
    lt_of_lt_of_le hP1_cube (Nat.pow_le_pow_left (by omega : P1 n + 1 ≤ q) 3)
  exact ⟨p, q, hp_prime, hq_prime, hp3, hq3, hmul⟩

lemma semiSet_unique_factor {n : ℕ} (hn : 20 ≤ n)
    {p₁ p₂ q₁ q₂ : ℕ} (hp₁ : p₁ ∈ pBand n) (hp₂ : p₂ ∈ pBand n)
    (_hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hgt : N05 n < p₁ * q₁) (heq : p₁ * q₁ = p₂ * q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hp₁_p : p₁.Prime := (mem_filter.mp hp₁).2
  have hp₂_p : p₂.Prime := (mem_filter.mp hp₂).2
  have hp₁_le : p₁ ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp₁).1).2
  have hp₂_le : p₂ ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp₂).1).2
  have hP2_sq : (P2 n) ^ 2 < N05 n := (P2_bounds hn).2.2.2.2
  have hq₂_gt : P2 n < q₂ := by
    by_contra hle; push Not at hle
    have h1 : p₂ * q₂ ≤ P2 n * P2 n := Nat.mul_le_mul hp₂_le hle
    have h2 : P2 n * P2 n = (P2 n) ^ 2 := by ring
    omega
  have hdvd : p₁ ∣ p₂ * q₂ := ⟨q₁, heq.symm⟩
  rcases hp₁_p.dvd_mul.mp hdvd with h1 | h2
  · have hp_eq : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁_p hp₂_p).mp h1
    subst hp_eq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp₁_p.pos heq⟩
  · have : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp₁_p hq₂).mp h2
    omega

/-- Exact interval cardinality of `semiSet n ∩ Ioc (u - r) u` as a sum over `p ∈ pBand n`. -/
lemma semiSet_inter_card_eq {n u r : ℕ} (hn : 20 ≤ n) (hru : r ≤ u) (huN : u ≤ N05 n) :
    ((semiSet n ∩ Ioc (u - r) u).card : ℝ) =
      ∑ p ∈ pBand n,
        (((Ioc ⌊((N05 n + u - r : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + u : ℕ) : ℝ) / (p : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
  have hnat : (semiSet n ∩ Ioc (u - r) u).card =
      ∑ p ∈ pBand n, ((Ioc ⌊((N05 n + u - r : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + u : ℕ) : ℝ) / (p : ℝ)⌋₊).filter Nat.Prime).card := by
    rw [← card_sigma]
    symm
    refine card_bij (fun x _ => x.1 * x.2 - N05 n) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hx
      simp only [mem_sigma, mem_filter, mem_Ioc] at hx
      obtain ⟨hp_band, ⟨hq_gt, hq_le⟩, hq_prime⟩ := hx
      have hp_pos : 0 < p := (mem_filter.mp hp_band).2.pos
      have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
      have hgt_R : ((N05 n + u - r : ℕ) : ℝ) / (p : ℝ) < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hq_gt
      have hle_R : (q : ℝ) ≤ ((N05 n + u : ℕ) : ℝ) / (p : ℝ) := (Nat.le_floor_iff (by positivity)).mp hq_le
      have hgt_N : N05 n + u - r < p * q := by
        have : ((N05 n + u - r : ℕ) : ℝ) < (p : ℝ) * (q : ℝ) := by
          rw [div_lt_iff₀ hp_posR] at hgt_R; linarith only [hgt_R]
        exact_mod_cast this
      have hle_N : p * q ≤ N05 n + u := by
        have : (p : ℝ) * (q : ℝ) ≤ ((N05 n + u : ℕ) : ℝ) := by
          rw [le_div_iff₀ hp_posR] at hle_R; linarith only [hle_R]
        exact_mod_cast this
      simp only [mem_inter, semiSet, mem_filter, mem_Icc, mem_Ioc]
      refine ⟨⟨⟨by omega, by omega⟩, p, hp_band, q, hq_prime, by omega⟩, by omega, by omega⟩
    · rintro ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 heq
      simp only [mem_sigma, mem_filter, mem_Ioc] at h1 h2
      have hp₁_posR : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (mem_filter.mp h1.1).2.pos
      have hp₂_posR : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (mem_filter.mp h2.1).2.pos
      have hgt₁ : N05 n + u - r < p₁ * q₁ := by
        have h := (Nat.floor_lt (by positivity)).mp h1.2.1.1
        rw [div_lt_iff₀ hp₁_posR] at h; exact_mod_cast (by linarith only [h] : ((N05 n + u - r : ℕ) : ℝ) < (p₁ : ℝ) * (q₁ : ℝ))
      have hgt₂ : N05 n + u - r < p₂ * q₂ := by
        have h := (Nat.floor_lt (by positivity)).mp h2.2.1.1
        rw [div_lt_iff₀ hp₂_posR] at h; exact_mod_cast (by linarith only [h] : ((N05 n + u - r : ℕ) : ℝ) < (p₂ : ℝ) * (q₂ : ℝ))
      have hmul_eq : p₁ * q₁ = p₂ * q₂ := by dsimp only at heq; omega
      obtain ⟨hp_eq, hq_eq⟩ := semiSet_unique_factor hn h1.1 h2.1 h1.2.2 h2.2.2 (by omega) hmul_eq
      exact Sigma.ext hp_eq (heq_of_eq hq_eq)
    · intro i hi
      simp only [mem_inter, semiSet, mem_filter, mem_Icc, mem_Ioc] at hi
      obtain ⟨⟨⟨hi1, hiN⟩, p, hp_band, q, hq_prime, hmul⟩, hi_gt, hi_le⟩ := hi
      have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp_band).2.pos
      refine ⟨⟨p, q⟩, ?_, by dsimp only; omega⟩
      simp only [mem_sigma, mem_filter, mem_Ioc]
      refine ⟨hp_band, ⟨?_, ?_⟩, hq_prime⟩
      · refine (Nat.floor_lt (by positivity)).mpr ?_
        rw [div_lt_iff₀ hp_posR]
        have : N05 n + u - r < q * p := by rw [mul_comm]; omega
        exact_mod_cast this
      · refine (Nat.le_floor_iff (by positivity)).mpr ?_
        rw [le_div_iff₀ hp_posR]
        have : q * p ≤ N05 n + u := by rw [mul_comm]; omega
        exact_mod_cast this
  exact_mod_cast hnat

/-! ### 3. RH Geometric-Step Mertens Bounds on `pBand n` -/

/-- Single geometric step `[a, (51/50)*a]` reciprocal prime sum via explicit formula at `T = 10000`. -/
private lemma step_recip_prime_bounds (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {a : ℝ} (ha20 : (2 : ℝ) ^ 20 ≤ a)
    (ha_big : (10 ^ 6 * (2 * (∑' k, W Z 10000 k) + 40)) ^ 2 ≤ a) :
    let b := (51 / 50 : ℝ) * a
    (96 / 100 : ℝ) * (Real.log (Real.log b) - Real.log (Real.log a)) ≤
      (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (11 / 10 : ℝ) * (Real.log (Real.log b) - Real.log (Real.log a)) := by
  intro b
  have hTpos : (0 : ℝ) < 10000 := by norm_num
  obtain ⟨_, _, hWbd⟩ := weight_bound Z hRH
  have hW : Summable (W Z 10000) := (hWbd 10000 (by norm_num)).1
  set C10 := ∑' k, W Z 10000 k
  have hC10_nn : 0 ≤ C10 := tsum_nonneg fun k => W_nonneg Z 10000 k
  have ha1 : (1 : ℝ) ≤ a := by linarith only [ha20, show (1 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
  have ha0 : 0 < a := by linarith only [ha1]
  have hab : a ≤ b := by dsimp only [b]; linarith only [ha0]
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hloga_ge10 : (10 : ℝ) ≤ Real.log a := by
    have h1 : Real.exp 10 ≤ (2 : ℝ) ^ 20 := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h10]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he 10).trans (by norm_num)
    exact (Real.le_log_iff_exp_le ha0).mpr (h1.trans ha20)
  have hlog_ratio_lo : (1 / 51 : ℝ) ≤ Real.log (51 / 50 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50 / 51)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith only [h]
  have hlog_ratio_hi : Real.log (51 / 50 : ℝ) ≤ (1 / 50 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 50)
    linarith only [h]
  have hlog_diff : Real.log b - Real.log a = Real.log (51 / 50 : ℝ) := by
    dsimp only [b]; rw [Real.log_mul (by norm_num) ha0.ne']; ring
  have hlogb_pos : 0 < Real.log b := by linarith only [hloga_ge10, hlog_diff, hlog_ratio_lo]
  have hlogb_le : Real.log b ≤ (501 / 500 : ℝ) * Real.log a := by
    linarith only [hlog_diff, hlog_ratio_hi, hloga_ge10]
  have hsqrt_big : 2 * C10 + 40 ≤ (1 / 10 ^ 6 : ℝ) * Real.sqrt a := by
    have h1 : 10 ^ 6 * (2 * C10 + 40) ≤ Real.sqrt a := by
      have hsq := Real.sqrt_le_sqrt ha_big
      rwa [Real.sqrt_sq (by positivity)] at hsq
    linarith only [h1]
  have hsqrt_ab : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hsqrt_ratio : Real.sqrt b = Real.sqrt (51 / 50 : ℝ) * Real.sqrt a := by
    dsimp only [b]; rw [Real.sqrt_mul (by norm_num)]
  have hsqrt_5051 : Real.sqrt (50 / 51 : ℝ) ≤ (101 / 102 : ℝ) := by
    have hsq : (Real.sqrt (50 / 51 : ℝ)) ^ 2 ≤ (101 / 102 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg (50 / 51 : ℝ)]
  have hsqrt_5150 : Real.sqrt (51 / 50 : ℝ) ≤ (101 / 100 : ℝ) := by
    have hsq : (Real.sqrt (51 / 50 : ℝ)) ^ 2 ≤ (101 / 100 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg (51 / 50 : ℝ)]
  have hexp_neg : (9999 / 10000 : ℝ) ≤ Real.exp (-1 / 10000 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 10000 : ℝ); linarith only [h]
  have hexp_pos : Real.exp (1 / 10000 : ℝ) ≤ (10000 / 9999 : ℝ) := by
    have hmul : Real.exp (1 / 10000 : ℝ) * Real.exp (-1 / 10000 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h1 : Real.exp (1 / 10000 : ℝ) * (9999 / 10000 : ℝ) ≤ 1 := by
      nlinarith only [hmul, hexp_neg, Real.exp_pos (1 / 10000 : ℝ)]
    linarith only [h1]
  -- Lower bound
  have hLower : (96 / 100 : ℝ) * (Real.log (Real.log b) - Real.log (Real.log a)) ≤
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hα : 2 / (10000 : ℝ) ≤ Real.log a + 1 / 10000 := by linarith only [hloga_ge10]
    have hαβ : Real.log a + 1 / (10000 : ℝ) ≤ Real.log b - 1 / 10000 := by
      linarith only [hlog_diff, hlog_ratio_lo]
    have hexp_lo := integrated_explicit_lower Z hRH hTpos hW ha1 hab hα hαβ
    have hspec := (le_abs_self _).trans (abs_integral_spectrum_le Z hW hαβ)
    have hspec_le : (Real.log b - 1 / 10000 - (Real.log a + 1 / 10000)) * C10 ≤ C10 := by
      have hlen : Real.log b - 1 / 10000 - (Real.log a + 1 / 10000) ≤ 1 := by linarith only [hlog_diff, hlog_ratio_hi]
      nlinarith only [hlen, hC10_nn]
    have htriv_le : 2 * ((Real.log b - Real.log a) / (Real.log a + 1 / 10000)) ≤ 1 := by
      rw [hlog_diff]
      have hden : (1 : ℝ) ≤ Real.log a + 1 / 10000 := by linarith only [hloga_ge10]
      have h1 : Real.log (51 / 50 : ℝ) / (Real.log a + 1 / 10000) ≤ Real.log (51 / 50 : ℝ) :=
        div_le_self (by linarith only [hlog_ratio_lo]) hden
      linarith only [h1, hlog_ratio_hi]
    have hpp : (∑ k ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => ¬ k.Prime), Λ k / Real.sqrt k) ≤ 19 := by
      have hsub : (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => ¬ k.Prime) ⊆ (Icc 1 ⌊b⌋₊).filter (fun k => ¬ k.Prime) := by
        intro k hk; simp only [mem_filter, mem_Ioc, mem_Icc] at hk ⊢; exact ⟨⟨by omega, hk.1.2⟩, hk.2⟩
      have h1 : (∑ k ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => ¬ k.Prime), Λ k / Real.sqrt k) ≤
          (1 / Real.sqrt a) * ∑ k ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => ¬ k.Prime), Λ k := by
        rw [mul_sum]; refine sum_le_sum fun k hk => ?_
        have hka : a < (k : ℝ) := (Nat.floor_lt ha0.le).mp (mem_Ioc.mp (mem_filter.mp hk).1).1
        have hsq : Real.sqrt a ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hka.le
        have hdiv : Λ k / Real.sqrt (k : ℝ) ≤ Λ k / Real.sqrt a :=
          div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_pos.mpr ha0) hsq
        linarith only [hdiv, show (1 / Real.sqrt a) * Λ k = Λ k / Real.sqrt a by ring]
      have h2 := (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans
        (sum_nonprime_vonMangoldt_le ⌊b⌋₊)
      have hflb : Real.sqrt (⌊b⌋₊ : ℝ) ≤ Real.sqrt b := Real.sqrt_le_sqrt (Nat.floor_le hb0.le)
      have h3 : (1 / Real.sqrt a) * (18 * Real.sqrt b) = 18 * Real.sqrt (51 / 50 : ℝ) := by
        rw [hsqrt_ratio]; field_simp [(Real.sqrt_pos.mpr ha0).ne']
      calc
        _ ≤ (1 / Real.sqrt a) * (18 * Real.sqrt (⌊b⌋₊ : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ (1 / Real.sqrt a) * (18 * Real.sqrt b) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hflb (by norm_num)) (by positivity)
        _ = 18 * Real.sqrt (51 / 50 : ℝ) := h3
        _ ≤ 19 := by linarith only [hsqrt_5150]
    have hsplit := sum_filter_add_sum_filter_not (Ioc ⌊a⌋₊ ⌊b⌋₊) Nat.Prime (fun k => Λ k / Real.sqrt k)
    have hprime_lo : 2 * (Real.sqrt b * Real.exp (-1 / 10000) - Real.sqrt a) - (C10 + 20) ≤
        ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Λ p / Real.sqrt p := by
      linarith only [hexp_lo, hspec, hspec_le, htriv_le, hpp, hsplit]
    have hprime_vs_recip : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Λ p / Real.sqrt p) ≤
        Real.sqrt b * Real.log b * ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      rw [mul_sum]; refine sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (mem_filter.mp hp).2
      have hp_le : (p : ℝ) ≤ b := ((Nat.le_floor_iff hb0.le).mp (mem_Ioc.mp (mem_filter.mp hp).1).2)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      have hlogp : Real.log (p : ℝ) ≤ Real.log b := Real.log_le_log hp_pos hp_le
      have hsqrtp : Real.sqrt (p : ℝ) ≤ Real.sqrt b := Real.sqrt_le_sqrt hp_le
      have hmul_p : Real.sqrt (p : ℝ) * (1 / (p : ℝ)) = 1 / Real.sqrt (p : ℝ) := by
        rw [mul_one_div, div_eq_div_iff hp_pos.ne' (Real.sqrt_pos.mpr hp_pos).ne', one_mul, Real.mul_self_sqrt hp_pos.le]
      calc
        Real.log (p : ℝ) / Real.sqrt (p : ℝ) = Real.log (p : ℝ) * (1 / Real.sqrt (p : ℝ)) := by ring
        _ = Real.log (p : ℝ) * (Real.sqrt (p : ℝ) * (1 / (p : ℝ))) := by rw [hmul_p]
        _ ≤ Real.log b * (Real.sqrt b * (1 / (p : ℝ))) := by
            refine mul_le_mul hlogp (mul_le_mul_of_nonneg_right hsqrtp (by positivity))
              (by positivity) hlogb_pos.le
        _ = Real.sqrt b * Real.log b * (1 / (p : ℝ)) := by ring
    have hmain_num : (97 / 5000 : ℝ) * Real.sqrt b ≤
        2 * (Real.sqrt b * Real.exp (-1 / 10000) - Real.sqrt a) - (C10 + 20) := by
      have ha_eq : Real.sqrt a = Real.sqrt (50 / 51 : ℝ) * Real.sqrt b := by
        rw [hsqrt_ratio, ← mul_assoc, ← Real.sqrt_mul (by norm_num)]; norm_num
      have h1 : (9999 / 10000 : ℝ) * Real.sqrt b ≤ Real.sqrt b * Real.exp (-1 / 10000) := by
        nlinarith only [hexp_neg, Real.sqrt_nonneg b]
      have h2 : Real.sqrt a ≤ (101 / 102 : ℝ) * Real.sqrt b := by
        rw [ha_eq]; exact mul_le_mul_of_nonneg_right hsqrt_5051 (Real.sqrt_nonneg b)
      have h3 : C10 + 20 ≤ (1 / 10 ^ 6 : ℝ) * Real.sqrt b := by linarith only [hsqrt_big, hsqrt_ab, hC10_nn]
      linarith only [h1, h2, h3, Real.sqrt_nonneg b]
    have hrecip_ge : (97 / 5000 : ℝ) / Real.log b ≤
        ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
      have hden_pos : 0 < Real.sqrt b * Real.log b := mul_pos hsb_pos hlogb_pos
      have h1 : (97 / 5000 : ℝ) * Real.sqrt b ≤
          Real.sqrt b * Real.log b * ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
        hmain_num.trans (hprime_lo.trans hprime_vs_recip)
      rw [div_le_iff₀ hlogb_pos]
      have h2 : Real.sqrt b * ((97 / 5000 : ℝ)) ≤
          Real.sqrt b * ((∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) * Real.log b) := by
        linarith only [h1]
      exact le_of_mul_le_mul_left h2 hsb_pos
    have hloglog_le : Real.log (Real.log b) - Real.log (Real.log a) ≤ (1 / 50 : ℝ) / Real.log a := by
      have hloga_pos : 0 < Real.log a := by linarith only [hloga_ge10]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlogb_pos hloga_pos)
      rw [Real.log_div hlogb_pos.ne' hloga_pos.ne'] at h1
      have h2 : Real.log b / Real.log a - 1 = Real.log (51 / 50 : ℝ) / Real.log a := by
        rw [div_sub_one hloga_pos.ne', hlog_diff]
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right hlog_ratio_hi hloga_pos.le)
    have hcmp : (96 / 100 : ℝ) * ((1 / 50 : ℝ) / Real.log a) ≤ (97 / 5000 : ℝ) / Real.log b := by
      have hloga_pos : 0 < Real.log a := by linarith only [hloga_ge10]
      rw [show (96 / 100 : ℝ) * ((1 / 50 : ℝ) / Real.log a) = (96 / 5000 : ℝ) / Real.log a by ring]
      rw [div_le_div_iff₀ hloga_pos hlogb_pos]
      nlinarith only [hlogb_le, hloga_pos]
    exact (mul_le_mul_of_nonneg_left hloglog_le (by norm_num)).trans (hcmp.trans hrecip_ge)
  -- Upper bound
  have hUpper : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (11 / 10 : ℝ) * (Real.log (Real.log b) - Real.log (Real.log a)) := by
    have hα : 2 / (10000 : ℝ) ≤ Real.log a - 1 / 10000 := by linarith only [hloga_ge10]
    have hexp_hi := integrated_explicit_upper Z hRH hTpos hW ha1 hab hα
    have hαβ : Real.log a - 1 / (10000 : ℝ) ≤ Real.log b + 1 / 10000 := by
      linarith only [hlog_diff, hlog_ratio_lo]
    have hspec := (neg_le_abs _).trans (abs_integral_spectrum_le Z hW hαβ)
    have hspec_le : (Real.log b + 1 / 10000 - (Real.log a - 1 / 10000)) * C10 ≤ C10 := by
      have hlen : Real.log b + 1 / 10000 - (Real.log a - 1 / 10000) ≤ 1 := by linarith only [hlog_diff, hlog_ratio_hi]
      nlinarith only [hlen, hC10_nn]
    have htriv_le : 2 * ((Real.log b - Real.log a + 2 / 10000) / (Real.log a - 1 / 10000)) ≤ 1 := by
      rw [hlog_diff]
      have hden : (1 : ℝ) ≤ Real.log a - 1 / 10000 := by linarith only [hloga_ge10]
      have h1 : (Real.log (51 / 50 : ℝ) + 2 / 10000) / (Real.log a - 1 / 10000) ≤ Real.log (51 / 50 : ℝ) + 2 / 10000 :=
        div_le_self (by linarith only [hlog_ratio_lo]) hden
      linarith only [h1, hlog_ratio_hi]
    have hprime_hi : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Λ p / Real.sqrt p) ≤
        2 * (Real.sqrt b * Real.exp (1 / 10000) - Real.sqrt a) + (C10 + 1) := by
      have hsub := sum_le_sum_of_subset_of_nonneg (f := fun k => Λ k / Real.sqrt (k : ℝ))
        (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
        fun k _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg (k : ℝ))
      linarith only [hsub, hexp_hi, hspec, hspec_le, htriv_le]
    have hrecip_vs_prime : Real.sqrt a * Real.log a *
        (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Λ p / Real.sqrt p := by
      rw [mul_sum]; refine sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (mem_filter.mp hp).2
      have hp_gt : a < (p : ℝ) := (Nat.floor_lt ha0.le).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans ha0 hp_gt
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      have hlogp : Real.log a ≤ Real.log (p : ℝ) := Real.log_le_log ha0 hp_gt.le
      have hsqrtp : Real.sqrt a ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hp_gt.le
      have hmul_p : Real.sqrt (p : ℝ) * (1 / (p : ℝ)) = 1 / Real.sqrt (p : ℝ) := by
        rw [mul_one_div, div_eq_div_iff hp_pos.ne' (Real.sqrt_pos.mpr hp_pos).ne', one_mul, Real.mul_self_sqrt hp_pos.le]
      calc
        Real.sqrt a * Real.log a * (1 / (p : ℝ)) = Real.log a * (Real.sqrt a * (1 / (p : ℝ))) := by ring
        _ ≤ Real.log (p : ℝ) * (Real.sqrt (p : ℝ) * (1 / (p : ℝ))) :=
            mul_le_mul hlogp (mul_le_mul_of_nonneg_right hsqrtp (by positivity))
              (by positivity) (Real.log_nonneg (by linarith only [ha1, hp_gt]))
        _ = Real.log (p : ℝ) * (1 / Real.sqrt (p : ℝ)) := by rw [hmul_p]
        _ = Real.log (p : ℝ) / Real.sqrt (p : ℝ) := by ring
    have hmain_num : 2 * (Real.sqrt b * Real.exp (1 / 10000) - Real.sqrt a) + (C10 + 1) ≤
        (203 / 10000 : ℝ) * Real.sqrt a := by
      have h1 : Real.sqrt b * Real.exp (1 / 10000) ≤ (101 / 100 : ℝ) * (10000 / 9999 : ℝ) * Real.sqrt a := by
        rw [hsqrt_ratio]
        have hm := mul_le_mul hsqrt_5150 hexp_pos (Real.exp_pos _).le (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg a)
        linarith only [h2]
      have h2 : C10 + 1 ≤ (1 / 10 ^ 6 : ℝ) * Real.sqrt a := by linarith only [hsqrt_big, hC10_nn]
      linarith only [h1, h2, Real.sqrt_nonneg a]
    have hrecip_le : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        (203 / 10000 : ℝ) / Real.log a := by
      have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
      have hloga_pos : 0 < Real.log a := by linarith only [hloga_ge10]
      have h1 := (hrecip_vs_prime.trans hprime_hi).trans hmain_num
      rw [le_div_iff₀ hloga_pos]
      have h2 : Real.sqrt a * ((∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) * Real.log a) ≤
          Real.sqrt a * (203 / 10000 : ℝ) := by linarith only [h1]
      exact le_of_mul_le_mul_left h2 hsa_pos
    have hloglog_ge : (1 / 51 : ℝ) / Real.log b ≤ Real.log (Real.log b) - Real.log (Real.log a) := by
      have hloga_pos : 0 < Real.log a := by linarith only [hloga_ge10]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hloga_pos hlogb_pos)
      rw [Real.log_div hloga_pos.ne' hlogb_pos.ne'] at h1
      have h2 : 1 - Real.log a / Real.log b = Real.log (51 / 50 : ℝ) / Real.log b := by
        rw [one_sub_div hlogb_pos.ne', hlog_diff]
      have h3 : (1 / 51 : ℝ) / Real.log b ≤ Real.log (51 / 50 : ℝ) / Real.log b :=
        div_le_div_of_nonneg_right hlog_ratio_lo hlogb_pos.le
      linarith only [h1, h2, h3]
    have hcmp : (203 / 10000 : ℝ) / Real.log a ≤ (11 / 10 : ℝ) * ((1 / 51 : ℝ) / Real.log b) := by
      have hloga_pos : 0 < Real.log a := by linarith only [hloga_ge10]
      rw [show (11 / 10 : ℝ) * ((1 / 51 : ℝ) / Real.log b) = (11 / 510 : ℝ) / Real.log b by ring]
      rw [div_le_div_iff₀ hloga_pos hlogb_pos]
      nlinarith only [hlogb_le, hloga_pos]
    exact hrecip_le.trans (hcmp.trans (mul_le_mul_of_nonneg_left hloglog_ge (by norm_num)))
  exact ⟨hLower, hUpper⟩

/-- **RH Mertens density bounds on `pBand n`**: for all sufficiently large `n`:
`0.37 ≤ ∑_{p ∈ pBand n} 1/p ≤ 1`, `(55/100)/L05 n ≤ μQ_lo n`, and `μQ_hi n ≤ 2/L05 n`. -/
theorem pBand_mertens (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ n_M : ℕ, 20 ≤ n_M ∧ ∀ n : ℕ, n_M ≤ n →
      (37 / 100 : ℝ) ≤ (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤ 1 ∧
      (55 / 100 : ℝ) / L05 n ≤ μQ_lo n ∧
      μQ_hi n ≤ 2 / L05 n := by
  set C10 := ∑' k, W Z 10000 k
  set A₀ := max ((2 : ℝ) ^ 20) ((10 ^ 6 * (2 * C10 + 40)) ^ 2)
  -- Pick `n_M ≥ 500` large enough that `A₀ ≤ 2^(6*n_M)` and `3 * log(20*n) + 2 ≤ (1/1000) * 13 * n`
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt A₀ (by norm_num : (1 : ℝ) < 2)
  -- Check `3 * log(20*n) + 2 ≤ (13/1000) * n` for `n ≥ 4000`:
  -- Use `log x ≤ x^(1/2) / (1/2) = 2 * √x`? Even simpler: `log(20*n) ≤ (20*n) / 10000 + log 10000`?
  -- Cleanest: `log(20*n) = log 20 + log n ≤ 4 + √n` (since `log x ≤ √x` via `log(√x) ≤ √x - 1` -> `log x = 2 * log(√x) ≤ 2 * √x`)!
  -- For `n ≥ 10^6`: `3 * (4 + 2 * √n) + 2 = 14 + 6 * √n ≤ 7 * √n ≤ (7 / 1000) * n ≤ (13 / 1000) * n`!
  let n_M : ℕ := max (max 1000000 n₁) 20
  refine ⟨n_M, le_max_right _ _, fun n hn => ?_⟩
  have hn20 : 20 ≤ n := le_trans (le_max_right _ _) hn
  have hn10 : 10 ≤ n := by omega
  have hn106 : 1000000 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1_le : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hLhi := (L05_bounds hn10).2
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  obtain ⟨hP1_lo, hP1_hi, hP1_cube, hP1_fl_le, hP1_fl_lt⟩ := P1_bounds hn10
  obtain ⟨hP2_lo, hP2_half, hP2_hi, hP1_lt_P2, hP2_sq⟩ := P2_bounds hn20
  have hP1_pos : (0 : ℝ) < (P1 n : ℝ) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * n) := one_le_pow₀ (by norm_num)
    have h1 : (2 : ℝ) ^ (6 * n) ≤ (P1 n : ℝ) := by exact_mod_cast hP1_lo
    linarith only [this, h1]
  have hP1_ge_A0 : A₀ ≤ (P1 n : ℝ) := by
    have h1 : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ (6 * n) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n₁ ≤ 6 * n)
    have h2 : (2 : ℝ) ^ (6 * n) ≤ (P1 n : ℝ) := by exact_mod_cast hP1_lo
    linarith only [hn₁, h1, h2]
  -- Geometric grid `x k = P1 n * (51 / 50)^k`
  let x : ℕ → ℝ := fun k => (P1 n : ℝ) * (51 / 50 : ℝ) ^ k
  have hx_ge : ∀ k : ℕ, A₀ ≤ x k := fun k => by
    have hp : (1 : ℝ) ≤ (51 / 50 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    dsimp only [x]; nlinarith only [hP1_ge_A0, hp, hP1_pos]
  have hx_succ : ∀ k : ℕ, x (k + 1) = (51 / 50 : ℝ) * x k := fun k => by
    dsimp only [x]; rw [pow_succ]; ring
  have hx_mono : ∀ k : ℕ, ⌊x k⌋₊ ≤ ⌊x (k + 1)⌋₊ := fun k =>
    Nat.floor_mono (by rw [hx_succ]; have : 0 < x k := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (hx_ge k); linarith only [this])
  have hx_step : ∀ k : ℕ,
      (96 / 100 : ℝ) * (Real.log (Real.log (x (k + 1))) - Real.log (Real.log (x k))) ≤
        (∑ p ∈ (Ioc ⌊x k⌋₊ ⌊x (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ (Ioc ⌊x k⌋₊ ⌊x (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        (11 / 10 : ℝ) * (Real.log (Real.log (x (k + 1))) - Real.log (Real.log (x k))) := by
    intro k
    have hstep := step_recip_prime_bounds Z hRH
      ((le_max_left _ _).trans (hx_ge k)) ((le_max_right _ _).trans (hx_ge k))
    simpa only [← hx_succ k] using hstep
  -- Choose `M : ℕ` with `x M ≤ P2 n < x (M + 1)`
  have hratio_gt1 : (1 : ℝ) ≤ (P2 n : ℝ) / (P1 n : ℝ) := by
    rw [one_le_div hP1_pos]; exact_mod_cast hP1_lt_P2.le
  obtain ⟨M, hM_lo', hM_hi'⟩ := exists_nat_pow_near hratio_gt1 (by norm_num : (1 : ℝ) < 51 / 50)
  have hM_lo : x M ≤ (P2 n : ℝ) := by dsimp only [x]; rw [le_div_iff₀ hP1_pos] at hM_lo'; linarith only [hM_lo']
  have hM_hi : (P2 n : ℝ) < x (M + 1) := by dsimp only [x]; rw [div_lt_iff₀ hP1_pos] at hM_hi'; linarith only [hM_hi']
  -- Disjointness of `Ioc ⌊x k⌋₊ ⌊x (k+1)⌋₊`
  have hdisj : ∀ K : ℕ, Set.PairwiseDisjoint (range K : Set ℕ)
      (fun k => (Ioc ⌊x k⌋₊ ⌊x (k + 1)⌋₊).filter Nat.Prime) := by
    intro K k₁ _ k₂ _ hne
    rw [Function.onFun, disjoint_left]; intro p h1 h2
    simp only [mem_filter, mem_Ioc] at h1 h2
    have hmono : ∀ a b : ℕ, a ≤ b → ⌊x a⌋₊ ≤ ⌊x b⌋₊ := by
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hx_mono _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono (k₁ + 1) k₂ (by omega); omega
    · have := hmono (k₂ + 1) k₁ (by omega); omega
  have hx0 : ⌊x 0⌋₊ = P1 n := by dsimp only [x]; simp
  -- Lower bound via telescoping on `range M`
  have hsub_lo : (range M).biUnion (fun k => (Ioc ⌊x k⌋₊ ⌊x (k + 1)⌋₊).filter Nat.Prime) ⊆ pBand n := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨k, hk, hpk⟩
    simp only [pBand, mem_filter, mem_Ioc] at hpk ⊢
    have hmono : ∀ a b : ℕ, a ≤ b → ⌊x a⌋₊ ≤ ⌊x b⌋₊ := by
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hx_mono _)
    have h0k : P1 n ≤ ⌊x k⌋₊ := by rw [← hx0]; exact hmono 0 k (Nat.zero_le k)
    have hkM : ⌊x (k + 1)⌋₊ ≤ P2 n :=
      (hmono (k + 1) M (by have := mem_range.mp hk; omega)).trans
        ((Nat.floor_mono hM_lo).trans_eq (Nat.floor_natCast (P2 n)))
    exact ⟨⟨by omega, by omega⟩, hpk.2⟩
  have hsum_lo : (96 / 100 : ℝ) * (Real.log (Real.log (x M)) - Real.log (Real.log (P1 n : ℝ))) ≤
      ∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ) := by
    have h1 := sum_le_sum_of_subset_of_nonneg hsub_lo (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p)
    rw [sum_biUnion (hdisj M)] at h1
    have h2 : (96 / 100 : ℝ) * (∑ k ∈ range M, (Real.log (Real.log (x (k + 1))) - Real.log (Real.log (x k)))) ≤
        ∑ k ∈ range M, ∑ p ∈ (Ioc ⌊x k⌋₊ ⌊x (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      rw [mul_sum]; exact sum_le_sum fun k _ => (hx_step k).1
    rw [sum_range_sub (fun k => Real.log (Real.log (x k))) M] at h2
    have hx0_val : x 0 = (P1 n : ℝ) := by dsimp only [x]; simp
    rw [hx0_val] at h2
    exact h2.trans h1
  -- Upper bound via telescoping on `range (M + 1)`
  have hsub_hi : pBand n ⊆ (range (M + 1)).biUnion (fun k => (Ioc ⌊x k⌋₊ ⌊x (k + 1)⌋₊).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hp_Ioc, hp_pr⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_Ioc.mp hp_Ioc
    have hM1 : P2 n ≤ ⌊x (M + 1)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hM_hi.le
    have hne : ((range (M + 1)).filter (fun k => ⌊x k⌋₊ < p)).Nonempty :=
      ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos M), by rwa [hx0]⟩⟩
    let k := ((range (M + 1)).filter (fun k => ⌊x k⌋₊ < p)).max' hne
    have hk_mem := max'_mem _ hne
    have hk_lt : k < M + 1 := mem_range.mp (mem_filter.mp hk_mem).1
    have hk_fl : ⌊x k⌋₊ < p := (mem_filter.mp hk_mem).2
    have hk_le : p ≤ ⌊x (k + 1)⌋₊ := by
      by_contra hbig; rw [not_le] at hbig
      by_cases hk1 : k + 1 < M + 1
      · have hle_max := le_max' ((range (M + 1)).filter (fun k => ⌊x k⌋₊ < p)) (k + 1)
          (mem_filter.mpr ⟨mem_range.mpr hk1, hbig⟩); omega
      · have : k + 1 = M + 1 := by omega
        rw [this] at hbig; omega
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hk_lt, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk_fl, hk_le⟩, hp_pr⟩⟩
  have hsum_hi : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤
      (11 / 10 : ℝ) * (Real.log (Real.log (x (M + 1))) - Real.log (Real.log (P1 n : ℝ))) := by
    have h1 := sum_le_sum_of_subset_of_nonneg hsub_hi (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p)
    rw [sum_biUnion (hdisj (M + 1))] at h1
    have h2 : (∑ k ∈ range (M + 1), ∑ p ∈ (Ioc ⌊x k⌋₊ ⌊x (k + 1)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        (11 / 10 : ℝ) * ∑ k ∈ range (M + 1), (Real.log (Real.log (x (k + 1))) - Real.log (Real.log (x k))) := by
      rw [mul_sum]; exact sum_le_sum fun k _ => (hx_step k).2
    rw [sum_range_sub (fun k => Real.log (Real.log (x k))) (M + 1)] at h2
    have hx0_val : x 0 = (P1 n : ℝ) := by dsimp only [x]; simp
    rw [hx0_val] at h2
    exact h1.trans h2
  -- Numerical estimates on `log(P1 n)`, `log(x M)`, `log(x (M+1))`
  have hlogL_small : 3 * Real.log (L05 n) + 2 ≤ (1 / 1000 : ℝ) * L05 n := by
    have hL_ge : (10 * 10 ^ 6 : ℝ) ≤ L05 n := by
      have hnR : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn106
      linarith only [hLlo, hnR]
    have hdiv := Real.log_le_sub_one_of_pos (by positivity : 0 < L05 n / 10000)
    rw [Real.log_div hLpos.ne' (by norm_num)] at hdiv
    have hlog10000 : Real.log 10000 ≤ 14 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have he2 : (2 : ℝ) ^ 14 ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) he 14
      have h14 : (Real.exp 1) ^ 14 = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
      have h10000 : (10000 : ℝ) ≤ Real.exp 14 := by linarith only [he2, h14, show (10000 : ℝ) ≤ (2 : ℝ) ^ 14 by norm_num]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h10000
    linarith only [hdiv, hlog10000, hL_ge]
  have hlog2_small : Real.log 2 ≤ (1 / 1000 : ℝ) * L05 n := by
    have hL_ge : (10 * 10 ^ 6 : ℝ) ≤ L05 n := by
      have hnR : (10 ^ 6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn106
      linarith only [hLlo, hnR]
    linarith only [Real.log_two_lt_d9, hL_ge]
  have hlogP1_hi : Real.log (P1 n : ℝ) ≤ (334 / 1000 : ℝ) * L05 n := by
    have h1 := Real.log_le_log hP1_pos hP1_fl_le
    rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) hNpos.ne'] at h1
    unfold L05 at hlog2_small hLpos ⊢
    linarith only [h1, hlog2_small, hLpos]
  have hlogP1_lo : (3 / 10 : ℝ) * L05 n ≤ Real.log (P1 n : ℝ) := by
    have h1 : (2 : ℝ) ^ (6 * n) ≤ (P1 n : ℝ) := by exact_mod_cast hP1_lo
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : (3 / 10 : ℝ) * L05 n = (6 * n : ℕ) * Real.log 2 := by
      rw [L05_eq]; push_cast; ring
    linarith only [h2, h3]
  have hlogP1_pos : 0 < Real.log (P1 n : ℝ) := by linarith only [hlogP1_lo, hLpos]
  have hlogxM_lo : (499 / 1000 : ℝ) * L05 n ≤ Real.log (x M) := by
    have hxM_ge : (25 / 51 : ℝ) * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) ≤ x M := by
      have h1 : (50 / 51 : ℝ) * (P2 n : ℝ) ≤ x M := by rw [hx_succ] at hM_hi; linarith only [hM_hi]
      have h2 := mul_le_mul_of_nonneg_left hP2_half (by norm_num : (0 : ℝ) ≤ 50 / 51)
      have h3 : (50 / 51 : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) =
          (25 / 51 : ℝ) * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) := by ring
      linarith only [h1, h2, h3]
    have h1 := Real.log_le_log (by positivity) hxM_ge
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_div (by positivity : (2 : ℝ) ^ (10 * n) ≠ 0) (by positivity : (L05 n) ^ 3 ≠ 0),
      Real.log_pow (2 : ℝ), Real.log_pow (L05 n)] at h1
    have hlog2551 : -(2 : ℝ) ≤ Real.log (25 / 51 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 25)
      rw [Real.log_div (by norm_num) (by norm_num)] at h
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith only [h]
    have h10n : (10 : ℝ) * (n : ℝ) * Real.log 2 = (1 / 2 : ℝ) * L05 n := by
      rw [L05_eq]; ring
    push_cast at h1
    linarith only [h1, hlog2551, h10n, hlogL_small]
  have hlogxM1_hi : Real.log (x (M + 1)) ≤ (1 / 2 : ℝ) * L05 n := by
    have hxM1_le : x (M + 1) ≤ (51 / 50 : ℝ) * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) := by
      rw [hx_succ]; exact mul_le_mul_of_nonneg_left (hM_lo.trans hP2_hi) (by norm_num)
    have hxM1_le2 : x (M + 1) ≤ (2 : ℝ) ^ (10 * n) := by
      have hL3_ge : (51 / 50 : ℝ) ≤ (L05 n) ^ 3 := by
        have hL2 : (2 : ℝ) ≤ L05 n := by
          have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
          linarith only [hLlo, hnR]
        have hLsq : (4 : ℝ) ≤ (L05 n) ^ 2 := by nlinarith only [hL2]
        nlinarith only [hL2, hLsq]
      have hdiv : (51 / 50 : ℝ) * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) ≤ (2 : ℝ) ^ (10 * n) := by
        rw [show (51 / 50 : ℝ) * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) =
            (2 : ℝ) ^ (10 * n) * ((51 / 50 : ℝ) / (L05 n) ^ 3) by ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hL3_ge)
      exact hxM1_le.trans hdiv
    have h1 := Real.log_le_log (lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (hx_ge (M + 1))) hxM1_le2
    rw [Real.log_pow] at h1
    have h10n : ((10 * n : ℕ) : ℝ) * Real.log 2 = (1 / 2 : ℝ) * L05 n := by
      rw [L05_eq]; push_cast; ring
    exact h1.trans_eq h10n
  -- Conclude `0.37 ≤ ∑ 1/p ≤ 1`
  have hSum_lo : (37 / 100 : ℝ) ≤ ∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ) := by
    have hlogxM_pos : 0 < Real.log (x M) := by linarith only [hlogxM_lo, hLpos]
    have hratio : (149 / 100 : ℝ) ≤ Real.log (x M) / Real.log (P1 n : ℝ) := by
      rw [le_div_iff₀ hlogP1_pos]; nlinarith only [hlogxM_lo, hlogP1_hi, hLpos]
    have hlog149 : (408 / 1051 : ℝ) ≤ Real.log (149 / 100 : ℝ) := by
      have hpow : (1051 / 1000 : ℝ) ^ 8 ≤ (149 / 100 : ℝ) := by norm_num
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at h1
      have h2 : (51 / 1051 : ℝ) ≤ Real.log (1051 / 1000 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000 / 1051)
        rw [Real.log_div (by norm_num) (by norm_num)] at h
        rw [Real.log_div (by norm_num) (by norm_num)]
        linarith only [h]
      push_cast at h1; linarith only [h1, h2]
    have hdiff_ge : (408 / 1051 : ℝ) ≤ Real.log (Real.log (x M)) - Real.log (Real.log (P1 n : ℝ)) := by
      rw [← Real.log_div hlogxM_pos.ne' hlogP1_pos.ne']
      exact hlog149.trans (Real.log_le_log (by norm_num) hratio)
    have hprod : (37 / 100 : ℝ) ≤ (96 / 100 : ℝ) * (408 / 1051 : ℝ) := by norm_num
    linarith only [hsum_lo, mul_le_mul_of_nonneg_left hdiff_ge (by norm_num : (0 : ℝ) ≤ 96 / 100), hprod]
  have hSum_hi : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤ 1 := by
    have hlogxM1_pos : 0 < Real.log (x (M + 1)) := by
      have : x M ≤ x (M + 1) := by rw [hx_succ]; have : 0 < x M := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (hx_ge M); linarith only [this]
      have h := Real.log_le_log (lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (hx_ge M)) this
      linarith only [h, hlogxM_lo, hLpos]
    have hdiff_le : Real.log (Real.log (x (M + 1))) - Real.log (Real.log (P1 n : ℝ)) ≤ (2 / 3 : ℝ) := by
      rw [← Real.log_div hlogxM1_pos.ne' hlogP1_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlogxM1_pos hlogP1_pos)
      have h2 : Real.log (x (M + 1)) / Real.log (P1 n : ℝ) ≤ 5 / 3 := by
        rw [div_le_iff₀ hlogP1_pos]; linarith only [hlogxM1_hi, hlogP1_lo]
      linarith only [h1, h2]
    linarith only [hsum_hi, mul_le_mul_of_nonneg_left hdiff_le (by norm_num : (0 : ℝ) ≤ 11 / 10)]
  -- Conclude `μQ_lo` and `μQ_hi`
  have hμlo : (55 / 100 : ℝ) / L05 n ≤ μQ_lo n := by
    have hpt : ∀ p ∈ pBand n, (1 : ℝ) / ((p : ℝ) * ((668 / 1000 : ℝ) * L05 n)) ≤
        (1 : ℝ) / ((p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ))) := by
      intro p hp
      have hp_pr : p.Prime := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp_gt : P1 n < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hp3 : 2 * (N05 n : ℝ) < (p : ℝ) ^ 3 := by
        have : 2 * N05 n < p ^ 3 := lt_of_lt_of_le hP1_cube (Nat.pow_le_pow_left (by omega) 3)
        exact_mod_cast this
      have hlog_p : (1 / 3 : ℝ) * Real.log (2 * (N05 n : ℝ)) ≤ Real.log (p : ℝ) := by
        have h := Real.log_le_log (by positivity) hp3.le
        rw [Real.log_pow] at h; push_cast at h; linarith only [h]
      have hlog_quot_le : Real.log (2 * (N05 n : ℝ) / (p : ℝ)) ≤ (668 / 1000 : ℝ) * L05 n := by
        rw [Real.log_div (by positivity) hp_pos.ne']
        have h2N : Real.log (2 * (N05 n : ℝ)) = Real.log 2 + L05 n := by
          rw [Real.log_mul (by norm_num) hNpos.ne']; rfl
        linarith only [hlog_p, h2N, hlog2_small, hLpos]
      have hlog_quot_pos : 0 < Real.log (2 * (N05 n : ℝ) / (p : ℝ)) := by
        apply Real.log_pos; rw [one_lt_div hp_pos]
        have h1 : (p : ℝ) ≤ (P2 n : ℝ) := by exact_mod_cast hp_le
        have h2 : (P2 n : ℝ) ≤ (N05 n : ℝ) := by
          have : P2 n ≤ (P2 n) ^ 2 := Nat.le_self_pow (by decide) _
          exact_mod_cast (this.trans hP2_sq.le)
        linarith only [h1, h2, hNpos]
      exact one_div_le_one_div_of_le (mul_pos hp_pos hlog_quot_pos)
        (mul_le_mul_of_nonneg_left hlog_quot_le hp_pos.le)
    have hsum1 : (1 / ((668 / 1000 : ℝ) * L05 n)) * (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤ μQ_lo n := by
      unfold μQ_lo; rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have heq : (1 / ((668 / 1000 : ℝ) * L05 n)) * (1 / (p : ℝ)) = 1 / ((p : ℝ) * ((668 / 1000 : ℝ) * L05 n)) := by ring
      rw [heq]; exact hpt p hp
    have hnum : (55 / 100 : ℝ) / L05 n ≤ (1 / ((668 / 1000 : ℝ) * L05 n)) * (37 / 100 : ℝ) := by
      rw [show (1 / ((668 / 1000 : ℝ) * L05 n)) * (37 / 100 : ℝ) = ((370 / 668 : ℝ)) / L05 n by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
    exact hnum.trans ((mul_le_mul_of_nonneg_left hSum_lo (by positivity)).trans hsum1)
  have hμhi : μQ_hi n ≤ 2 / L05 n := by
    have hpt : ∀ p ∈ pBand n,
        (1 : ℝ) / ((p : ℝ) * Real.log ((N05 n : ℝ) / (p : ℝ))) ≤ (2 / L05 n) * ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      have hp_pr : p.Prime := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hp2 : (p : ℝ) ^ 2 ≤ (N05 n : ℝ) := by
        have : p ^ 2 ≤ (P2 n) ^ 2 := Nat.pow_le_pow_left hp_le 2
        exact_mod_cast (this.trans hP2_sq.le)
      have hlog_ge : (1 / 2 : ℝ) * L05 n ≤ Real.log ((N05 n : ℝ) / (p : ℝ)) := by
        rw [Real.log_div hNpos.ne' hp_pos.ne']
        have h := Real.log_le_log (by positivity) hp2
        rw [Real.log_pow] at h; push_cast at h
        unfold L05; linarith only [h]
      have h1 : (1 : ℝ) / ((p : ℝ) * Real.log ((N05 n : ℝ) / (p : ℝ))) ≤
          (1 : ℝ) / ((p : ℝ) * ((1 / 2 : ℝ) * L05 n)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog_ge hp_pos.le)
      exact h1.trans_eq (by field_simp [hp_pos.ne', hLpos.ne'])
    have hsum1 : μQ_hi n ≤ (2 / L05 n) * ∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ) := by
      unfold μQ_hi; rw [mul_sum]; exact sum_le_sum hpt
    exact hsum1.trans ((mul_le_mul_of_nonneg_left hSum_hi (by positivity)).trans_eq (mul_one _))
  exact ⟨hSum_lo, hSum_hi, hμlo, hμhi⟩

/-- Elementary upper bound `(semiSet n).card ≤ 6 * N05 n / L05 n` from Chebyshev's `θ(x) ≤ log 4 * x`. -/
lemma semiSet_card_le {n : ℕ} (hn : 20 ≤ n) (hSum : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤ 1) :
    ((semiSet n).card : ℝ) ≤ 6 * (N05 n : ℝ) / L05 n := by
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  have hP2_sq := (P2_bounds hn).2.2.2.2
  have hinter : semiSet n ∩ Ioc (N05 n - N05 n) (N05 n) = semiSet n := by
    rw [Nat.sub_self]
    refine inter_eq_left.mpr fun i hi => ?_
    have := mem_Icc.mp (semiSet_sub n hi)
    exact mem_Ioc.mpr ⟨by omega, this.2⟩
  rw [← hinter, semiSet_inter_card_eq hn le_rfl le_rfl]
  have hterm : ∀ p ∈ pBand n,
      (((Ioc ⌊((N05 n + N05 n - N05 n : ℕ) : ℝ) / (p : ℝ)⌋₊
             ⌊((N05 n + N05 n : ℕ) : ℝ) / (p : ℝ)⌋₊).filter Nat.Prime).card : ℝ) ≤
        6 * (N05 n : ℝ) / L05 n * ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hp_pr : p.Prime := (mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hp2 : (p : ℝ) ^ 2 ≤ (N05 n : ℝ) := by
      have : p ^ 2 ≤ (P2 n) ^ 2 := Nat.pow_le_pow_left hp_le 2
      exact_mod_cast (this.trans hP2_sq.le)
    have hlog_ge : (1 / 2 : ℝ) * L05 n ≤ Real.log ((N05 n : ℝ) / (p : ℝ)) := by
      rw [Real.log_div hNpos.ne' hp_pos.ne']
      have h := Real.log_le_log (by positivity) hp2
      rw [Real.log_pow] at h; push_cast at h; unfold L05; linarith only [h]
    have hNN : N05 n + N05 n - N05 n = N05 n := by omega
    rw [hNN]
    set S_p := (Ioc ⌊(N05 n : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + N05 n : ℕ) : ℝ) / (p : ℝ)⌋₊).filter Nat.Prime
    have hlow_sum : ((1 / 2 : ℝ) * L05 n) * (S_p.card : ℝ) ≤ ∑ q ∈ S_p, Real.log (q : ℝ) := by
      have hconst : ((1 / 2 : ℝ) * L05 n) * (S_p.card : ℝ) = ∑ _q ∈ S_p, (1 / 2 : ℝ) * L05 n := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
      rw [hconst]
      refine sum_le_sum fun q hq => ?_
      have hq_gt : (N05 n : ℝ) / (p : ℝ) < (q : ℝ) := (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hq).1).1
      exact hlog_ge.trans (Real.log_le_log (by positivity) hq_gt.le)
    have htheta_hi : (∑ q ∈ S_p, Real.log (q : ℝ)) ≤ Real.log 4 * (2 * (N05 n : ℝ) / (p : ℝ)) := by
      have h2N : ((N05 n + N05 n : ℕ) : ℝ) / (p : ℝ) = 2 * (N05 n : ℝ) / (p : ℝ) := by push_cast; ring
      have hth := Chebyshev.theta_le_log4_mul_x (show 0 ≤ ((N05 n + N05 n : ℕ) : ℝ) / (p : ℝ) by positivity)
      rw [Chebyshev.theta_eq_sum_Icc] at hth
      have hsub : S_p ⊆ (Icc 0 ⌊((N05 n + N05 n : ℕ) : ℝ) / (p : ℝ)⌋₊).filter Nat.Prime := fun q hq => by
        simp only [S_p, mem_filter, mem_Ioc, mem_Icc] at hq ⊢
        exact ⟨⟨Nat.zero_le _, hq.1.2⟩, hq.2⟩
      have hle := (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => Real.log_natCast_nonneg q).trans hth
      rwa [h2N] at hle
    have hlog4 : Real.log 4 ≤ 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
    have hcomb : ((1 / 2 : ℝ) * L05 n) * (S_p.card : ℝ) ≤ 3 * (N05 n : ℝ) / (p : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hlog4 (show 0 ≤ 2 * (N05 n : ℝ) / (p : ℝ) by positivity)
      have h2 : (3 / 2 : ℝ) * (2 * (N05 n : ℝ) / (p : ℝ)) = 3 * (N05 n : ℝ) / (p : ℝ) := by ring
      linarith only [hlow_sum, htheta_hi, h1, h2]
    have hdiv := (le_div_iff₀ (show 0 < (1 / 2 : ℝ) * L05 n by positivity)).mpr
      (by linarith only [hcomb] : (S_p.card : ℝ) * ((1 / 2 : ℝ) * L05 n) ≤ 3 * (N05 n : ℝ) / (p : ℝ))
    exact hdiv.trans_eq (by field_simp [hLpos.ne', hp_pos.ne']; ring)
  calc
    _ ≤ ∑ p ∈ pBand n, 6 * (N05 n : ℝ) / L05 n * ((1 : ℝ) / (p : ℝ)) := sum_le_sum hterm
    _ = 6 * (N05 n : ℝ) / L05 n * ∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ) := (mul_sum ..).symm
    _ ≤ 6 * (N05 n : ℝ) / L05 n * 1 := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = 6 * (N05 n : ℝ) / L05 n := mul_one _

end X05Semi
