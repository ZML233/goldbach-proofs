import Mathlib
import Conjectures.TriangleLogSaving.Bg02.Chebyshev
import Conjectures.TriangleLogSaving.Bg02.Packing
import Conjectures.TriangleLogSaving.Bg02.Thresholds

namespace Conjectures.TriangleLogSaving.Bg02.Lower

open Conjectures.TriangleLogSaving.Bg02.Chebyshev
open Conjectures.TriangleLogSaving.Bg02.Packing
open Conjectures.TriangleLogSaving.Bg02.Thresholds

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)

private noncomputable def As_set (ε : ℝ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc (Nat.ceil ((M : ℝ) ^ (1 / 3 - ε))) (Nat.floor ((M : ℝ) ^ (1 / 3 - ε / 2)))).filter Odd

private noncomputable def Bs_set (ε : ℝ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc (Nat.ceil ((M : ℝ) ^ (1 / 3 - ε / 4))) (Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ)))).filter Odd

private def Ps_set (M a : ℕ) : Finset ℕ :=
  (Finset.Icc (M / (64 * a) + 1) (16 * (M / (64 * a) + 1))).filter Nat.Prime

private def Qs_set (M b : ℕ) : Finset ℕ :=
  (Finset.Icc (M / b + 1) (16 * (M / b + 1))).filter Nat.Prime

private noncomputable def T_set (ε : ℝ) (M : ℕ) : Finset Edge :=
  ((As_set ε M) ×ˢ (Bs_set ε M)).biUnion fun ab =>
    ((Ps_set M ab.1) ×ˢ (Qs_set M ab.2)).image fun pq => (ab, pq)

private lemma mem_As_bounds {ε : ℝ} {M a : ℕ} (ha : a ∈ As_set ε M) :
    (M : ℝ) ^ (1 / 3 - ε) ≤ (a : ℝ) ∧ (a : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε / 2) ∧ Odd a := by
  simp only [As_set, Finset.mem_filter, Finset.mem_Icc] at ha
  exact ⟨le_trans (Nat.le_ceil _) (by exact_mod_cast ha.1.1),
         le_trans (by exact_mod_cast ha.1.2) (Nat.floor_le (by positivity)),
         ha.2⟩

private lemma mem_Bs_bounds {ε : ℝ} {M b : ℕ} (hb : b ∈ Bs_set ε M) :
    (M : ℝ) ^ (1 / 3 - ε / 4) ≤ (b : ℝ) ∧ (b : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) ∧ Odd b := by
  simp only [Bs_set, Finset.mem_filter, Finset.mem_Icc] at hb
  exact ⟨le_trans (Nat.le_ceil _) (by exact_mod_cast hb.1.1),
         le_trans (by exact_mod_cast hb.1.2) (Nat.floor_le (by positivity)),
         hb.2⟩

private lemma edge_props_of_mem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) {M : ℕ} (hM100 : 100 ≤ M)
    (hb_4096 : (4096 : ℝ) < (M : ℝ) ^ (ε / 4))
    (hb_65 : (65 * 64 ^ 2 : ℝ) < (M : ℝ) ^ (1 / 6 : ℝ))
    (hb_1610 : (64 * 16 ^ 10 : ℝ) < (M : ℝ) ^ (1 / 2 : ℝ))
    (hb_L12 : (64 * 65 : ℝ) < (1 + Real.log (M : ℝ)) ^ 12)
    (hb_16 : (16 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε))
    (hexp_gap : (1 + Real.log (65 * (M : ℝ))) ^ (3 / 50 : ℝ) < (ε / 4) * Real.log (M : ℝ))
    {e : Edge} (he : e ∈ T_set ε M) :
    let a := e.1.1; let b := e.1.2; let p := e.2.1; let q := e.2.2; let n := a * p + b * q
    M < n ∧ n < 65 * M ∧ Even n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧
    n < p ^ 2 ∧ n < q ^ 2 ∧
    ⌊(n : ℝ) / (1 + Real.log n) ^ 12⌋₊ < a * p ∧
    a * p + ⌊(n : ℝ) / (1 + Real.log n) ^ 12⌋₊ < n ∧
    n < a ^ 4 ∧ b ^ 3 ≤ n ∧
    (a : ℝ) * Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) < b ∧
    p ≤ ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊ ∧
    q ≤ ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  rcases Finset.mem_biUnion.mp he with ⟨⟨a, b⟩, hab, he'⟩
  rcases Finset.mem_image.mp he' with ⟨⟨p, q⟩, hpq, rfl⟩
  dsimp only
  obtain ⟨ha_r1, ha_r2, ha_odd⟩ := mem_As_bounds (Finset.mem_product.mp hab).1
  obtain ⟨hb_r1, hb_r2, hb_odd⟩ := mem_Bs_bounds (Finset.mem_product.mp hab).2
  have hpM := (Finset.mem_product.mp hpq).1
  have hqM := (Finset.mem_product.mp hpq).2
  simp only [Ps_set, Qs_set, Finset.mem_filter, Finset.mem_Icc] at hpM hqM
  have hp_pr : p.Prime := hpM.2
  have hq_pr : q.Prime := hqM.2
  have ha_pos : 0 < a := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < (M : ℝ) ^ (1 / 3 - ε)) ha_r1)
  have hb_pos : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < (M : ℝ) ^ (1 / 3 - ε / 4)) hb_r1)
  have hxa_ge : (M : ℝ) / (64 * (a : ℝ)) < ((M / (64 * a) + 1 : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod M (64 * a); have hlt := Nat.mod_lt M (by positivity : 0 < 64 * a)
    rw [div_lt_iff₀ (by positivity)]; exact_mod_cast (by nlinarith : M < (M / (64 * a) + 1) * (64 * a))
  have hxb_ge : (M : ℝ) / (b : ℝ) < ((M / b + 1 : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod M b; have hlt := Nat.mod_lt M hb_pos
    rw [div_lt_iff₀ (by positivity)]; exact_mod_cast (by nlinarith : M < (M / b + 1) * b)
  have hM_div_64a : (16 ^ 10 : ℝ) < (M : ℝ) / (64 * (a : ℝ)) := by
    have h1 : (M : ℝ) ^ (2 / 3 + ε / 2) ≤ (M : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc (M : ℝ) ^ (2 / 3 + ε / 2) * (a : ℝ)
          ≤ (M : ℝ) ^ (2 / 3 + ε / 2) * (M : ℝ) ^ (1 / 3 - ε / 2) := mul_le_mul_of_nonneg_left ha_r2 (by positivity)
        _ = (M : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
    have h2 : 64 * (16 ^ 10 : ℝ) < (M : ℝ) ^ (2 / 3 + ε / 2) :=
      lt_of_lt_of_le hb_1610 (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0]))
    have h3 : (16 ^ 10 : ℝ) * 64 < (M : ℝ) / (a : ℝ) := by linarith only [h1, h2]
    have h4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < a)).mp h3
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < 64 * a)).mpr (by linarith only [h4])
  have hp_lo_div : (M : ℝ) / (64 * (a : ℝ)) < (p : ℝ) := lt_of_lt_of_le hxa_ge (by exact_mod_cast hpM.1.1)
  have hq_lo_div : (M : ℝ) / (b : ℝ) < (q : ℝ) := lt_of_lt_of_le hxb_ge (by exact_mod_cast hqM.1.1)
  have hap_lo : (M : ℝ) / 64 < (a * p : ℝ) := by
    have := mul_lt_mul_of_pos_left hp_lo_div (by positivity : (0 : ℝ) < a)
    field_simp at this; linarith only [this]
  have hp_hi_div : (p : ℝ) ≤ 16 * ((M : ℝ) / (64 * (a : ℝ)) + 1) := by
    have h1 : (p : ℝ) ≤ 16 * ((M / (64 * a) + 1 : ℕ) : ℝ) := by exact_mod_cast hpM.1.2
    have h2 : ((M / (64 * a) : ℕ) : ℝ) ≤ (M : ℝ) / (64 * (a : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self M (64 * a)
    push_cast at h1; linarith only [h1, h2]
  have hq_hi_div : (q : ℝ) ≤ 16 * ((M : ℝ) / (b : ℝ) + 1) := by
    have h1 : (q : ℝ) ≤ 16 * ((M / b + 1 : ℕ) : ℝ) := by exact_mod_cast hqM.1.2
    have h2 : ((M / b : ℕ) : ℝ) ≤ (M : ℝ) / (b : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self M b
    push_cast at h1; linarith only [h1, h2]
  have hap_hi : (a * p : ℝ) < (M : ℝ) := by
    have h16a : (a : ℝ) * (p : ℝ) ≤ (M : ℝ) / 4 + 16 * (a : ℝ) := by
      have := mul_le_mul_of_nonneg_left hp_hi_div (by positivity : (0 : ℝ) ≤ a)
      field_simp at this; linarith only [this]
    have hpow : (M : ℝ) ^ (1 / 3 - ε / 2) * (M : ℝ) ^ (2 / 3 + ε / 2) = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have h32 : (32 : ℝ) < (M : ℝ) ^ (2 / 3 + ε / 2) :=
      lt_of_lt_of_le (by norm_num : (32 : ℝ) < 65 * 64 ^ 2)
        (le_trans hb_65.le (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0])))
    have hprod : (a : ℝ) * 32 ≤ (M : ℝ) := by
      calc (a : ℝ) * 32 ≤ (M : ℝ) ^ (1 / 3 - ε / 2) * (M : ℝ) ^ (2 / 3 + ε / 2) :=
            mul_le_mul ha_r2 h32.le (by norm_num) (by positivity)
        _ = (M : ℝ) := hpow
    linarith only [h16a, hprod, hM_pos]
  have hbq_lo : (M : ℝ) < (b * q : ℝ) := by
    have := mul_lt_mul_of_pos_left hq_lo_div (by positivity : (0 : ℝ) < b)
    field_simp at this; linarith only [this]
  have hbq_hi : (b * q : ℝ) < 64 * (M : ℝ) := by
    have h16b : (b : ℝ) * (q : ℝ) ≤ 16 * (M : ℝ) + 16 * (b : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq_hi_div (by positivity : (0 : ℝ) ≤ b)
      field_simp at this; linarith only [this]
    have hb_lt : (b : ℝ) < (M : ℝ) := by
      have hlt := Real.rpow_lt_rpow_of_exponent_lt hM_gt1 (by norm_num : (1 / 3 : ℝ) < 1)
      rw [Real.rpow_one] at hlt; linarith only [hb_r2, hlt]
    linarith only [h16b, hb_lt, hM_pos]
  have hn_lo : M < a * p + b * q := by
    exact_mod_cast (show (M : ℝ) < (a * p + b * q : ℝ) by linarith only [hbq_lo, mul_pos (Nat.cast_pos (α := ℝ).mpr ha_pos) (Nat.cast_pos (α := ℝ).mpr hp_pr.pos)])
  have hn_hi : a * p + b * q < 65 * M := by
    exact_mod_cast (show (a * p + b * q : ℝ) < 65 * (M : ℝ) by linarith only [hap_hi, hbq_hi])
  have hp_gt2 : 2 < p := by
    have h2n : 2 < M / (64 * a) + 1 := by
      exact_mod_cast (lt_trans (by norm_num : (2 : ℝ) < 16 ^ 10) (lt_trans hM_div_64a hxa_ge))
    omega
  have hq_gt2 : 2 < q := by
    have h1 : (M : ℝ) ^ (2 / 3 : ℝ) ≤ (M : ℝ) / (b : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc (M : ℝ) ^ (2 / 3 : ℝ) * (b : ℝ)
          ≤ (M : ℝ) ^ (2 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hb_r2 (by positivity)
        _ = (M : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
    have hdiv : (16 ^ 10 : ℝ) < (M : ℝ) / (b : ℝ) :=
      lt_of_lt_of_le (by norm_num : (16 ^ 10 : ℝ) < 64 * 16 ^ 10)
        (le_trans hb_1610.le (le_trans (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)) h1))
    have h2n : 2 < M / b + 1 := by
      exact_mod_cast (lt_trans (by norm_num : (2 : ℝ) < 16 ^ 10) (lt_trans hdiv hxb_ge))
    omega
  have heven : Even (a * p + b * q) :=
    (ha_odd.mul (hp_pr.odd_of_ne_two (by omega))).add_odd (hb_odd.mul (hq_pr.odd_of_ne_two (by omega)))
  have hratio_ba : (M : ℝ) ^ (ε / 4) ≤ (b : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc (M : ℝ) ^ (ε / 4) * (a : ℝ)
        ≤ (M : ℝ) ^ (ε / 4) * (M : ℝ) ^ (1 / 3 - ε / 2) := mul_le_mul_of_nonneg_left ha_r2 (by positivity)
      _ = (M : ℝ) ^ (1 / 3 - ε / 4) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
      _ ≤ (b : ℝ) := hb_r1
  have hp_ne_q : p ≠ q := by
    intro heq
    have hq_lt : (q : ℝ) < 64 * (M : ℝ) / (b : ℝ) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < b)).mpr (by linarith only [hbq_hi])
    have h3 : (4096 : ℝ) * (a : ℝ) < (b : ℝ) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < a)).mp (lt_of_lt_of_le hb_4096 hratio_ba)
    have h4 : 64 * (M : ℝ) / (b : ℝ) < (M : ℝ) / (64 * (a : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h3, hM_pos]
    have hqp : (q : ℝ) = (p : ℝ) := by exact_mod_cast heq.symm
    linarith only [hp_lo_div, hq_lt, h4, hqp]
  have hpsq : a * p + b * q < p ^ 2 := by
    have hp_lo : (M : ℝ) ^ (2 / 3 + ε / 2) / 64 < (p : ℝ) := by
      have h2 : (M : ℝ) ^ (2 / 3 + ε / 2) / 64 ≤ (M : ℝ) / (64 * (a : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        calc (M : ℝ) ^ (2 / 3 + ε / 2) * (64 * (a : ℝ))
            = 64 * ((M : ℝ) ^ (2 / 3 + ε / 2) * (a : ℝ)) := by ring
          _ ≤ 64 * ((M : ℝ) ^ (2 / 3 + ε / 2) * (M : ℝ) ^ (1 / 3 - ε / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_r2 (by positivity)) (by norm_num)
          _ = (M : ℝ) * 64 := by rw [← Real.rpow_add hM_pos]; norm_num; ring
      linarith only [h2, hp_lo_div]
    have hpow : ((M : ℝ) ^ (2 / 3 + ε / 2)) ^ 2 = (M : ℝ) ^ (4 / 3 + ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; congr 1; ring
    have h13 : (M : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) ≤ (M : ℝ) ^ (4 / 3 + ε) := by
      calc (M : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ)
          = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
        _ = (M : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
        _ ≤ (M : ℝ) ^ (4 / 3 + ε) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0])
    have hbig : 65 * (64 ^ 2 : ℝ) < (M : ℝ) ^ (1 / 3 : ℝ) :=
      lt_of_lt_of_le hb_65 (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num))
    have hsq : 65 * (M : ℝ) < ((M : ℝ) ^ (2 / 3 + ε / 2) / 64) ^ 2 := by
      rw [div_pow, hpow, lt_div_iff₀ (by norm_num)]
      nlinarith only [h13, hbig, hM_pos]
    have hp_sq_lt : ((M : ℝ) ^ (2 / 3 + ε / 2) / 64) ^ 2 < (p : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hp_lo (by positivity) (by norm_num)
    exact_mod_cast (show (a * p + b * q : ℝ) < (p : ℝ) ^ 2 by linarith only [hap_hi, hbq_hi, hsq, hp_sq_lt])
  have hqsq : a * p + b * q < q ^ 2 := by
    have hq_lo : (M : ℝ) ^ (2 / 3 : ℝ) < (q : ℝ) := by
      have h2 : (M : ℝ) ^ (2 / 3 : ℝ) ≤ (M : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc (M : ℝ) ^ (2 / 3 : ℝ) * (b : ℝ)
            ≤ (M : ℝ) ^ (2 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hb_r2 (by positivity)
          _ = (M : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
      linarith only [h2, hq_lo_div]
    have hpow : ((M : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      calc (M : ℝ) ^ ((2 / 3 : ℝ) * (2 : ℕ))
          = (M : ℝ) ^ (1 / 3 + 1 : ℝ) := by congr 1; norm_num
        _ = (M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) ^ (1 : ℝ) := Real.rpow_add hM_pos _ _
        _ = (M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) := by rw [Real.rpow_one]
    have h65_13 : (65 : ℝ) < (M : ℝ) ^ (1 / 3 : ℝ) :=
      lt_of_lt_of_le (by linarith only [hb_65] : (65 : ℝ) < 65 * 64 ^ 2)
        (le_trans hb_65.le (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)))
    have hq_sq_lt : ((M : ℝ) ^ (2 / 3 : ℝ)) ^ 2 < (q : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hq_lo (by positivity) (by norm_num)
    exact_mod_cast (show (a * p + b * q : ℝ) < (q : ℝ) ^ 2 by nlinarith only [hap_hi, hbq_hi, hpow, h65_13, hq_sq_lt, hM_pos])
  have hm_le : (⌊((a * p + b * q : ℕ) : ℝ) / (1 + Real.log (a * p + b * q : ℕ)) ^ 12⌋₊ : ℝ) <
      (M : ℝ) / 64 := by
    have hlog_ge : 1 + Real.log (M : ℝ) ≤ 1 + Real.log ((a * p + b * q : ℕ) : ℝ) := by
      have := Real.log_le_log hM_pos (by exact_mod_cast hn_lo.le : (M : ℝ) ≤ ((a * p + b * q : ℕ) : ℝ)); linarith only [this]
    have h12 : (64 * 65 : ℝ) < (1 + Real.log ((a * p + b * q : ℕ) : ℝ)) ^ 12 :=
      lt_of_lt_of_le hb_L12 (pow_le_pow_left₀ (by linarith only [Real.log_nonneg hM_ge1]) hlog_ge 12)
    calc (⌊((a * p + b * q : ℕ) : ℝ) / (1 + Real.log (a * p + b * q : ℕ)) ^ 12⌋₊ : ℝ)
        ≤ ((a * p + b * q : ℕ) : ℝ) / (1 + Real.log (a * p + b * q : ℕ)) ^ 12 := Nat.floor_le (by positivity)
      _ < (65 * (M : ℝ)) / (64 * 65 : ℝ) := lt_of_lt_of_le
          (div_lt_div_of_pos_right (by exact_mod_cast hn_hi) (by positivity))
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) h12.le)
      _ = (M : ℝ) / 64 := by ring
  have hm_lt1 : ⌊((a * p + b * q : ℕ) : ℝ) / (1 + Real.log (a * p + b * q : ℕ)) ^ 12⌋₊ < a * p := by
    exact_mod_cast (lt_trans hm_le hap_lo)
  have hm_lt2 : a * p + ⌊((a * p + b * q : ℕ) : ℝ) / (1 + Real.log (a * p + b * q : ℕ)) ^ 12⌋₊ < a * p + b * q := by
    have : ⌊((a * p + b * q : ℕ) : ℝ) / (1 + Real.log (a * p + b * q : ℕ)) ^ 12⌋₊ < b * q := by
      exact_mod_cast (show (⌊((a * p + b * q : ℕ) : ℝ) / (1 + Real.log (a * p + b * q : ℕ)) ^ 12⌋₊ : ℝ) < (b * q : ℝ) by linarith only [hm_le, hbq_lo, hM_pos])
    omega
  have ha4 : a * p + b * q < a ^ 4 := by
    have h1 : (M : ℝ) ^ (4 / 3 - 4 * ε) ≤ (a : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) ha_r1 4
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, show (1 / 3 - ε) * (4 : ℕ) = 4 / 3 - 4 * ε by ring] at this
    have h2 : (M : ℝ) ^ (7 / 6 : ℝ) ≤ (M : ℝ) ^ (4 / 3 - 4 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε1])
    have hpow : (M : ℝ) ^ (7 / 6 : ℝ) = (M : ℝ) ^ (1 / 6 : ℝ) * (M : ℝ) := by
      calc (M : ℝ) ^ (7 / 6 : ℝ) = (M : ℝ) ^ (1 / 6 + 1 : ℝ) := by norm_num
        _ = (M : ℝ) ^ (1 / 6 : ℝ) * (M : ℝ) ^ (1 : ℝ) := Real.rpow_add hM_pos _ _
        _ = (M : ℝ) ^ (1 / 6 : ℝ) * (M : ℝ) := by rw [Real.rpow_one]
    have h65_16 : (65 : ℝ) < (M : ℝ) ^ (1 / 6 : ℝ) := by linarith only [hb_65]
    exact_mod_cast (show ((a * p + b * q : ℕ) : ℝ) < (a : ℝ) ^ 4 by push_cast; nlinarith only [hap_hi, hbq_hi, h1, h2, hpow, h65_16, hM_pos])
  have hb3 : b ^ 3 ≤ a * p + b * q := by
    have h1 : (b : ℝ) ^ 3 ≤ (M : ℝ) := by
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hb_r2 3
      have hM1 : ((M : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (M : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
      rw [hM1] at hpow
      exact hpow
    have h2 : (M : ℝ) ≤ ((a * p + b * q : ℕ) : ℝ) := by exact_mod_cast hn_lo.le
    exact_mod_cast (le_trans h1 h2)
  have hgap_ab : (a : ℝ) * Real.exp ((1 + Real.log ((a * p + b * q : ℕ) : ℝ)) ^ (3 / 50 : ℝ)) < (b : ℝ) := by
    have hlog_le : 1 + Real.log ((a * p + b * q : ℕ) : ℝ) ≤ 1 + Real.log (65 * (M : ℝ)) := by
      have := Real.log_le_log (by positivity : (0 : ℝ) < (a * p + b * q : ℕ)) (by exact_mod_cast hn_hi.le : ((a * p + b * q : ℕ) : ℝ) ≤ 65 * (M : ℝ))
      linarith only [this]
    have h1 : (1 + Real.log ((a * p + b * q : ℕ) : ℝ)) ^ (3 / 50 : ℝ) ≤ (1 + Real.log (65 * (M : ℝ))) ^ (3 / 50 : ℝ) :=
      Real.rpow_le_rpow (by linarith only [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a * p + b * q) : (1 : ℝ) ≤ (a * p + b * q : ℕ))]) hlog_le (by norm_num)
    have h3 := Real.exp_lt_exp.mpr (lt_of_le_of_lt h1 hexp_gap)
    rw [mul_comm (ε / 4), ← Real.rpow_def_of_pos hM_pos] at h3
    have hdiv : Real.exp ((1 + Real.log ((a * p + b * q : ℕ) : ℝ)) ^ (3 / 50 : ℝ)) < (b : ℝ) / (a : ℝ) :=
      lt_of_lt_of_le h3 hratio_ba
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hdiv
  have h16_le : (16 : ℝ) ≤ (M : ℝ) ^ (2 / 3 + ε) :=
    le_trans hb_16 (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0]))
  have hp_ub : p ≤ ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊ := by
    apply Nat.le_floor
    have h2 : (M : ℝ) / (a : ℝ) ≤ (M : ℝ) ^ (2 / 3 + ε) := by
      rw [div_le_iff₀ (by positivity)]
      calc (M : ℝ) = (M : ℝ) ^ (2 / 3 + ε) * (M : ℝ) ^ (1 / 3 - ε) := by rw [← Real.rpow_add hM_pos]; norm_num
        _ ≤ (M : ℝ) ^ (2 / 3 + ε) * (a : ℝ) := mul_le_mul_of_nonneg_left ha_r1 (by positivity)
    have hdiv64 : (M : ℝ) / (64 * (a : ℝ)) ≤ (M : ℝ) / (a : ℝ) :=
      div_le_div_of_nonneg_left hM_pos.le (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) a])
    linarith only [hp_hi_div, hdiv64, h2, h16_le]
  have hq_ub : q ≤ ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊ := by
    apply Nat.le_floor
    have h2 : (M : ℝ) / (b : ℝ) ≤ (M : ℝ) ^ (2 / 3 + ε) := by
      rw [div_le_iff₀ (by positivity)]
      calc (M : ℝ) = (M : ℝ) ^ (2 / 3 + ε / 4) * (M : ℝ) ^ (1 / 3 - ε / 4) := by rw [← Real.rpow_add hM_pos]; norm_num
        _ ≤ (M : ℝ) ^ (2 / 3 + ε) * (M : ℝ) ^ (1 / 3 - ε / 4) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0])) (by positivity)
        _ ≤ (M : ℝ) ^ (2 / 3 + ε) * (b : ℝ) := mul_le_mul_of_nonneg_left hb_r1 (by positivity)
    linarith only [hq_hi_div, h2, h16_le]
  exact ⟨hn_lo, hn_hi, heven, hp_ne_q, hp_pr, hq_pr, hpsq, hqsq, hm_lt1, hm_lt2, ha4, hb3, hgap_ab, hp_ub, hq_ub⟩

private lemma card_T_ge {ε : ℝ} (hε0 : 0 < ε) {M : ℕ} (hM100 : 100 ≤ M)
    (hb_4096 : (4096 : ℝ) < (M : ℝ) ^ (ε / 4))
    (hb_1610 : (64 * 16 ^ 10 : ℝ) < (M : ℝ) ^ (1 / 2 : ℝ))
    (hb_32 : (32 : ℝ) ≤ (M : ℝ) ^ (ε / 8))
    (hb_16 : (16 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε)) :
    (ε ^ 2 / 8192) * (M : ℝ) ^ 2 ≤ ((T_set ε M).card : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hdisj : Set.PairwiseDisjoint ((As_set ε M ×ˢ Bs_set ε M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
      (fun ab => ((Ps_set M ab.1) ×ˢ (Qs_set M ab.2)).image fun pq => (ab, pq)) := by
    intro ab1 _ ab2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨pq1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨pq2, _, heq⟩
    exact hne (congr_arg Prod.fst heq).symm
  have hcard_eq : (T_set ε M).card = ∑ a ∈ As_set ε M, ∑ b ∈ Bs_set ε M, (Ps_set M a).card * (Qs_set M b).card := by
    rw [T_set, Finset.card_biUnion hdisj, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.card_image_of_injective _ (fun _ _ h => congr_arg Prod.snd h), Finset.card_product]
  have hP_ge : ∀ a ∈ As_set ε M, (M : ℝ) / (64 * Real.log (M : ℝ)) * ((1 : ℝ) / (a : ℝ)) ≤ ((Ps_set M a).card : ℝ) := by
    intro a ha
    obtain ⟨ha_r1, ha_r2, _⟩ := mem_As_bounds ha
    have ha_pos : 0 < a := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < (M : ℝ) ^ (1 / 3 - ε)) ha_r1)
    let x := M / (64 * a) + 1
    have hx_gt : (M : ℝ) / (64 * (a : ℝ)) < (x : ℝ) := by
      have hdm := Nat.div_add_mod M (64 * a); have hlt := Nat.mod_lt M (by positivity : 0 < 64 * a)
      rw [div_lt_iff₀ (by positivity)]; exact_mod_cast (by nlinarith : M < (M / (64 * a) + 1) * (64 * a))
    have hM_div : (16 ^ 10 : ℝ) < (M : ℝ) / (64 * (a : ℝ)) := by
      have h1 : (M : ℝ) ^ (2 / 3 + ε / 2) ≤ (M : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc (M : ℝ) ^ (2 / 3 + ε / 2) * (a : ℝ)
            ≤ (M : ℝ) ^ (2 / 3 + ε / 2) * (M : ℝ) ^ (1 / 3 - ε / 2) := mul_le_mul_of_nonneg_left ha_r2 (by positivity)
          _ = (M : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
      have h2 : 64 * (16 ^ 10 : ℝ) < (M : ℝ) ^ (2 / 3 + ε / 2) :=
        lt_of_lt_of_le hb_1610 (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0]))
      have h3 : (16 ^ 10 : ℝ) * 64 < (M : ℝ) / (a : ℝ) := by linarith only [h1, h2]
      have h4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < a)).mp h3
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < 64 * a)).mpr (by linarith only [h4])
    have hx_ge : 16 ^ 10 ≤ x := by exact_mod_cast (le_of_lt (lt_trans hM_div hx_gt))
    have hx_le_M : (x : ℝ) ≤ (M : ℝ) := by
      have h1 : (x : ℝ) ≤ (M : ℝ) / (64 * (a : ℝ)) + 1 := by
        have : ((M / (64 * a) : ℕ) : ℝ) ≤ (M : ℝ) / (64 * (a : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self M (64 * a)
        dsimp [x]; push_cast; linarith only [this]
      have h2 : (M : ℝ) / (64 * (a : ℝ)) ≤ (M : ℝ) / 64 :=
        div_le_div_of_nonneg_left hM_pos.le (by norm_num) (by exact_mod_cast (by omega : 64 ≤ 64 * a))
      have hM100R : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM100
      linarith only [h1, h2, hM100R]
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    calc (M : ℝ) / (64 * Real.log (M : ℝ)) * ((1 : ℝ) / (a : ℝ))
        = ((M : ℝ) / (64 * (a : ℝ))) / Real.log (M : ℝ) := by ring
      _ ≤ (x : ℝ) / Real.log (M : ℝ) := div_le_div_of_nonneg_right hx_gt.le (Real.log_nonneg hM_ge1)
      _ ≤ (x : ℝ) / Real.log (x : ℝ) := div_le_div_of_nonneg_left (by positivity) hlogx_pos (Real.log_le_log (by positivity) hx_le_M)
      _ ≤ ((Ps_set M a).card : ℝ) := card_primes_Icc_16_ge hx_ge
  have hQ_ge : ∀ b ∈ Bs_set ε M, (M : ℝ) / Real.log (M : ℝ) * ((1 : ℝ) / (b : ℝ)) ≤ ((Qs_set M b).card : ℝ) := by
    intro b hb
    obtain ⟨hb_r1, hb_r2, _⟩ := mem_Bs_bounds hb
    have hb_pos : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < (M : ℝ) ^ (1 / 3 - ε / 4)) hb_r1)
    let y := M / b + 1
    have hy_gt : (M : ℝ) / (b : ℝ) < (y : ℝ) := by
      have hdm := Nat.div_add_mod M b; have hlt := Nat.mod_lt M hb_pos
      rw [div_lt_iff₀ (by positivity)]; exact_mod_cast (by nlinarith : M < (M / b + 1) * b)
    have hM_div : (16 ^ 10 : ℝ) < (M : ℝ) / (b : ℝ) := by
      have h1 : (M : ℝ) ^ (2 / 3 : ℝ) ≤ (M : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc (M : ℝ) ^ (2 / 3 : ℝ) * (b : ℝ)
            ≤ (M : ℝ) ^ (2 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hb_r2 (by positivity)
          _ = (M : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
      exact lt_of_lt_of_le (by norm_num : (16 ^ 10 : ℝ) < 64 * 16 ^ 10)
        (le_trans hb_1610.le (le_trans (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)) h1))
    have hy_ge : 16 ^ 10 ≤ y := by exact_mod_cast (le_of_lt (lt_trans hM_div hy_gt))
    have hy_le_M : (y : ℝ) ≤ (M : ℝ) := by
      have h1 : (y : ℝ) ≤ (M : ℝ) / (b : ℝ) + 1 := by
        have : ((M / b : ℕ) : ℝ) ≤ (M : ℝ) / (b : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self M b
        dsimp [y]; push_cast; linarith only [this]
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by
        have h16b : (16 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε / 4) :=
          le_trans hb_16 (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0]))
        linarith only [h16b, hb_r1]
      have h2 : (M : ℝ) / (b : ℝ) ≤ (M : ℝ) / 2 := div_le_div_of_nonneg_left hM_pos.le (by norm_num) hb2
      have hM100R : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM100
      linarith only [h1, h2, hM100R]
    have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    calc (M : ℝ) / Real.log (M : ℝ) * ((1 : ℝ) / (b : ℝ))
        = ((M : ℝ) / (b : ℝ)) / Real.log (M : ℝ) := by ring
      _ ≤ (y : ℝ) / Real.log (M : ℝ) := div_le_div_of_nonneg_right hy_gt.le (Real.log_nonneg hM_ge1)
      _ ≤ (y : ℝ) / Real.log (y : ℝ) := div_le_div_of_nonneg_left (by positivity) hlogy_pos (Real.log_le_log (by positivity) hy_le_M)
      _ ≤ ((Qs_set M b).card : ℝ) := card_primes_Icc_16_ge hy_ge
  have hsum_A : (ε / 8) * Real.log (M : ℝ) ≤ ∑ a ∈ As_set ε M, (1 : ℝ) / (a : ℝ) := by
    let A_lo := Nat.ceil ((M : ℝ) ^ (1 / 3 - ε))
    let A_hi := Nat.floor ((M : ℝ) ^ (1 / 3 - ε / 2))
    have hAlo_ge2 : 2 ≤ A_lo := by
      have : (16 : ℝ) ≤ (A_lo : ℝ) := le_trans hb_16 (Nat.le_ceil _)
      exact_mod_cast (by linarith only [this] : (2 : ℝ) ≤ A_lo)
    have hratio : (M : ℝ) ^ (ε / 4) ≤ ((A_hi - 1 : ℕ) : ℝ) / ((A_lo + 1 : ℕ) : ℝ) := by
      have hlo_ub : ((A_lo + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 3 - ε) := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε)); push_cast; linarith only [this, hb_16]
      have hhi_lb : (M : ℝ) ^ (1 / 3 - ε / 2) / 2 ≤ ((A_hi - 1 : ℕ) : ℝ) := by
        have h1 := Nat.sub_one_lt_floor ((M : ℝ) ^ (1 / 3 - ε / 2))
        have h16_hi : (16 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε / 2) :=
          le_trans hb_16 (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0]))
        have hAhi_ge2 : 2 ≤ A_hi := by exact_mod_cast (by linarith only [h1, h16_hi] : (2 : ℝ) ≤ A_hi)
        have hsub_cast : ((A_hi - 1 : ℕ) : ℝ) = (A_hi : ℝ) - 1 := by exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ A_hi))
        rw [hsub_cast]; linarith only [h1, h16_hi]
      rw [le_div_iff₀ (by positivity)]
      calc (M : ℝ) ^ (ε / 4) * ((A_lo + 1 : ℕ) : ℝ)
          ≤ (M : ℝ) ^ (ε / 4) * (2 * (M : ℝ) ^ (1 / 3 - ε)) := mul_le_mul_of_nonneg_left hlo_ub (by positivity)
        _ = 2 * (M : ℝ) ^ (1 / 3 - 3 * ε / 4) := by rw [mul_left_comm, ← Real.rpow_add hM_pos]; congr 2; ring
        _ ≤ (M : ℝ) ^ (1 / 3 - ε / 2) / 2 := by
              rw [le_div_iff₀ (by norm_num)]
              have hpow : (M : ℝ) ^ (1 / 3 - 3 * ε / 4) * (M : ℝ) ^ (ε / 4) = (M : ℝ) ^ (1 / 3 - ε / 2) := by
                rw [← Real.rpow_add hM_pos]; congr 1; ring
              have h4_le : (4 : ℝ) ≤ (M : ℝ) ^ (ε / 4) := by linarith only [hb_4096]
              nlinarith only [hpow, h4_le, Real.rpow_nonneg hM_pos.le (1 / 3 - 3 * ε / 4)]
        _ ≤ ((A_hi - 1 : ℕ) : ℝ) := hhi_lb
    have hAlo_hi : A_lo + 2 ≤ A_hi := by
      have h1 : (A_lo + 1 : ℝ) < ((A_hi - 1 : ℕ) : ℝ) := by
        have hlt := lt_of_lt_of_le (by linarith only [hb_4096] : (1 : ℝ) < (M : ℝ) ^ (ε / 4)) hratio
        have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((A_lo + 1 : ℕ) : ℝ))).mp hlt
        push_cast at hmul ⊢; linarith only [hmul]
      have h1n : A_lo + 1 < A_hi - 1 := by exact_mod_cast h1
      omega
    have hodd := sum_inv_odd_Icc_ge hAlo_ge2 hAlo_hi
    have hlog_ge : (ε / 4) * Real.log (M : ℝ) ≤ Real.log ((A_hi - 1 : ℝ) / (A_lo + 1 : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hratio
      rw [Real.log_rpow hM_pos] at h1
      have hcast : ((A_hi - 1 : ℕ) : ℝ) = (A_hi : ℝ) - 1 := by exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ A_hi))
      push_cast at h1; rw [hcast] at h1; exact h1
    change (ε / 8) * Real.log (M : ℝ) ≤ ∑ a ∈ (Finset.Icc A_lo A_hi).filter Odd, (1 : ℝ) / (a : ℝ)
    linarith only [hodd, hlog_ge]
  have hsum_B : (ε / 16) * Real.log (M : ℝ) ≤ ∑ b ∈ Bs_set ε M, (1 : ℝ) / (b : ℝ) := by
    let B_lo := Nat.ceil ((M : ℝ) ^ (1 / 3 - ε / 4))
    let B_hi := Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ))
    have h16_b : (16 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε / 4) :=
      le_trans hb_16 (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0]))
    have hBlo_ge2 : 2 ≤ B_lo := by
      have : (16 : ℝ) ≤ (B_lo : ℝ) := le_trans h16_b (Nat.le_ceil _)
      exact_mod_cast (by linarith only [this] : (2 : ℝ) ≤ B_lo)
    have hratio : (M : ℝ) ^ (ε / 8) ≤ ((B_hi - 1 : ℕ) : ℝ) / ((B_lo + 1 : ℕ) : ℝ) := by
      have hlo_ub : ((B_lo + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 3 - ε / 4) := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ (1 / 3 - ε / 4)); push_cast; linarith only [this, h16_b]
      have hhi_lb : (M : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ ((B_hi - 1 : ℕ) : ℝ) := by
        have h1 := Nat.sub_one_lt_floor ((M : ℝ) ^ (1 / 3 : ℝ))
        have h16_hi : (16 : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) :=
          le_trans hb_16 (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0]))
        have hBhi_ge2 : 2 ≤ B_hi := by exact_mod_cast (by linarith only [h1, h16_hi] : (2 : ℝ) ≤ B_hi)
        have hsub_cast : ((B_hi - 1 : ℕ) : ℝ) = (B_hi : ℝ) - 1 := by exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ B_hi))
        rw [hsub_cast]; linarith only [h1, h16_hi]
      rw [le_div_iff₀ (by positivity)]
      calc (M : ℝ) ^ (ε / 8) * ((B_lo + 1 : ℕ) : ℝ)
          ≤ (M : ℝ) ^ (ε / 8) * (2 * (M : ℝ) ^ (1 / 3 - ε / 4)) := mul_le_mul_of_nonneg_left hlo_ub (by positivity)
        _ = 2 * (M : ℝ) ^ (1 / 3 - ε / 8) := by rw [mul_left_comm, ← Real.rpow_add hM_pos]; congr 2; ring
        _ ≤ (M : ℝ) ^ (1 / 3 : ℝ) / 2 := by
              rw [le_div_iff₀ (by norm_num)]
              have hpow : (M : ℝ) ^ (1 / 3 - ε / 8) * (M : ℝ) ^ (ε / 8) = (M : ℝ) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_add hM_pos]; congr 1; ring
              have h4_le : (4 : ℝ) ≤ (M : ℝ) ^ (ε / 8) := by linarith only [hb_32]
              nlinarith only [hpow, h4_le, Real.rpow_nonneg hM_pos.le (1 / 3 - ε / 8)]
        _ ≤ ((B_hi - 1 : ℕ) : ℝ) := hhi_lb
    have hBlo_hi : B_lo + 2 ≤ B_hi := by
      have h1 : (B_lo + 1 : ℝ) < ((B_hi - 1 : ℕ) : ℝ) := by
        have hlt := lt_of_lt_of_le (by linarith only [hb_32] : (1 : ℝ) < (M : ℝ) ^ (ε / 8)) hratio
        have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((B_lo + 1 : ℕ) : ℝ))).mp hlt
        push_cast at hmul ⊢; linarith only [hmul]
      have h1n : B_lo + 1 < B_hi - 1 := by exact_mod_cast h1
      omega
    have hodd := sum_inv_odd_Icc_ge hBlo_ge2 hBlo_hi
    have hlog_ge : (ε / 8) * Real.log (M : ℝ) ≤ Real.log ((B_hi - 1 : ℝ) / (B_lo + 1 : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hratio
      rw [Real.log_rpow hM_pos] at h1
      have hcast : ((B_hi - 1 : ℕ) : ℝ) = (B_hi : ℝ) - 1 := by exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ B_hi))
      push_cast at h1; rw [hcast] at h1; exact h1
    change (ε / 16) * Real.log (M : ℝ) ≤ ∑ b ∈ (Finset.Icc B_lo B_hi).filter Odd, (1 : ℝ) / (b : ℝ)
    linarith only [hodd, hlog_ge]
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  calc (ε ^ 2 / 8192) * (M : ℝ) ^ 2
      = ((M : ℝ) ^ 2 / (64 * (Real.log (M : ℝ)) ^ 2)) *
          (((ε / 8) * Real.log (M : ℝ)) * ((ε / 16) * Real.log (M : ℝ))) := by field_simp; ring
    _ ≤ ((M : ℝ) ^ 2 / (64 * (Real.log (M : ℝ)) ^ 2)) *
          ((∑ a ∈ As_set ε M, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Bs_set ε M, (1 : ℝ) / (b : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsum_A hsum_B (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
    _ = ∑ a ∈ As_set ε M, ∑ b ∈ Bs_set ε M,
          ((M : ℝ) / (64 * Real.log (M : ℝ)) * ((1 : ℝ) / (a : ℝ))) *
          ((M : ℝ) / Real.log (M : ℝ) * ((1 : ℝ) / (b : ℝ))) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _; ring
    _ ≤ ∑ a ∈ As_set ε M, ∑ b ∈ Bs_set ε M, ((Ps_set M a).card : ℝ) * ((Qs_set M b).card : ℝ) := by
            apply Finset.sum_le_sum; intro a ha
            apply Finset.sum_le_sum; intro b hb
            exact mul_le_mul (hP_ge a ha) (hQ_ge b hb) (by positivity) (Nat.cast_nonneg _)
    _ = ((T_set ε M).card : ℝ) := by rw [hcard_eq]; push_cast; rfl

private lemma card_S_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) {M n : ℕ} (hM100 : 100 ≤ M)
    (hb_65 : (65 * 64 ^ 2 : ℝ) < (M : ℝ) ^ (1 / 6 : ℝ))
    (hpub_all : ∀ e ∈ T_set ε M, e.2.1.Prime ∧ e.2.1 ≤ ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊) :
    (((T_set ε M).filter fun e => e.1.1 * e.2.1 + e.1.2 * e.2.2 = n).card : ℝ) ≤ (M : ℝ) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  let S := (T_set ε M).filter fun e => e.1.1 * e.2.1 + e.1.2 * e.2.2 = n
  let W := Finset.Icc 1 ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊
  have hinj : Set.InjOn (fun e : Edge => (e.1.1, (e.1.2, e.2.1))) (S : Set Edge) := by
    intro e₁ he1 e₂ he2 heq
    have h1 := (Finset.mem_filter.mp he1).2
    have h2 := (Finset.mem_filter.mp he2).2
    have hb_pos : 0 < e₁.1.2 := by
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp he1).1 with ⟨⟨a, b⟩, hab, he'⟩
      rcases Finset.mem_image.mp he' with ⟨⟨p, q⟩, _, rfl⟩
      rcases (mem_Bs_bounds (Finset.mem_product.mp hab).2).2.2 with ⟨k, hk⟩; dsimp only; omega
    simp only [Prod.mk.injEq] at heq
    obtain ⟨haeq, hbeq, hpeq⟩ := heq
    have hqeq : e₁.2.2 = e₂.2.2 := by rw [← haeq, ← hbeq, ← hpeq] at h2; nlinarith
    rcases e₁ with ⟨⟨a1, b1⟩, ⟨p1, q1⟩⟩; rcases e₂ with ⟨⟨a2, b2⟩, ⟨p2, q2⟩⟩
    simp only at haeq hbeq hpeq hqeq; subst haeq; subst hbeq; subst hpeq; subst hqeq; rfl
  have hmap : S.image (fun e : Edge => (e.1.1, (e.1.2, e.2.1))) ⊆ (As_set ε M ×ˢ (Bs_set ε M ×ˢ W)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    have heT := (Finset.mem_filter.mp he).1
    rcases Finset.mem_biUnion.mp heT with ⟨⟨a, b⟩, hab, he'⟩
    rcases Finset.mem_image.mp he' with ⟨⟨p, q⟩, _, rfl⟩
    obtain ⟨hppr, hpub⟩ := hpub_all ((a, b), (p, q)) heT
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hab).1,
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hab).2, Finset.mem_Icc.mpr ⟨hppr.pos, hpub⟩⟩⟩
  have hcard : S.card ≤ (As_set ε M).card * (Bs_set ε M).card * ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊ := by
    calc S.card = (S.image (fun e : Edge => (e.1.1, (e.1.2, e.2.1)))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (As_set ε M ×ˢ (Bs_set ε M ×ˢ W)).card := Finset.card_le_card hmap
      _ = (As_set ε M).card * (Bs_set ε M).card * ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊ := by simp [W, mul_assoc]
  have hAs_le : ((As_set ε M).card : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by
    have hlo1 : 1 ≤ Nat.ceil ((M : ℝ) ^ (1 / 3 - ε)) := Nat.ceil_pos.mpr (by positivity)
    have h1 : (As_set ε M).card ≤ Nat.floor ((M : ℝ) ^ (1 / 3 - ε / 2)) :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by rw [Nat.card_Icc]; omega)
    exact le_trans (by exact_mod_cast h1)
      (le_trans (Nat.floor_le (by positivity)) (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε0])))
  have hBs_le : ((Bs_set ε M).card : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by
    have hlo1 : 1 ≤ Nat.ceil ((M : ℝ) ^ (1 / 3 - ε / 4)) := Nat.ceil_pos.mpr (by positivity)
    have h1 : (Bs_set ε M).card ≤ Nat.floor ((M : ℝ) ^ (1 / 3 : ℝ)) :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by rw [Nat.card_Icc]; omega)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  have hP_le : (⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊ : ℝ) ≤ 64 * (M : ℝ) ^ (2 / 3 + ε) := Nat.floor_le (by positivity)
  have hprod_le : (S.card : ℝ) ≤ 64 * (M : ℝ) ^ (4 / 3 + ε) := by
    calc (S.card : ℝ)
        ≤ ((As_set ε M).card : ℝ) * ((Bs_set ε M).card : ℝ) * (⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊ : ℝ) := by exact_mod_cast hcard
      _ ≤ (M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) * (64 * (M : ℝ) ^ (2 / 3 + ε)) :=
          mul_le_mul (mul_le_mul hAs_le hBs_le (Nat.cast_nonneg _) (by positivity)) hP_le (Nat.cast_nonneg _) (by positivity)
      _ = 64 * ((M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) ^ (2 / 3 + ε)) := by ring
      _ = 64 * (M : ℝ) ^ (4 / 3 + ε) := by congr 1; rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]; congr 1; ring
  have h64_le : (64 : ℝ) ≤ (M : ℝ) ^ (1 / 6 : ℝ) := by linarith only [hb_65]
  have hexp_le : (M : ℝ) ^ (4 / 3 + ε) ≤ (M : ℝ) ^ (11 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε1])
  have hpow2 : (M : ℝ) ^ (1 / 6 : ℝ) * (M : ℝ) ^ (11 / 6 : ℝ) = (M : ℝ) ^ 2 := by
    rw [← Real.rpow_add hM_pos]; norm_num
  nlinarith only [hprod_le, h64_le, hexp_le, hpow2, Real.rpow_nonneg hM_pos.le (4 / 3 + ε)]

/-- Lower-bound construction at scale M ≥ M₀ for fixed β, ε. -/
lemma lower_bound_at_scale {β ε : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 24) (hεβ : 2 / 3 + ε + β ≤ 1 - ε) :
    let δ : ℝ := ε ^ 2 / (8192 * 65 ^ 2 * 200)
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ n ≥ max M 4, Even n ∧
      let L := 1 + Real.log n
      let m := ⌊(n : ℝ) / L ^ 12⌋₊
      let J := Finset.Icc 1 n
      let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e : Edge =>
        let a := e.1.1; let b := e.1.2; let p := e.2.1; let q := e.2.2
        a * p + b * q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ^ 2 ∧ n < q ^ 2 ∧
        m < a * p ∧ a * p + m < n ∧ n < a ^ 4 ∧ b ^ 3 ≤ n ∧
        (a : ℝ) * Real.exp (L ^ (3 / 50 : ℝ)) < b
      let mass := fun e : Edge => Real.log e.2.1 * Real.log e.2.2
      let row := fun (B : Finset Edge) (t : ℕ) => B.filter fun e => e.2.1 = t
      let col := fun (B : Finset Edge) (t : ℕ) => B.filter fun e => e.2.2 = t
      let tol := Real.exp (-((n : ℝ) ^ β))
      let close := fun (U V : Finset Edge) =>
        U.card = V.card ∧ |(∑ e ∈ U, mass e) - (∑ e ∈ V, mass e)| ≤ tol
      ∃ U V : Finset Edge, U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧
        δ * n ≤ (U.card : ℝ) ∧ ∀ t ∈ J, close (row U t) (row V t) ∧ close (col U t) (col V t) := by
  intro δ
  let c : ℝ := ε ^ 2 / (8192 * 65)
  have hc_pos : 0 < c := by positivity
  have hδ_eq : δ = c / (65 * 200) := by dsimp [δ, c]; ring
  obtain ⟨M₁, hM₁⟩ := exists_exp_gap_threshold hε0
  obtain ⟨M₂, hM₂⟩ := exists_const_threshold hε0 hε1
  obtain ⟨M₃, hM₃⟩ := exists_pig_threshold hβ0 hε0 hε1 hεβ hc_pos
  refine ⟨max (max M₁ M₂) (max M₃ 100), fun M hM => ?_⟩
  have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
  have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
  have hM3 : M₃ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
  have hM100 : 100 ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
  obtain ⟨hb_4096, hb_65, hb_1610, hb_L12, hb_32, hb_16⟩ := hM₂ M hM2
  have hexp_gap := hM₁ M hM1
  have hT_props : ∀ e ∈ T_set ε M, _ := fun _ he =>
    edge_props_of_mem hε0 hε1 hM100 hb_4096 hb_65 hb_1610 hb_L12 hb_16 hexp_gap he
  have hT_card : (ε ^ 2 / 8192) * (M : ℝ) ^ 2 ≤ ((T_set ε M).card : ℝ) :=
    card_T_ge hε0 hM100 hb_4096 hb_1610 hb_32 hb_16
  have hrich : ∃ n ∈ (Finset.Icc M (65 * M)).filter Even,
      c * (M : ℝ) ≤ (((T_set ε M).filter fun e => e.1.1 * e.2.1 + e.1.2 * e.2.2 = n).card : ℝ) := by
    by_contra hno; push Not at hno
    let ns := (Finset.Icc M (65 * M)).filter Even
    have hsum_eq : (T_set ε M).card = ∑ n ∈ ns, ((T_set ε M).filter fun e => e.1.1 * e.2.1 + e.1.2 * e.2.2 = n).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun e : Edge => e.1.1 * e.2.1 + e.1.2 * e.2.2) (t := ns)]
      · apply Finset.sum_congr rfl; intro n _; rw [Finset.card_eq_sum_ones]
      · intro e he; obtain ⟨hlo, hhi, hev, _⟩ := hT_props e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo.le, hhi.le⟩, hev⟩
    have hns_card : (ns.card : ℝ) ≤ 65 * (M : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp; omega : (Finset.Icc M (65 * M)).card ≤ 65 * M)
    have hne : ns.Nonempty := ⟨2 * M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨M, by omega⟩⟩⟩
    have hsum_lt : ((T_set ε M).card : ℝ) < (ns.card : ℝ) * (c * (M : ℝ)) := by
      rw [hsum_eq]; push_cast
      calc ∑ n ∈ ns, (((T_set ε M).filter fun e => e.1.1 * e.2.1 + e.1.2 * e.2.2 = n).card : ℝ)
          < ∑ _n ∈ ns, (c * (M : ℝ)) := Finset.sum_lt_sum_of_nonempty hne (fun n hn => hno n hn)
        _ = (ns.card : ℝ) * (c * (M : ℝ)) := by simp
    have hprod_le : (ns.card : ℝ) * (c * (M : ℝ)) ≤ (ε ^ 2 / 8192) * (M : ℝ) ^ 2 := by
      have : 65 * c = ε ^ 2 / 8192 := by dsimp [c]; ring
      calc (ns.card : ℝ) * (c * (M : ℝ))
          ≤ (65 * (M : ℝ)) * (c * (M : ℝ)) := mul_le_mul_of_nonneg_right hns_card (by positivity)
        _ = (65 * c) * (M : ℝ) ^ 2 := by ring
        _ = (ε ^ 2 / 8192) * (M : ℝ) ^ 2 := by rw [this]
    linarith only [hT_card, hsum_lt, hprod_le]
  rcases hrich with ⟨n, hn_mem, hS_ge⟩
  have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem).1
  have hn_even : Even n := (Finset.mem_filter.mp hn_mem).2
  refine ⟨n, by omega, hn_even, ?_⟩
  dsimp only
  set S := (T_set ε M).filter fun e => e.1.1 * e.2.1 + e.1.2 * e.2.2 = n
  set L := 1 + Real.log (n : ℝ)
  set m := ⌊(n : ℝ) / L ^ 12⌋₊
  set J := Finset.Icc 1 n
  set E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e : Edge =>
    let a := e.1.1; let b := e.1.2; let p := e.2.1; let q := e.2.2
    a * p + b * q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ^ 2 ∧ n < q ^ 2 ∧
    m < a * p ∧ a * p + m < n ∧ n < a ^ 4 ∧ b ^ 3 ≤ n ∧
    (a : ℝ) * Real.exp (L ^ (3 / 50 : ℝ)) < b
  have hS_sub_E : S ⊆ E := by
    intro e he
    have heT := (Finset.mem_filter.mp he).1
    have hneq := (Finset.mem_filter.mp he).2
    obtain ⟨_, _, _, hpneq, hppr, hqpr, hpsq, hqsq, hml1, hml2, ha4, hb3, hgap, _, _⟩ := hT_props e heT
    have he_memJ : e ∈ (J ×ˢ J) ×ˢ (J ×ˢ J) := by
      rcases Finset.mem_biUnion.mp heT with ⟨⟨a, b⟩, hab, he'⟩
      rcases Finset.mem_image.mp he' with ⟨⟨p, q⟩, _, rfl⟩
      have ha_pos : 1 ≤ a := by rcases (mem_As_bounds (Finset.mem_product.mp hab).1).2.2 with ⟨k, hk⟩; omega
      have hb_pos : 1 ≤ b := by rcases (mem_Bs_bounds (Finset.mem_product.mp hab).2).2.2 with ⟨k, hk⟩; omega
      have hp_pos : 1 ≤ p := hppr.pos; have hq_pos : 1 ≤ q := hqpr.pos
      dsimp only at hneq
      have hap_le : a * p ≤ n := by omega
      have hbq_le : b * q ≤ n := by omega
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha_pos, le_trans (Nat.le_mul_of_pos_right a hp_pos) hap_le⟩,
         Finset.mem_Icc.mpr ⟨hb_pos, le_trans (Nat.le_mul_of_pos_right b hq_pos) hbq_le⟩⟩,
        Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_pos, le_trans (Nat.le_mul_of_pos_left p ha_pos) hap_le⟩,
         Finset.mem_Icc.mpr ⟨hq_pos, le_trans (Nat.le_mul_of_pos_left q hb_pos) hbq_le⟩⟩⟩
    rw [hneq] at hpsq hqsq hml1 hml2 ha4 hb3 hgap
    exact Finset.mem_filter.mpr ⟨he_memJ, hneq, hpneq, hppr, hqpr,
      hpsq, hqsq, hml1, hml2, ha4, hb3, hgap⟩
  let W := Finset.Icc 1 ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊
  let mass : Edge → ℝ := fun e => Real.log (e.2.1 : ℝ) * Real.log (e.2.2 : ℝ)
  let B_mass : ℝ := (Real.log (65 * (M : ℝ))) ^ 2
  let tol : ℝ := Real.exp (-((n : ℝ) ^ β))
  have hS_vert : ∀ e ∈ S, e.2.1 ∈ W ∧ e.2.2 ∈ W := by
    intro e he
    obtain ⟨_, _, _, _, hppr, hqpr, _, _, _, _, _, _, _, hpub, hqub⟩ := hT_props e (Finset.mem_filter.mp he).1
    exact ⟨Finset.mem_Icc.mpr ⟨hppr.pos, hpub⟩, Finset.mem_Icc.mpr ⟨hqpr.pos, hqub⟩⟩
  have hS_mass : ∀ e ∈ S, 0 ≤ mass e ∧ mass e ≤ B_mass := by
    intro e he
    have hJ := (Finset.mem_filter.mp (hS_sub_E he)).1
    have hp_b := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hJ).2).1
    have hq_b := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hJ).2).2
    refine ⟨mul_nonneg (Real.log_nonneg (by exact_mod_cast hp_b.1)) (Real.log_nonneg (by exact_mod_cast hq_b.1)), ?_⟩
    dsimp only [mass, B_mass]
    rw [sq]
    exact mul_le_mul
      (Real.log_le_log (by exact_mod_cast hp_b.1) (by exact_mod_cast (le_trans hp_b.2 hn_Icc.2)))
      (Real.log_le_log (by exact_mod_cast hq_b.1) (by exact_mod_cast (le_trans hq_b.2 hn_Icc.2)))
      (Real.log_nonneg (by exact_mod_cast hq_b.1))
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 65 * M)))
  have hS_card_le : (S.card : ℝ) ≤ (M : ℝ) ^ 2 :=
    card_S_le hε0 hε1 hM100 hb_65 fun e he => ⟨(hT_props e he).2.2.2.2.1, (hT_props e he).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  let r : ℕ := S.card / 100
  have hr_le : 100 * r ≤ S.card := by omega
  have hr_pos : 0 < r := by
    have h100n : 100 ≤ S.card := by exact_mod_cast (le_trans (hM₃ M hM3).1 hS_ge)
    omega
  have hpig : (((S.card + 1) * (Nat.floor ((S.card : ℝ) * B_mass / tol) + 1)) ^ (2 * W.card) : ℝ) <
      (4 / 3 : ℝ) ^ S.card / (S.card + 1 : ℝ) := by
    have htol_ge : Real.exp (-((65 * (M : ℝ)) ^ β)) ≤ tol :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_Icc.2) hβ0.le))
    have hfl_le : Nat.floor ((S.card : ℝ) * B_mass / tol) ≤
        Nat.floor ((S.card : ℝ) * B_mass / Real.exp (-((65 * (M : ℝ)) ^ β))) :=
      Nat.floor_mono (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) htol_ge)
    have hW_le : (W.card : ℝ) ≤ 64 * (M : ℝ) ^ (2 / 3 + ε) := by
      rw [show W.card = ⌊64 * (M : ℝ) ^ (2 / 3 + ε)⌋₊ by simp [W]]; exact Nat.floor_le (by positivity)
    refine lt_of_le_of_lt ?_ ((hM₃ M hM3).2 S.card W.card hS_ge hS_card_le hW_le)
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hfl_r : (Nat.floor ((S.card : ℝ) * B_mass / tol) : ℝ) + 1 ≤
        (Nat.floor ((S.card : ℝ) * B_mass / Real.exp (-((65 * (M : ℝ)) ^ β))) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hfl_le 1
    simpa [B_mass] using hfl_r
  obtain ⟨U, V, hUS, hVS, hUV_disj, hrU, hclose_all⟩ :=
    pigeonhole_close_pair S W mass tol B_mass (Real.exp_pos _) (sq_nonneg _) hS_vert hS_mass hr_pos hr_le hpig
  refine ⟨U, V, Finset.Subset.trans hUS hS_sub_E, Finset.Subset.trans hVS hS_sub_E, hUV_disj, ?_, ?_⟩
  · have hr_ge : (S.card : ℝ) / 200 ≤ (r : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : S.card ≤ r * 200)
    calc δ * (n : ℝ) = (c / (65 * 200)) * (n : ℝ) := by rw [hδ_eq]
      _ ≤ (c / (65 * 200)) * (65 * (M : ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hn_Icc.2) (by positivity)
      _ = (c * (M : ℝ)) / 200 := by ring
      _ ≤ (S.card : ℝ) / 200 := div_le_div_of_nonneg_right hS_ge (by norm_num)
      _ ≤ (r : ℝ) := hr_ge
      _ ≤ (U.card : ℝ) := by exact_mod_cast hrU
  · intro t _; exact hclose_all t

/-- Main lower-bound theorem: for 0 < β < 1/3, the RHS holds. -/
theorem rhs_of_lt_third {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧
      let L := 1 + Real.log n
      let m := ⌊(n : ℝ) / L ^ 12⌋₊
      let J := Finset.Icc 1 n
      let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e : Edge =>
        let a := e.1.1; let b := e.1.2; let p := e.2.1; let q := e.2.2
        a * p + b * q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ^ 2 ∧ n < q ^ 2 ∧
        m < a * p ∧ a * p + m < n ∧ n < a ^ 4 ∧ b ^ 3 ≤ n ∧
        (a : ℝ) * Real.exp (L ^ (3 / 50 : ℝ)) < b
      let mass := fun e : Edge => Real.log e.2.1 * Real.log e.2.2
      let row := fun (B : Finset Edge) (t : ℕ) => B.filter fun e => e.2.1 = t
      let col := fun (B : Finset Edge) (t : ℕ) => B.filter fun e => e.2.2 = t
      let tol := Real.exp (-((n : ℝ) ^ β))
      let close := fun (U V : Finset Edge) =>
        U.card = V.card ∧ |(∑ e ∈ U, mass e) - (∑ e ∈ V, mass e)| ≤ tol
      ∃ U V : Finset Edge, U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧
        δ * n ≤ (U.card : ℝ) ∧ ∀ t ∈ J, close (row U t) (row V t) ∧ close (col U t) (col V t) := by
  let ε : ℝ := min ((1 / 3 - β) / 2) (1 / 24)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 24 := min_le_right _ _
  have hεβ : 2 / 3 + ε + β ≤ 1 - ε := by
    have : ε ≤ (1 / 3 - β) / 2 := min_le_left _ _
    linarith
  obtain ⟨M₀, hM₀⟩ := lower_bound_at_scale hβ0 hε0 hε1 hεβ
  refine ⟨ε ^ 2 / (8192 * 65 ^ 2 * 200), by positivity, fun N => ?_⟩
  obtain ⟨n, hn_ge, hrest⟩ := hM₀ (max N M₀) (le_max_right _ _)
  exact ⟨n, le_trans (max_le_max (le_max_left N M₀) le_rfl) hn_ge, hrest⟩

end Conjectures.TriangleLogSaving.Bg02.Lower
