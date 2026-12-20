import Mathlib
import Main
import Conjectures.TriangleLogSaving.X05.Tents
import Conjectures.TriangleLogSaving.X05.Queue
import Conjectures.TriangleLogSaving.X05.MacroBase
import Conjectures.TriangleLogSaving.X05.MacroRealize
import Conjectures.TriangleLogSaving.X05.BandFlatten
import Conjectures.TriangleLogSaving.X05.TentRealize
import Conjectures.TriangleLogSaving.X05.PrimeBounds
import Conjectures.TriangleLogSaving.X05.SemiprimeBase
import Conjectures.TriangleLogSaving.X05.SemiprimeBounds


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Main

open Finset X05Tents X05Queue X05Macro X05Band X05TentRealize X05Prime X05Semi
open scoped Classical

private lemma E05_mono {B₁ B₂ : ℝ} {N : ℕ} {a : ℕ → ℝ} (hB : B₁ ≤ B₂) (hE : E05 B₁ N a) :
    E05 B₂ N a := by
  intro h hh
  refine (hE h hh).trans ?_
  have h1 : 0 ≤ (h : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_right hB h1
  linarith only [hm,
    show B₁ * (h : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 =
      B₁ * ((h : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2) by ring,
    show B₂ * (h : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2 =
      B₂ * ((h : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ) / (h : ℝ))) ^ 2) by ring]

private lemma prefix_l1_le_of_l2 {N : ℕ} {g : ℕ → ℝ}
    (hl2 : (∑ t ∈ Icc 1 N, (∑ i ∈ Icc 1 t, g i) ^ 2) ≤ (N : ℝ)) :
    (∑ t ∈ Icc 1 N, |∑ i ∈ Icc 1 t, g i|) ≤ (N : ℝ) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Icc 1 N) (f := fun t => |∑ i ∈ Icc 1 t, g i|)
  have hcard : ((Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
  have hsq_abs : (∑ t ∈ Icc 1 N, |∑ i ∈ Icc 1 t, g i| ^ 2) =
      ∑ t ∈ Icc 1 N, (∑ i ∈ Icc 1 t, g i) ^ 2 :=
    sum_congr rfl fun t _ => sq_abs _
  rw [hcard, hsq_abs] at hcs
  have hle : (∑ t ∈ Icc 1 N, |∑ i ∈ Icc 1 t, g i|) ^ 2 ≤ (N : ℝ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α := ℝ) N)
    nlinarith only [hcs, hm]
  nlinarith only [hle, sum_nonneg (s := Icc 1 N) (f := fun t => |∑ i ∈ Icc 1 t, g i|) (fun _ _ => abs_nonneg _),
    Nat.cast_nonneg (α := ℝ) N]

private lemma two_mul_add_one_pow6_le {k : ℕ} (hk : 50 ≤ k) :
    ((2 * (k : ℝ) + 1) ^ 6) ≤ (2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hrR : (50 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hstep : 2 * ((r : ℝ) + 1) + 1 ≤ (11 / 10 : ℝ) * (2 * (r : ℝ) + 1) := by linarith only [hrR]
    have hp6 := pow_le_pow_left₀ (by positivity) hstep 6
    have h11 : ((11 / 10 : ℝ) * (2 * (r : ℝ) + 1)) ^ 6 ≤ 2 * (2 * (r : ℝ) + 1) ^ 6 := by
      rw [mul_pow]
      have hnum : (11 / 10 : ℝ) ^ 6 ≤ 2 := by norm_num
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    have hpow : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
    rw [hpow]; push_cast; linarith only [ih, hp6, h11]

private lemma abs_a05_le {n : ℕ} (hn : 10 ≤ n) (S : Finset ℕ) (i : ℕ) :
    |a05 (N05 n) (m05 n) S i| ≤ 4 * L05 n := by
  obtain ⟨hm_lo, _, hm_pos⟩ := m05_bounds hn
  have hLpos := L05_pos hn
  have hL1 : (1 : ℝ) ≤ L05 n := by
    have h1 := (L05_bounds hn).1
    have h2 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [h1, h2]
  have hm_posR : (0 : ℝ) < (m05 n : ℝ) := by exact_mod_cast hm_pos
  have hratio : (N05 n : ℝ) / (m05 n : ℝ) ≤ 4 * L05 n := by
    rw [div_le_iff₀ hm_posR]
    have h1 := mul_le_mul_of_nonneg_left hm_lo (show (0 : ℝ) ≤ 4 * L05 n by positivity)
    have heq : 4 * L05 n * ((N05 n : ℝ) / (4 * L05 n)) = (N05 n : ℝ) := by field_simp [hLpos.ne']
    linarith only [h1, heq]
  unfold a05
  split_ifs
  · rw [abs_le]
    have hnn : (0 : ℝ) ≤ (N05 n : ℝ) / (m05 n : ℝ) := by positivity
    constructor <;> linarith only [hnn, hratio, hL1]
  · rw [zero_sub, abs_neg, abs_one]; linarith only [hL1]

theorem conclusion :
    (let E := fun (B : ℝ) (N : ℕ) (a : ℕ → ℝ) =>
      ∀ h ∈ Finset.Icc 1 N,
        (∑ x ∈ Finset.Icc 1 (N + h),
          (∑ j ∈ Finset.range h, if x - j ∈ Finset.Icc 1 N then a (x - j) else 0) ^ 2) ≤
        B * h * N * (Real.log (2 * (N : ℝ) / h)) ^ 2
    let S := fun (N : ℕ) (a : ℕ → ℝ) =>
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N - i), a i * a j
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ T : ℕ, ∃ n : ℕ, T < n ∧
      let N : ℕ := 2 ^ (20 * n)
      let L := Real.log N
      let m := ⌊(N : ℝ) / (3 * L)⌋₊
      let w : ℕ := 2 ^ (19 * n)
      let a := fun (A : Finset ℕ) (i : ℕ) => (if i ∈ A then (N : ℝ) / m else 0) - 1
      0 < m ∧ ∃ A D : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ D ⊆ Finset.Icc 1 N ∧ A.card = m ∧ D.card = m ∧
      (∀ i ∈ A, Nat.Prime (N + i)) ∧
      (∀ i ∈ D, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 2 * N < p ^ 3 ∧ 2 * N < q ^ 3 ∧ N + i = p * q) ∧
      (∀ j < 2 ^ n, (A ∩ Finset.Ioc (j * w) ((j + 1) * w)).card = (D ∩ Finset.Ioc (j * w) ((j + 1) * w)).card) ∧
      E B N (a A) ∧ E B N (a D) ∧ c * N * L ^ 3 ≤ |S N (a A) - S N (a D)|) := by
  obtain ⟨C_P, C_rP, hCP1, hCrP1, n_P, hn_P, hPrime⟩ := prime_even_odd_realize riemannHypothesis
  obtain ⟨C_Q, C_rQ, hCQ1, hCrQ1, n_Q, hn_Q, hSemi⟩ := semi_flat_realize riemannHypothesis
  have hCP0 : 0 ≤ C_P := by linarith only [hCP1]
  have hCrP0 : 0 ≤ C_rP := by linarith only [hCrP1]
  have hCQ0 : 0 ≤ C_Q := by linarith only [hCQ1]
  have hCrQ0 : 0 ≤ C_rQ := by linarith only [hCrQ1]
  let B₀ : ℝ := 10 ^ 8 * C_P
  have hB0_1 : 1 ≤ B₀ := by dsimp only [B₀]; linarith only [hCP1]
  have hB0_0 : 0 ≤ B₀ := by linarith only [hB0_1]
  let B : ℝ := max (10 ^ 8 * C_Q) (3 * B₀ + 1200)
  have hB_pos : 0 < B := by
    have : 3 * B₀ + 1200 ≤ B := le_max_right _ _
    linarith only [this, hB0_1]
  let c : ℝ := (1 : ℝ) / 10 ^ 6
  have hc_pos : 0 < c := by positivity
  -- Uniform constant for all exponential thresholds
  let K_all : ℝ := max (10 ^ 12 * C_P * C_rP ^ 3)
    (max (10 ^ 12 * C_Q * C_rQ ^ 3) (10 ^ 12 * (C_P + B₀) * C_rP ^ 2))
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt K_all (by norm_num : (1 : ℝ) < 2)
  refine ⟨B, c, hB_pos, hc_pos, fun T => ?_⟩
  let n : ℕ := max (max (T + 1) (max n_P n_Q)) (max (2 * n₁ + 100) 100)
  have hTn : T < n := by
    have : T + 1 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hnP : n_P ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hnQ : n_Q ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hn100 : 100 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn1_2 : 2 * n₁ + 100 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLhi := (L05_bounds hn10).2
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  -- Key exponential dominance: `K_all * n^6 ≤ 2^n`
  have hK_dom : K_all * (n : ℝ) ^ 6 ≤ (2 : ℝ) ^ n := by
    have hK_2 : K_all ≤ (2 : ℝ) ^ (n / 2) := by
      have : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ (n / 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n₁ ≤ n / 2)
      linarith only [hn₁, this]
    have hn6_2 : (n : ℝ) ^ 6 ≤ (2 : ℝ) ^ (n - n / 2) := by
      have hle : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n - n / 2) + 1)
      exact (pow_le_pow_left₀ (Nat.cast_nonneg n) hle 6).trans
        (two_mul_add_one_pow6_le (by omega : 50 ≤ n - n / 2))
    have hm := mul_le_mul hK_2 hn6_2 (by positivity) (by positivity)
    rw [← pow_add, show n / 2 + (n - n / 2) = n by omega] at hm
    exact hm
  have hn4_le_n6 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hnR]
    have h1 : (n : ℝ) ^ 4 * 1 ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hn1R) (by positivity)
    linarith only [h1, show (n : ℝ) ^ 4 * (n : ℝ) ^ 2 = (n : ℝ) ^ 6 by ring]
  have hdom_P : 10 ^ 12 * C_P * C_rP ^ 3 * (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ n := by
    have h1 : 10 ^ 12 * C_P * C_rP ^ 3 ≤ K_all := le_max_left _ _
    exact (mul_le_mul h1 hn4_le_n6 (by positivity) (le_trans (by positivity) h1)).trans hK_dom
  have hdom_Q : 10 ^ 12 * C_Q * C_rQ ^ 3 * (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ n := by
    have h1 : 10 ^ 12 * C_Q * C_rQ ^ 3 ≤ K_all := le_trans (le_max_left _ _) (le_max_right _ _)
    exact (mul_le_mul h1 hn4_le_n6 (by positivity) (le_trans (by positivity) h1)).trans hK_dom
  have hdom_T : 10 ^ 12 * (C_P + B₀) * C_rP ^ 2 * (n : ℝ) ^ 6 ≤ (2 : ℝ) ^ n := by
    have h1 : 10 ^ 12 * (C_P + B₀) * C_rP ^ 2 ≤ K_all := le_trans (le_max_right _ _) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hK_dom
  -- Obtain prime even/odd and semiprime flat realizations
  obtain ⟨r_P, P_even, P_odd, hPe_sub, hPo_sub, hdisj_P, hrP_lo, hrP_hi,
    hPe_gap, hPo_gap, hPe_l2, hPo_l2⟩ := hPrime n hnP
  obtain ⟨r_Q, Q_flat, hQf_sub, hrQ_lo, hrQ_hi, hQf_gap, hQf_l2⟩ := hSemi n hnQ
  -- Verify `4 * r_P ≤ N05 n` and `r_Q ≤ N05 n`
  have h4rP_le_N : 4 * r_P ≤ N05 n := by
    have h1 : 4 * (r_P : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) := by
      have hCr_le : 80 * C_rP * (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have hCr3 : C_rP ≤ C_rP ^ 3 := by
          have : C_rP * 1 ≤ C_rP * C_rP ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hCrP1) (by positivity)
          linarith only [this, show C_rP * C_rP ^ 2 = C_rP ^ 3 by ring]
        have hn14 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hnR]
          have : (n : ℝ) * 1 ≤ (n : ℝ) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hn1R) (by positivity)
          linarith only [this, show (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 by ring]
        have hstep : 80 * C_rP * (n : ℝ) ≤ 10 ^ 12 * C_P * C_rP ^ 3 * (n : ℝ) ^ 4 := by
          have hP : 80 * C_rP ≤ 10 ^ 12 * C_P * C_rP ^ 3 := by nlinarith only [hCP1, hCrP1, hCr3]
          exact mul_le_mul hP hn14 (by positivity) (by positivity)
        exact hstep.trans hdom_P
      have hL : (r_P : ℝ) ≤ C_rP * (2 : ℝ) ^ (10 * n) * (20 * (n : ℝ)) :=
        hrP_hi.trans (mul_le_mul_of_nonneg_left hLhi (by positivity))
      have hm := mul_le_mul_of_nonneg_right hCr_le (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
      linarith only [hL, hm, show 4 * (C_rP * (2 : ℝ) ^ (10 * n) * (20 * (n : ℝ))) = 80 * C_rP * (n : ℝ) * (2 : ℝ) ^ (10 * n) by ring]
    have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) ≤ (N05 n : ℝ) := by
      unfold N05; push_cast; rw [← pow_add]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact_mod_cast (show ((4 * r_P : ℕ) : ℝ) ≤ (N05 n : ℝ) by push_cast; linarith only [h1, h2])
  have hrQ_le_N : r_Q ≤ N05 n := by
    have h1 : (r_Q : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) := by
      have hCr_le : 20 * C_rQ * (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have hCr3 : C_rQ ≤ C_rQ ^ 3 := by
          have : C_rQ * 1 ≤ C_rQ * C_rQ ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hCrQ1) (by positivity)
          linarith only [this, show C_rQ * C_rQ ^ 2 = C_rQ ^ 3 by ring]
        have hn14 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hnR]
          have : (n : ℝ) * 1 ≤ (n : ℝ) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hn1R) (by positivity)
          linarith only [this, show (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 by ring]
        have hstep : 20 * C_rQ * (n : ℝ) ≤ 10 ^ 12 * C_Q * C_rQ ^ 3 * (n : ℝ) ^ 4 := by
          have hQ : 20 * C_rQ ≤ 10 ^ 12 * C_Q * C_rQ ^ 3 := by nlinarith only [hCQ1, hCrQ1, hCr3]
          exact mul_le_mul hQ hn14 (by positivity) (by positivity)
        exact hstep.trans hdom_Q
      have hL : (r_Q : ℝ) ≤ C_rQ * (2 : ℝ) ^ (10 * n) * (20 * (n : ℝ)) :=
        hrQ_hi.trans (mul_le_mul_of_nonneg_left hLhi (by positivity))
      have hm := mul_le_mul_of_nonneg_right hCr_le (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
      linarith only [hL, hm, show C_rQ * (2 : ℝ) ^ (10 * n) * (20 * (n : ℝ)) = 20 * C_rQ * (n : ℝ) * (2 : ℝ) ^ (10 * n) by ring]
    have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) ≤ (N05 n : ℝ) := by
      unfold N05; push_cast; rw [← pow_add]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact_mod_cast (h1.trans h2)
  -- Realize base prime subset `A₀ ⊆ P_even` and semiprime subset `D ⊆ Q_flat`
  obtain ⟨A₀, hA0_Pe, hA0_blk, hA0_card, hA0_E, hA0_gap⟩ :=
    blk_realize hn20 hCP1 hCrP1 hrP_lo hrP_hi hdom_P
      (hPe_sub.trans (primeSet_sub n))
      (div_le_div_of_nonneg_right (by norm_num : (9 / 20 : ℝ) ≤ 19 / 40) hLpos.le)
      hPe_gap (fun m hm1 hmr => hPe_l2 m hm1 (hmr.trans (by omega : r_P ≤ N05 n)))
  obtain ⟨D, hD_Qf, hD_blk, hD_card, hD_E, _⟩ :=
    blk_realize hn20 hCQ1 hCrQ1 hrQ_lo hrQ_hi hdom_Q
      (hQf_sub.trans (semiSet_sub n))
      (div_le_div_of_nonneg_right (by norm_num : (9 / 20 : ℝ) ≤ 1 / 2) hLpos.le)
      hQf_gap (fun m hm1 hmr => hQf_l2 m hm1 (hmr.trans hrQ_le_N))
  -- Realize coupled tent perturbations `A_pos, A_neg ⊆ A₀ ∪ P_odd`
  obtain ⟨s₀, hs₀_mem, A_pos, A_neg, hAp_sub, hAn_sub, hAp_blk, hAn_blk,
    hAp_card, hAn_card, hAp_E, hAn_E, hRp_l2, hRn_l2⟩ :=
    coupled_tents_realize hn20 hCP1 hCrP1 hB0_1 hrP_hi hdom_T
      (hA0_Pe.trans (hPe_sub.trans (primeSet_sub n)))
      (hPo_sub.trans (primeSet_sub n))
      (Disjoint.mono_left hA0_Pe hdisj_P)
      hA0_blk hA0_card hA0_E hA0_gap hPo_gap
      (div_le_div_of_nonneg_right (by norm_num : (1 / 5 : ℝ) ≤ 19 / 40) hLpos.le)
      (fun m hm1 hmr => hPo_l2 m hm1 (hmr.trans h4rP_le_N))
  have hs₀_hi : s₀ ≤ 2 ^ (18 * n) := (mem_Icc.mp hs₀_mem).2
  -- Second-difference lower bound on `S05`
  let a₀ := a05 (N05 n) (m05 n) A₀
  let a_pos := a05 (N05 n) (m05 n) A_pos
  let a_neg := a05 (N05 n) (m05 n) A_neg
  let b := profile n s₀
  let rp : ℕ → ℝ := fun i => a_pos i - a₀ i - b i
  let rm : ℕ → ℝ := fun i => a_neg i - a₀ i + b i
  have hap_eq : a_pos = fun i => a₀ i + b i + rp i := by funext i; dsimp only [rp]; ring
  have han_eq : a_neg = fun i => a₀ i - b i + rm i := by funext i; dsimp only [rm]; ring
  have hdiff_id := S05_second_diff (N05 n) a₀ b rp rm
  rw [← hap_eq, ← han_eq] at hdiff_id
  -- Prefix L1 bounds on `rp` and `rm`
  have hRp_l1 : (∑ t ∈ Icc 1 (N05 n), |∑ i ∈ Icc 1 t, rp i|) ≤ (N05 n : ℝ) :=
    prefix_l1_le_of_l2 hRp_l2
  have hRn_l1 : (∑ t ∈ Icc 1 (N05 n), |∑ i ∈ Icc 1 t, rm i|) ≤ (N05 n : ℝ) :=
    prefix_l1_le_of_l2 hRn_l2
  -- Pointwise bounds on `a₀`, `b`, `rp`, `rm`
  have ha0_bd : ∀ i ∈ Icc 1 (N05 n), |a₀ i| ≤ 4 * L05 n := fun i _ => abs_a05_le hn10 A₀ i
  have hb_bd : ∀ i ∈ Icc 1 (N05 n), |b i| ≤ 1 := fun i hi => by
    have h1 := profile_bound hn10 hs₀_hi (mem_Icc.mp hi).1
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (6 * n) := by
      have : n ≤ 2 ^ (6 * n) := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast this
    exact h1.trans ((div_le_one (by positivity)).mpr h2)
  have hL1 : (1 : ℝ) ≤ L05 n := by
    have h1 := (L05_bounds hn10).1; linarith only [h1, hnR]
  have hrp_bd : ∀ i ∈ Icc 1 (N05 n), |rp i| ≤ 9 * L05 n := fun i hi => by
    dsimp only [rp]
    have h1 := abs_a05_le hn10 A_pos i
    have h2 := ha0_bd i hi
    have h3 := hb_bd i hi
    have htri : |a_pos i - a₀ i - b i| ≤ |a_pos i| + |a₀ i| + |b i| := by
      have t1 := abs_sub (a_pos i - a₀ i) (b i)
      have t2 := abs_sub (a_pos i) (a₀ i)
      linarith only [t1, t2]
    linarith only [htri, h1, h2, h3, hL1]
  have hrm_bd : ∀ i ∈ Icc 1 (N05 n), |rm i| ≤ 9 * L05 n := fun i hi => by
    dsimp only [rm]
    have h1 := abs_a05_le hn10 A_neg i
    have h2 := ha0_bd i hi
    have h3 := hb_bd i hi
    have htri : |a_neg i - a₀ i + b i| ≤ |a_neg i| + |a₀ i| + |b i| := by
      have t1 := abs_add_le (a_neg i - a₀ i) (b i)
      have t2 := abs_sub (a_neg i) (a₀ i)
      linarith only [t1, t2]
    linarith only [htri, h1, h2, h3, hL1]
  -- Bound the 4 error bilinear terms using `abs_B05_le_prefix`
  have hE1 : |B05 (N05 n) a₀ (fun i => rp i + rm i)| ≤ 8 * L05 n * (N05 n : ℝ) := by
    have h1 := abs_B05_le_prefix (show (0 : ℝ) ≤ 4 * L05 n by positivity) ha0_bd (g := fun i => rp i + rm i)
    have h2 : (∑ t ∈ Icc 1 (N05 n), |∑ j ∈ Icc 1 t, (rp j + rm j)|) ≤ 2 * (N05 n : ℝ) := by
      calc
        _ ≤ ∑ t ∈ Icc 1 (N05 n), (|∑ j ∈ Icc 1 t, rp j| + |∑ j ∈ Icc 1 t, rm j|) :=
            sum_le_sum fun t _ => by rw [sum_add_distrib]; exact abs_add_le _ _
        _ = (∑ t ∈ Icc 1 (N05 n), |∑ j ∈ Icc 1 t, rp j|) + (∑ t ∈ Icc 1 (N05 n), |∑ j ∈ Icc 1 t, rm j|) :=
            sum_add_distrib
        _ ≤ (N05 n : ℝ) + (N05 n : ℝ) := add_le_add hRp_l1 hRn_l1
        _ = 2 * (N05 n : ℝ) := by ring
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have hE2 : |B05 (N05 n) b (fun i => rp i - rm i)| ≤ 2 * (N05 n : ℝ) := by
    have h1 := abs_B05_le_prefix (by norm_num : (0 : ℝ) ≤ 1) hb_bd (g := fun i => rp i - rm i)
    have h2 : (∑ t ∈ Icc 1 (N05 n), |∑ j ∈ Icc 1 t, (rp j - rm j)|) ≤ 2 * (N05 n : ℝ) := by
      calc
        _ ≤ ∑ t ∈ Icc 1 (N05 n), (|∑ j ∈ Icc 1 t, rp j| + |∑ j ∈ Icc 1 t, rm j|) :=
            sum_le_sum fun t _ => by rw [sum_sub_distrib]; exact abs_sub _ _
        _ = (∑ t ∈ Icc 1 (N05 n), |∑ j ∈ Icc 1 t, rp j|) + (∑ t ∈ Icc 1 (N05 n), |∑ j ∈ Icc 1 t, rm j|) :=
            sum_add_distrib
        _ ≤ (N05 n : ℝ) + (N05 n : ℝ) := add_le_add hRp_l1 hRn_l1
        _ = 2 * (N05 n : ℝ) := by ring
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring))
  have hE3 : |S05 (N05 n) rp| ≤ 9 * L05 n * (N05 n : ℝ) := by
    rw [← B05_self]
    exact (abs_B05_le_prefix (by positivity) hrp_bd (g := rp)).trans
      (mul_le_mul_of_nonneg_left hRp_l1 (by positivity))
  have hE4 : |S05 (N05 n) rm| ≤ 9 * L05 n * (N05 n : ℝ) := by
    rw [← B05_self]
    exact (abs_B05_le_prefix (by positivity) hrm_bd (g := rm)).trans
      (mul_le_mul_of_nonneg_left hRn_l1 (by positivity))
  have hpeak := profile_peak hn10 hs₀_hi
  have h2nd_ge : (1 / 4 : ℝ) * (N05 n : ℝ) * (n : ℝ) ^ 3 ≤
      |S05 (N05 n) a_pos + S05 (N05 n) a_neg - 2 * S05 (N05 n) a₀| := by
    have herr_le : (34 * L05 n + 4) * (N05 n : ℝ) ≤ (1 / 4 : ℝ) * (N05 n : ℝ) * (n : ℝ) ^ 3 := by
      have h1 : 34 * L05 n + 4 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ 3 := by
        have hsq : 10000 ≤ (n : ℝ) ^ 2 := by nlinarith only [hnR]
        have hcube : 10000 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hsq, hnR]
        linarith only [hLhi, hcube, hnR]
      have hm := mul_le_mul_of_nonneg_right h1 hNpos.le
      linarith only [hm, show (1 / 4 : ℝ) * (n : ℝ) ^ 3 * (N05 n : ℝ) = (1 / 4 : ℝ) * (N05 n : ℝ) * (n : ℝ) ^ 3 by ring]
    have hlow : (1 / 4 : ℝ) * (N05 n : ℝ) * (n : ℝ) ^ 3 ≤
        S05 (N05 n) a_pos + S05 (N05 n) a_neg - 2 * S05 (N05 n) a₀ := by
      have hb1 := (abs_le.mp hE1).1
      have hb2 := (abs_le.mp hE2).1
      have hb3 := (abs_le.mp hE3).1
      have hb4 := (abs_le.mp hE4).1
      linarith only [hdiff_id, hpeak, hb1, hb2, hb3, hb4, herr_le]
    exact hlow.trans (le_abs_self _)
  -- Convert `(1/16) * N * n^3` to `c * N * L^3`
  have hcNL_le : c * (N05 n : ℝ) * (L05 n) ^ 3 ≤ ((1 / 4 : ℝ) * (N05 n : ℝ) * (n : ℝ) ^ 3) / 4 := by
    have hL3 : (L05 n) ^ 3 ≤ 8000 * (n : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ hLpos.le hLhi 3
      linarith only [this, show (20 * (n : ℝ)) ^ 3 = 8000 * (n : ℝ) ^ 3 by ring]
    have hm := mul_le_mul_of_nonneg_left hL3 (show (0 : ℝ) ≤ c * (N05 n : ℝ) by positivity)
    dsimp only [c] at hm ⊢
    have hnn : 0 ≤ (N05 n : ℝ) * (n : ℝ) ^ 3 := by positivity
    linarith only [hm, hnn,
      show 1 / 10 ^ 6 * (N05 n : ℝ) * (8000 * (n : ℝ) ^ 3) = (8000 / 10 ^ 6 : ℝ) * ((N05 n : ℝ) * (n : ℝ) ^ 3) by ring,
      show 1 / 4 * (N05 n : ℝ) * (n : ℝ) ^ 3 / 4 = (1 / 16 : ℝ) * ((N05 n : ℝ) * (n : ℝ) ^ 3) by ring]
  -- Pick winning `A ∈ {A₀, A_pos, A_neg}`
  have hD_sub_Icc : D ⊆ Icc 1 (N05 n) := hD_Qf.trans (hQf_sub.trans (semiSet_sub n))
  have hD_semi : ∀ i ∈ D, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      2 * N05 n < p ^ 3 ∧ 2 * N05 n < q ^ 3 ∧ N05 n + i = p * q := fun i hi =>
    semiSet_mem_props hn20 (hQf_sub (hD_Qf hi))
  have hD_EB : E05 B (N05 n) (a05 (N05 n) (m05 n) D) := E05_mono (le_max_left _ _) hD_E
  have hA0_EB : E05 B (N05 n) (a05 (N05 n) (m05 n) A₀) :=
    E05_mono (le_trans (by dsimp only [B₀]; linarith only [hB0_1] : 10 ^ 8 * C_P ≤ 3 * B₀ + 1200) (le_max_right _ _)) hA0_E
  have hAp_EB : E05 B (N05 n) (a05 (N05 n) (m05 n) A_pos) := E05_mono (le_max_right _ _) hAp_E
  have hAn_EB : E05 B (N05 n) (a05 (N05 n) (m05 n) A_neg) := E05_mono (le_max_right _ _) hAn_E
  have hpick := pick_one_of_three (sD := S05 (N05 n) (a05 (N05 n) (m05 n) D)) h2nd_ge
  refine ⟨n, hTn, (m05_bounds hn10).2.2, ?_⟩
  rcases hpick with h0 | hp | hm
  · refine ⟨A₀, D, hA0_Pe.trans (hPe_sub.trans (primeSet_sub n)), hD_sub_Icc, hA0_card, hD_card,
      fun i hi => (mem_filter.mp (hPe_sub (hA0_Pe hi))).2, hD_semi,
      fun j hj => (hA0_blk j hj).trans (hD_blk j hj).symm,
      hA0_EB, hD_EB, hcNL_le.trans h0⟩
  · refine ⟨A_pos, D, ?_, hD_sub_Icc, hAp_card, hD_card, ?_, hD_semi,
      fun j hj => (hAp_blk j hj).trans (hD_blk j hj).symm,
      hAp_EB, hD_EB, hcNL_le.trans hp⟩
    · intro i hi
      rcases mem_union.mp (hAp_sub hi) with h1 | h2
      · exact primeSet_sub n (hPe_sub (hA0_Pe h1))
      · exact primeSet_sub n (hPo_sub h2)
    · intro i hi
      rcases mem_union.mp (hAp_sub hi) with h1 | h2
      · exact (mem_filter.mp (hPe_sub (hA0_Pe h1))).2
      · exact (mem_filter.mp (hPo_sub h2)).2
  · refine ⟨A_neg, D, ?_, hD_sub_Icc, hAn_card, hD_card, ?_, hD_semi,
      fun j hj => (hAn_blk j hj).trans (hD_blk j hj).symm,
      hAn_EB, hD_EB, hcNL_le.trans hm⟩
    · intro i hi
      rcases mem_union.mp (hAn_sub hi) with h1 | h2
      · exact primeSet_sub n (hPe_sub (hA0_Pe h1))
      · exact primeSet_sub n (hPo_sub h2)
    · intro i hi
      rcases mem_union.mp (hAn_sub hi) with h1 | h2
      · exact (mem_filter.mp (hPe_sub (hA0_Pe h1))).2
      · exact (mem_filter.mp (hPo_sub h2)).2

end X05Main

end

theorem Conjectures.TriangleLogSaving.X05 : (open scoped Classical in
let E := fun (B : ℝ) (N : ℕ) (a : ℕ → ℝ) =>
 ∀ h ∈ Finset.Icc 1 N,
 (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
   if x-j ∈ Finset.Icc 1 N then a (x-j) else 0)^2) ≤
 B*h*N*(Real.log (2*(N:ℝ)/h))^2
let S := fun (N : ℕ) (a : ℕ → ℝ) =>
 ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j
∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ T : ℕ, ∃ n : ℕ, T < n ∧
 let N : ℕ := 2^(20*n)
 let L := Real.log N
 let m := ⌊(N:ℝ)/(3*L)⌋₊
 let w : ℕ := 2^(19*n)
 let a := fun (A : Finset ℕ) (i : ℕ) => (if i ∈ A then (N:ℝ)/m else 0) - 1
 0 < m ∧ ∃ A D : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ D ⊆ Finset.Icc 1 N ∧ A.card = m ∧ D.card = m ∧
 (∀ i ∈ A, Nat.Prime (N+i)) ∧
 (∀ i ∈ D, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 2*N < p^3 ∧ 2*N < q^3 ∧ N+i=p*q) ∧
 (∀ j < 2^n, (A ∩ Finset.Ioc (j*w) ((j+1)*w)).card = (D ∩ Finset.Ioc (j*w) ((j+1)*w)).card) ∧
 E B N (a A) ∧ E B N (a D) ∧ c*N*L^3 ≤ |S N (a A)-S N (a D)|) := by
  exact X05Main.conclusion
