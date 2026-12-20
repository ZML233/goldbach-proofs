import Mathlib
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.TriangleLogSaving.X05.Tents
import Conjectures.TriangleLogSaving.X05.Queue
import Conjectures.TriangleLogSaving.X05.MacroBase
import Conjectures.TriangleLogSaving.X05.BandFlatten
import Conjectures.TriangleLogSaving.X05.PrimeBounds
import Conjectures.TriangleLogSaving.X05.SpectralBase
import Conjectures.TriangleLogSaving.X05.SpectralWindow
import Conjectures.TriangleLogSaving.X05.SemiprimeBase
import Conjectures.TriangleLogSaving.X05.SemiprimeGap
import Conjectures.TriangleLogSaving.X05.SemiprimePP


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Semi

open Finset Filter
open AM110Seed AM110Tent AM110Proof
open AnalyticNumberTheory.RiemannZeta
open X05Tents X05Queue X05Macro X05Band X05Prime X05Spectral
open scoped Classical ArithmeticFunction

/-! ### 1. Large-`m` One-Sided `errDef` and `errSur` Bounds for `semiSet` -/

private lemma semiSet_band_spec_l2 (Z : ZetaZeroEnumeration)
    {C_spec C_r T ε : ℝ} {n m : ℕ} {w : ℕ → ℝ}
    (hCspec : 0 < C_spec)
    (hSpec : ∀ (N h B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w T ε : ℝ),
      4 ≤ N → 1 ≤ h → h ≤ N → 2 ≤ B → 0 ≤ C_w →
      (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      let H_cut := max ((N : ℝ) / (h : ℝ)) (4 * (B : ℝ))
      20 ≤ H_cut → H_cut ≤ T → T ≤ 8 * (N : ℝ) →
      |ε| ≤ (h : ℝ) / (4 * (N : ℝ)) → |ε| ≤ 1 / 2 →
      (∀ x ∈ Icc h N, Real.log ((N + x - h : ℕ) : ℝ) + ε ≤ Real.log ((N + x : ℕ) : ℝ) - ε) →
      (∑ x ∈ Icc h N,
        (∑ s ∈ S, w s *
          (∫ u in (Real.log ((N + x - h : ℕ) : ℝ) + ε - Real.log (s : ℝ))..
                  (Real.log ((N + x : ℕ) : ℝ) - ε - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) ≤
      C_spec * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((h : ℝ) ^ 2 / (N : ℝ) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * H_cut + (S.card : ℝ)) +
         (N : ℝ) / H_cut * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut) +
         T / (N : ℝ) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut)))
    (hn100 : 100 ≤ n) (hnCr : C_r ≤ (n : ℝ))
    (hSum_hi : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤ 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N05 n) (hm_gt_L : L05 n < (m : ℝ))
    (hm_le : (m : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n)
    (hT_def : T = 8 * (N05 n : ℝ) / L05 n) (hT20 : 20 ≤ T)
    (hw : ∀ p ∈ pBand n, 0 ≤ w p ∧ w p ≤ (2 / L05 n) / Real.sqrt (p : ℝ))
    (hε_abs : |ε| = 1 / T)
    (hαβ_all : ∀ x ∈ Icc m (N05 n),
      Real.log ((N05 n + x - m : ℕ) : ℝ) + ε ≤ Real.log ((N05 n + x : ℕ) : ℝ) - ε) :
    (∑ x ∈ Icc m (N05 n),
      (∑ p ∈ pBand n, w p *
        (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + ε - Real.log (p : ℝ))..
                (Real.log ((N05 n + x : ℕ) : ℝ) - ε - Real.log (p : ℝ)), spectrum Z T u)) ^ 2) ≤
      512 * C_spec * (m : ℝ) := by
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hL100 : (1000 : ℝ) ≤ L05 n := by linarith only [hLlo, hnR]
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hTpos : 0 < T := by linarith only [hT20]
  obtain ⟨_, _, hP2_hi, _, _⟩ := P2_bounds hn20
  set H_cut := max ((N05 n : ℝ) / (m : ℝ)) (4 * (P2 n : ℝ))
  have h4P2_le : 4 * (P2 n : ℝ) ≤ (N05 n : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_posR]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hP2_hi (by norm_num : (0 : ℝ) ≤ 4)) hm_le hm_posR.le (by positivity)
    have heq : 4 * ((2 : ℝ) ^ (10 * n) / (L05 n) ^ 3) * (C_r * (2 : ℝ) ^ (10 * n) * L05 n) =
        (4 * C_r / (L05 n) ^ 2) * (N05 n : ℝ) := by
      unfold N05; push_cast
      have hpow : ((2 : ℝ) ^ (10 * n)) ^ 2 = (2 : ℝ) ^ (20 * n) := by rw [← pow_mul, show 10 * n * 2 = 20 * n by omega]
      field_simp [hLpos.ne']; rw [hpow, mul_comm]
    rw [heq] at h1
    have h4Cr : 4 * C_r / (L05 n) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hnCr, hLlo, hnR]
    exact h1.trans (mul_le_of_le_one_left hNpos.le h4Cr)
  have hH_eq : H_cut = (N05 n : ℝ) / (m : ℝ) := max_eq_left h4P2_le
  have hN4 : 4 ≤ N05 n := by unfold N05; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 20 * n)
  have hP2_2 : 2 ≤ P2 n := by have := (P2_bounds hn20).1; have : 2 ≤ 2 ^ (8 * n) := Nat.le_self_pow (by omega) 2; omega
  have hSB : ∀ p ∈ pBand n, p ∈ Icc 2 (P2 n) := fun p hp =>
    mem_Icc.mpr ⟨(mem_filter.mp hp).2.two_le, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have hH20 : 20 ≤ H_cut := by
    have h1 : (20 : ℝ) ≤ 4 * (P2 n : ℝ) := by
      have : 5 ≤ P2 n := by have := (P2_bounds hn20).1; have : 2 ^ 3 ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega
      have hR : (5 : ℝ) ≤ (P2 n : ℝ) := by exact_mod_cast this
      linarith only [hR]
    exact h1.trans (le_max_right _ _)
  have hHT : H_cut ≤ T := by
    rw [hH_eq, hT_def]
    have h1 : (N05 n : ℝ) / (m : ℝ) ≤ (N05 n : ℝ) / L05 n := div_le_div_of_nonneg_left hNpos.le hLpos hm_gt_L.le
    linarith only [h1, div_nonneg hNpos.le hLpos.le,
      show 8 * (N05 n : ℝ) / L05 n = 8 * ((N05 n : ℝ) / L05 n) by ring]
  have hTN : T ≤ 8 * (N05 n : ℝ) := by
    rw [hT_def]
    exact div_le_self (by positivity) (by linarith only [hL100])
  have hεm : |ε| ≤ (m : ℝ) / (4 * (N05 n : ℝ)) := by
    rw [hε_abs, hT_def]
    have heq : 1 / (8 * (N05 n : ℝ) / L05 n) = L05 n / (8 * (N05 n : ℝ)) := by field_simp [hNpos.ne', hLpos.ne']
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hm_gt_L, hNpos, hLpos]
  have hεhalf : |ε| ≤ 1 / 2 := by
    rw [hε_abs, div_le_div_iff₀ hTpos (by norm_num)]; linarith only [hT20]
  have hsp := hSpec (N05 n) m (P2 n) (pBand n) w (2 / L05 n) T ε hN4 hm1 hmN hP2_2
    (by positivity) hSB (pBand_coprime n) hw hH20 hHT hTN hεm hεhalf hαβ_all
  have hcard_le : ((pBand n).card : ℝ) ≤ H_cut := by
    have hsub : pBand n ⊆ Icc 1 (P2 n) := fun p hp => by have := mem_Ioc.mp (mem_filter.mp hp).1; exact mem_Icc.mpr ⟨by omega, this.2⟩
    have hc : ((pBand n).card : ℝ) ≤ (P2 n : ℝ) := by
      exact_mod_cast ((card_le_card hsub).trans (by rw [Nat.card_Icc]; omega : (Icc 1 (P2 n)).card ≤ P2 n))
    have h4 : (P2 n : ℝ) ≤ 4 * (P2 n : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) (P2 n)]
    exact (hc.trans h4).trans (le_max_right _ _)
  have hH_pos : 0 < H_cut := by linarith only [hH20]
  have hlog4N_sq : (2 / L05 n) ^ 2 * (Real.log (4 * (N05 n : ℝ))) ^ 2 ≤ 16 := by
    have hlog4N : Real.log (4 * (N05 n : ℝ)) ≤ 2 * L05 n := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have hlog4 : Real.log 4 ≤ L05 n := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
        linarith only [Real.log_two_lt_d9, hLlo, hnR]
      unfold L05 at hlog4 ⊢; linarith only [hlog4]
    have hnn : 0 ≤ Real.log (4 * (N05 n : ℝ)) := Real.log_nonneg (by linarith only [show (1 : ℝ) ≤ (N05 n : ℝ) by exact_mod_cast N05_pos n])
    have hsq := pow_le_pow_left₀ hnn hlog4N 2
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (2 / L05 n))
    have heq : (2 / L05 n) ^ 2 * (2 * L05 n) ^ 2 = 16 := by field_simp [hLpos.ne']; ring
    linarith only [hmul, heq]
  have hbracket : (m : ℝ) ^ 2 / (N05 n : ℝ) * ((∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) * H_cut + ((pBand n).card : ℝ)) +
      (N05 n : ℝ) / H_cut * ((∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) + ((pBand n).card : ℝ) / H_cut) +
      T / (N05 n : ℝ) * ((∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) + ((pBand n).card : ℝ) / H_cut) ≤ 32 * (m : ℝ) := by
    have ht1 : (m : ℝ) ^ 2 / (N05 n : ℝ) * ((∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) * H_cut + ((pBand n).card : ℝ)) ≤ 2 * (m : ℝ) := by
      have h1 : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) * H_cut + ((pBand n).card : ℝ) ≤ 2 * H_cut := by
        have := mul_le_mul_of_nonneg_right hSum_hi hH_pos.le; linarith only [this, hcard_le]
      calc
        _ ≤ (m : ℝ) ^ 2 / (N05 n : ℝ) * (2 * H_cut) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (m : ℝ) ^ 2 / (N05 n : ℝ) * (2 * ((N05 n : ℝ) / (m : ℝ))) := by rw [hH_eq]
        _ = 2 * (m : ℝ) := by field_simp [hNpos.ne', hm_posR.ne']
    have hMc : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) + ((pBand n).card : ℝ) / H_cut ≤ 2 := by
      have h1 : ((pBand n).card : ℝ) / H_cut ≤ 1 := (div_le_one hH_pos).mpr hcard_le
      linarith only [hSum_hi, h1]
    have ht2 : (N05 n : ℝ) / H_cut * ((∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) + ((pBand n).card : ℝ) / H_cut) ≤ 2 * (m : ℝ) := by
      calc
        _ ≤ (N05 n : ℝ) / H_cut * 2 := mul_le_mul_of_nonneg_left hMc (div_nonneg hNpos.le hH_pos.le)
        _ = (N05 n : ℝ) / ((N05 n : ℝ) / (m : ℝ)) * 2 := by rw [hH_eq]
        _ = 2 * (m : ℝ) := by field_simp [hNpos.ne', hm_posR.ne']
    have ht3 : T / (N05 n : ℝ) * ((∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) + ((pBand n).card : ℝ) / H_cut) ≤ 16 * (m : ℝ) := by
      have hTN_eq : T / (N05 n : ℝ) = 8 / L05 n := by rw [hT_def]; field_simp [hNpos.ne', hLpos.ne']
      have h8 : 8 / L05 n ≤ (m : ℝ) := by
        have h1' : 8 / L05 n ≤ 8 := div_le_self (by norm_num) (by linarith only [hL100])
        have hm8 : (8 : ℝ) ≤ (m : ℝ) := by linarith only [hm_gt_L, hL100]
        linarith only [h1', hm8]
      calc
        _ ≤ T / (N05 n : ℝ) * 2 := mul_le_mul_of_nonneg_left hMc (div_nonneg hTpos.le hNpos.le)
        _ = (8 / L05 n) * 2 := by rw [hTN_eq]
        _ ≤ 16 * (m : ℝ) := by linarith only [h8, hm_posR]
    linarith only [ht1, ht2, ht3, hm_posR]
  have hsp' : (∑ x ∈ Icc m (N05 n),
      (∑ p ∈ pBand n, w p *
        (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + ε - Real.log (p : ℝ))..
                (Real.log ((N05 n + x : ℕ) : ℝ) - ε - Real.log (p : ℝ)), spectrum Z T u)) ^ 2) ≤
      C_spec * ((2 / L05 n) ^ 2 * (Real.log (4 * (N05 n : ℝ))) ^ 2) * (32 * (m : ℝ)) := by
    have h1 := hsp.trans (mul_le_mul_of_nonneg_left hbracket (by positivity))
    linarith only [h1, show C_spec * (2 / L05 n) ^ 2 * (Real.log (4 * (N05 n : ℝ))) ^ 2 * (32 * (m : ℝ)) =
        C_spec * ((2 / L05 n) ^ 2 * (Real.log (4 * (N05 n : ℝ))) ^ 2) * (32 * (m : ℝ)) by ring]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4N_sq hCspec.le) (by positivity : 0 ≤ 32 * (m : ℝ))
  linarith only [hsp', h2]

/-- Large-`m` deficit bound (`⌈L05 n⌉₊ < m ≤ C_r * 2^(10*n) * L05 n`) for `semiSet n` at `μQ_lo n`. -/
private lemma semiSet_errDef_large (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {C_spec C_pp C_r : ℝ} (hCspec : 0 < C_spec) (hCpp : 0 < C_pp) (hCr : 1 ≤ C_r)
    (hSpec : ∀ (N h B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w T ε : ℝ),
      4 ≤ N → 1 ≤ h → h ≤ N → 2 ≤ B → 0 ≤ C_w →
      (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      let H_cut := max ((N : ℝ) / (h : ℝ)) (4 * (B : ℝ))
      20 ≤ H_cut → H_cut ≤ T → T ≤ 8 * (N : ℝ) →
      |ε| ≤ (h : ℝ) / (4 * (N : ℝ)) → |ε| ≤ 1 / 2 →
      (∀ x ∈ Icc h N, Real.log ((N + x - h : ℕ) : ℝ) + ε ≤ Real.log ((N + x : ℕ) : ℝ) - ε) →
      (∑ x ∈ Icc h N,
        (∑ s ∈ S, w s * (∫ u in (Real.log ((N + x - h : ℕ) : ℝ) + ε - Real.log (s : ℝ))..
            (Real.log ((N + x : ℕ) : ℝ) - ε - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) ≤
      C_spec * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((h : ℝ) ^ 2 / (N : ℝ) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * H_cut + (S.card : ℝ)) +
         (N : ℝ) / H_cut * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut) +
         (T / (N : ℝ)) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut)))
    {n m : ℕ} (hn100 : 100 ≤ n) (hnCr : C_r ≤ (n : ℝ)) (hCr3 : 10 ^ 6 * C_r * (L05 n) ^ 3 ≤ (2 : ℝ) ^ n)
    (hSum_hi : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤ 1)
    (hμhi : μQ_hi n ≤ 2 / L05 n)
    (hm_gt : ⌈L05 n⌉₊ < m) (hm_le : (m : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n)
    (hpp_l2 : (∑ x ∈ Icc m (N05 n),
      (∑ p ∈ pBand n,
        (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
          (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ)) ^ 2) ≤ C_pp * (m : ℝ) * (N05 n : ℝ)) :
    errDef (uBool (semiSet n)) (μQ_lo n) (N05 n) m ≤ (64 + 4 * C_pp + 4096 * C_spec) * (m : ℝ) * (N05 n : ℝ) := by
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hL100 : (1000 : ℝ) ≤ L05 n := by linarith only [hLlo, hnR]
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  obtain ⟨_, _, hP2_hi, _, hP2_sq⟩ := P2_bounds hn20
  have hm_gt_L : L05 n < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hm_gt)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_trans (by linarith only [hL100]) hm_gt_L
    exact_mod_cast this.le
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hCr0 : 0 ≤ C_r := by linarith only [hCr]
  have hL1_top : (1 : ℝ) ≤ L05 n := by linarith only [hL100]
  have hCrL_le_2n : C_r * L05 n ≤ (2 : ℝ) ^ n := by
    have hL2 : (1 : ℝ) ≤ (L05 n) ^ 2 := one_le_pow₀ hL1_top
    have h1 : C_r * L05 n * 1 ≤ C_r * L05 n * (L05 n) ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
    have h2 : C_r * L05 n * (L05 n) ^ 2 = C_r * (L05 n) ^ 3 := by ring
    linarith only [hCr3, h1, h2, show 0 ≤ C_r * (L05 n) ^ 3 by positivity]
  have hL_le_2n : L05 n ≤ (2 : ℝ) ^ n := by
    have : L05 n ≤ C_r * L05 n := by nlinarith only [hCr, hLpos]
    linarith only [this, hCrL_le_2n]
  have hmN : m ≤ N05 n := by
    have h2 := mul_le_mul_of_nonneg_right hCrL_le_2n (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
    have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) ≤ (N05 n : ℝ) := by
      unfold N05; push_cast; rw [← pow_add]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact_mod_cast (by linarith only [hm_le, h2, hpow,
      show C_r * (2 : ℝ) ^ (10 * n) * L05 n = C_r * L05 n * (2 : ℝ) ^ (10 * n) by ring] : (m : ℝ) ≤ (N05 n : ℝ))
  have hμlo_le : μQ_lo n ≤ 2 / L05 n := by
    refine le_trans (sum_le_sum fun p hp => ?_) hμhi
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hlog_pos : 0 < Real.log ((N05 n : ℝ) / (p : ℝ)) := by
      apply Real.log_pos; rw [one_lt_div hp_pos]
      have : p ^ 2 ≤ (P2 n) ^ 2 := Nat.pow_le_pow_left hp_le 2
      have hp1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) _
      have : p < N05 n := lt_of_le_of_lt (hp1.trans this) hP2_sq
      exact_mod_cast this
    have hlog_le : Real.log ((N05 n : ℝ) / (p : ℝ)) ≤ Real.log (2 * (N05 n : ℝ) / (p : ℝ)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith only [hNpos]) hp_pos.le)
    exact one_div_le_one_div_of_le (mul_pos hp_pos hlog_pos) (mul_le_mul_of_nonneg_left hlog_le hp_pos.le)
  -- Fixed bandwidth `T = 8 * N / L`
  set T := 8 * (N05 n : ℝ) / L05 n
  have hT20 : 20 ≤ T := by
    dsimp only [T]; rw [le_div_iff₀ hLpos]
    have h1 : 20 * L05 n ≤ (2 : ℝ) ^ (n + 5) := by
      rw [pow_add]; norm_num; linarith only [hL_le_2n, show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    have h2 : (2 : ℝ) ^ (n + 5) ≤ (N05 n : ℝ) := by
      unfold N05; push_cast; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    linarith only [h1, h2, hNpos]
  have hTpos : 0 < T := by linarith only [hT20]
  obtain ⟨_, _, hWbd⟩ := weight_bound Z hRH
  have hW := (hWbd T hT20).1
  -- Weight `w_lo p = 1 / (√p * log(2*N / p))`
  let w_lo : ℕ → ℝ := fun p => (1 : ℝ) / (Real.sqrt (p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ)))
  have hw_lo : ∀ p ∈ pBand n, 0 ≤ w_lo p ∧ w_lo p ≤ (2 / L05 n) / Real.sqrt (p : ℝ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hp2 : (p : ℝ) ^ 2 ≤ (N05 n : ℝ) := by
      exact_mod_cast ((Nat.pow_le_pow_left hp_le 2).trans hP2_sq.le)
    have hlog_ge : (1 / 2 : ℝ) * L05 n ≤ Real.log (2 * (N05 n : ℝ) / (p : ℝ)) := by
      have h1 : (1 / 2 : ℝ) * L05 n ≤ Real.log ((N05 n : ℝ) / (p : ℝ)) := by
        rw [Real.log_div hNpos.ne' hp_pos.ne']
        have h := Real.log_le_log (by positivity) hp2
        rw [Real.log_pow] at h; push_cast at h; unfold L05; linarith only [h]
      exact h1.trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith only [hNpos]) hp_pos.le))
    have hlog_pos : 0 < Real.log (2 * (N05 n : ℝ) / (p : ℝ)) := by linarith only [hlog_ge, hLpos]
    refine ⟨by dsimp only [w_lo]; positivity, ?_⟩
    dsimp only [w_lo]
    have h1 : 1 / (Real.sqrt (p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ))) ≤
        1 / (Real.sqrt (p : ℝ) * ((1 / 2 : ℝ) * L05 n)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (Real.sqrt_nonneg _))
    exact h1.trans_eq (by field_simp [(Real.sqrt_pos.mpr hp_pos).ne', hLpos.ne'])
  -- Per-`x` deficit upper bound
  let Epp : ℕ → ℝ := fun x =>
    ∑ p ∈ pBand n, (((Ioc ⌊((N05 n + x - m : ℕ) : ℝ) / (p : ℝ)⌋₊ ⌊((N05 n + x : ℕ) : ℝ) / (p : ℝ)⌋₊).filter
      (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ)
  let SpecLo : ℕ → ℝ := fun x =>
    ∑ p ∈ pBand n, w_lo p *
      (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (1 / T) - Real.log (p : ℝ))..
              (Real.log ((N05 n + x : ℕ) : ℝ) - (1 / T) - Real.log (p : ℝ)), spectrum Z T u)
  have hdef_pt : ∀ x ∈ Icc m (N05 n),
      max 0 (μQ_lo n * (m : ℝ) - (((Ioc (x - m) x).filter (fun i => uBool (semiSet n) i = true)).card : ℝ)) ≤
      4 * Real.sqrt (m : ℝ) + Epp x + Real.sqrt (2 * (N05 n : ℝ)) * |SpecLo x| := by
    intro x hx
    rw [card_filter_uBool, semiSet_inter_card_eq hn20 (mem_Icc.mp hx).1 (mem_Icc.mp hx).2]
    have hx1 : m ≤ x := (mem_Icc.mp hx).1
    have hx2 : x ≤ N05 n := (mem_Icc.mp hx).2
    set Nx := ((N05 n + x : ℕ) : ℝ)
    set Nxm := ((N05 n + x - m : ℕ) : ℝ)
    have hNx_lo : (N05 n : ℝ) ≤ Nx := by dsimp only [Nx]; exact_mod_cast (by omega : N05 n ≤ N05 n + x)
    have hNx_hi : Nx ≤ 2 * (N05 n : ℝ) := by
      dsimp only [Nx]
      calc ((N05 n + x : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + x ≤ 2 * N05 n)
        _ = 2 * (N05 n : ℝ) := by push_cast; rfl
    have hNxm_lo : (N05 n : ℝ) ≤ Nxm := by dsimp only [Nxm]; exact_mod_cast (by omega : N05 n ≤ N05 n + x - m)
    have hdiff : Nx - Nxm = (m : ℝ) := by
      have : N05 n + x - m + m = N05 n + x := by omega
      have hR : Nxm + (m : ℝ) = Nx := by dsimp only [Nxm, Nx]; exact_mod_cast this
      linarith only [hR]
    have hNx_pos : 0 < Nx := lt_of_lt_of_le hNpos hNx_lo
    have hNxm_pos : 0 < Nxm := lt_of_lt_of_le hNpos hNxm_lo
    have hNxm_le : Nxm ≤ Nx := by linarith only [hdiff, hm_posR]
    have hlog_ratio_lo : (m : ℝ) / Nx ≤ Real.log Nx - Real.log Nxm := by
      have h := Real.log_le_sub_one_of_pos (div_pos hNxm_pos hNx_pos)
      rw [Real.log_div hNxm_pos.ne' hNx_pos.ne'] at h
      have h1 : 1 - Nxm / Nx = (m : ℝ) / Nx := by rw [one_sub_div hNx_pos.ne', hdiff]
      linarith only [h, h1]
    have hlog_ratio_hi : Real.log Nx - Real.log Nxm ≤ (m : ℝ) / (N05 n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hNx_pos hNxm_pos)
      rw [Real.log_div hNx_pos.ne' hNxm_pos.ne', div_sub_one hNxm_pos.ne', hdiff] at h
      exact h.trans (div_le_div_of_nonneg_left hm_posR.le hNpos hNxm_lo)
    have h2T_le : 2 / T ≤ Real.log Nx - Real.log Nxm := by
      have h1 : 2 / T ≤ (m : ℝ) / (2 * (N05 n : ℝ)) := by
        dsimp only [T]
        have heq : 2 / (8 * (N05 n : ℝ) / L05 n) = L05 n / (4 * (N05 n : ℝ)) := by field_simp [hNpos.ne', hLpos.ne']; ring
        rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hm_gt_L, hNpos, hLpos]
      have h2 : (m : ℝ) / (2 * (N05 n : ℝ)) ≤ (m : ℝ) / Nx :=
        div_le_div_of_nonneg_left hm_posR.le hNx_pos hNx_hi
      exact (h1.trans h2).trans hlog_ratio_lo
    -- Per-`p` explicit formula lower bound
    have hper_p : ∀ p ∈ pBand n,
        (2 * (Real.sqrt Nx * Real.exp (-1 / T) - Real.sqrt Nxm) * Real.sqrt Nxm) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ)))) -
          Real.sqrt Nxm * (w_lo p * (2 * ((Real.log Nx - Real.log Nxm) / ((1 / 2 : ℝ) * L05 n)))) -
          Real.sqrt Nxm * (w_lo p * ∫ u in (Real.log Nxm + 1 / T - Real.log (p : ℝ))..(Real.log Nx - 1 / T - Real.log (p : ℝ)), spectrum Z T u) -
          (((Ioc ⌊Nxm / (p : ℝ)⌋₊ ⌊Nx / (p : ℝ)⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ) ≤
        (((Ioc ⌊Nxm / (p : ℝ)⌋₊ ⌊Nx / (p : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
      intro p hp
      have hp_pr : p.Prime := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hp_leR : (p : ℝ) ≤ (P2 n : ℝ) := by exact_mod_cast hp_le
      set ap := Nxm / (p : ℝ)
      set bp := Nx / (p : ℝ)
      have hap_ge : (2 : ℝ) ^ (10 * n) ≤ ap := by
        have h1 : (N05 n : ℝ) / (P2 n : ℝ) ≤ ap := div_le_div₀ hNxm_pos.le hNxm_lo hp_pos hp_leR
        have h2 : (2 : ℝ) ^ (10 * n) ≤ (N05 n : ℝ) / (P2 n : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by have := (P2_bounds hn20).1; omega : 0 < P2 n))]
          have hL1 : (1 : ℝ) ≤ (L05 n) ^ 3 := one_le_pow₀ (by linarith only [hL100])
          have hP2_leN : (P2 n : ℝ) ≤ (2 : ℝ) ^ (10 * n) := hP2_hi.trans (div_le_self (by positivity) hL1)
          have hpow : (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (10 * n) = (N05 n : ℝ) := by
            unfold N05; push_cast; rw [← pow_add]; congr 1; omega
          exact (mul_le_mul_of_nonneg_left hP2_leN (by positivity)).trans_eq hpow
        exact h2.trans h1
      have hap1 : 1 ≤ ap := (one_le_pow₀ (by norm_num)).trans hap_ge
      have hlogap_ge : (1 / 2 : ℝ) * L05 n ≤ Real.log ap := by
        have h1 := Real.log_le_log (by positivity) hap_ge
        rw [Real.log_pow] at h1
        have h10n : ((10 * n : ℕ) : ℝ) * Real.log 2 = (1 / 2 : ℝ) * L05 n := by rw [L05_eq]; push_cast; ring
        push_cast at h1 h10n; linarith only [h1, h10n]
      have hlog_ap : Real.log ap = Real.log Nxm - Real.log (p : ℝ) := Real.log_div hNxm_pos.ne' hp_pos.ne'
      have hlog_bp : Real.log bp = Real.log Nx - Real.log (p : ℝ) := Real.log_div hNx_pos.ne' hp_pos.ne'
      have hα_p : 2 / T ≤ Real.log ap + 1 / T := by
        have h2T : 2 / T ≤ 1 := by rw [div_le_one hTpos]; linarith only [hT20]
        have hL1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * L05 n := by linarith only [hL100]
        linarith only [h2T, hL1, hlogap_ge, show (0 : ℝ) < 1 / T by positivity]
      have hαβ_p : Real.log ap + 1 / T ≤ Real.log bp - 1 / T := by
        rw [hlog_ap, hlog_bp]; linarith only [h2T_le, show 2 / T = 1 / T + 1 / T by ring]
      have hexp := integrated_explicit_lower Z hRH hTpos hW hap1 (div_le_div_of_nonneg_right hNxm_le hp_pos.le) hα_p hαβ_p
      have hα_eq : Real.log ap + 1 / T = Real.log Nxm + 1 / T - Real.log (p : ℝ) := by rw [hlog_ap]; ring
      have hβ_eq : Real.log bp - 1 / T = Real.log Nx - 1 / T - Real.log (p : ℝ) := by rw [hlog_bp]; ring
      rw [hα_eq, hβ_eq] at hexp
      have hfac_nn : 0 ≤ Real.sqrt Nxm * w_lo p := mul_nonneg (Real.sqrt_nonneg _) (hw_lo p hp).1
      have hmul := mul_le_mul_of_nonneg_left hexp hfac_nn
      have hlog_quot_pos : 0 < Real.log (2 * (N05 n : ℝ) / (p : ℝ)) := by
        apply Real.log_pos; rw [one_lt_div hp_pos]
        have : P2 n ≤ (P2 n) ^ 2 := Nat.le_self_pow (by decide) _
        have hPN : (P2 n : ℝ) ≤ (N05 n : ℝ) := by exact_mod_cast (this.trans hP2_sq.le)
        linarith only [hp_leR, hPN, hNpos]
      have hmain_eq : Real.sqrt Nxm * w_lo p * (2 * (Real.sqrt bp * Real.exp (-1 / T) - Real.sqrt ap)) =
          (2 * (Real.sqrt Nx * Real.exp (-1 / T) - Real.sqrt Nxm) * Real.sqrt Nxm) *
            ((1 : ℝ) / ((p : ℝ) * Real.log (2 * (N05 n : ℝ) / (p : ℝ)))) := by
        dsimp only [w_lo, ap, bp]; rw [Real.sqrt_div hNx_pos.le, Real.sqrt_div hNxm_pos.le]
        field_simp [(Real.sqrt_pos.mpr hp_pos).ne', hp_pos.ne', hlog_quot_pos.ne']
        rw [show Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) from Real.sq_sqrt hp_pos.le]
      have htriv_p : (Real.log bp - Real.log ap) / (Real.log ap + 1 / T) ≤
          (Real.log Nx - Real.log Nxm) / ((1 / 2 : ℝ) * L05 n) := by
        rw [hlog_bp, hlog_ap, show Real.log Nx - Real.log (p : ℝ) - (Real.log Nxm - Real.log (p : ℝ)) =
            Real.log Nx - Real.log Nxm by ring]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.log_le_log hNxm_pos hNxm_le))
          (by positivity) (by linarith only [hlogap_ge, hlog_ap, show (0 : ℝ) < 1 / T by positivity])
      have hrhs_le : Real.sqrt Nxm * w_lo p * (∑ q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊, Λ q / Real.sqrt (q : ℝ)) ≤
          (((Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter Nat.Prime).card : ℝ) +
          (((Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter (fun q => IsPrimePow q ∧ ¬ q.Prime)).card : ℝ) := by
        have hterm_le : ∀ q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊,
            Real.sqrt Nxm * w_lo p * (Λ q / Real.sqrt (q : ℝ)) ≤
            if q.Prime then (1 : ℝ) else if IsPrimePow q then (1 : ℝ) else 0 := by
          intro q hq
          have hq_gt : ap < (q : ℝ) := (Nat.floor_lt (by linarith only [hap1])).mp (mem_Ioc.mp hq).1
          have hq_le : (q : ℝ) ≤ bp := (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp hq).2
          have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (by linarith only [hap1]) hq_gt
          have hbp_le : bp ≤ 2 * (N05 n : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hNx_hi hp_pos.le
          have hsqrt_le : Real.sqrt Nxm / (Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity), ← Real.sqrt_mul hp_pos.le]
            apply Real.sqrt_le_sqrt
            have : ap * (p : ℝ) = Nxm := div_mul_cancel₀ Nxm hp_pos.ne'
            nlinarith only [hq_gt, hp_pos, this]
          have hΛ_le : Λ q ≤ Real.log (2 * (N05 n : ℝ) / (p : ℝ)) :=
            ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hq_pos (hq_le.trans hbp_le))
          have hle1 : Real.sqrt Nxm * w_lo p * (Λ q / Real.sqrt (q : ℝ)) ≤ 1 := by
            have heq : Real.sqrt Nxm * w_lo p * (Λ q / Real.sqrt (q : ℝ)) =
                (Real.sqrt Nxm / (Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ))) *
                  (Λ q / Real.log (2 * (N05 n : ℝ) / (p : ℝ))) := by
              dsimp only [w_lo]; field_simp [(Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne', hlog_quot_pos.ne']
            rw [heq]
            exact (mul_le_of_le_one_left (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_quot_pos.le) hsqrt_le).trans
              ((div_le_one hlog_quot_pos).mpr hΛ_le)
          by_cases hqp : q.Prime
          · rw [ite_eq_left hqp]; exact hle1
          · rw [ite_eq_right hqp]
            by_cases hqpp : IsPrimePow q
            · rw [ite_eq_left hqpp]; exact hle1
            · rw [ite_eq_right hqpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hqpp, zero_div, mul_zero]
        rw [mul_sum]
        calc
          _ ≤ ∑ q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊, (if q.Prime then (1 : ℝ) else if IsPrimePow q then (1 : ℝ) else 0) := sum_le_sum hterm_le
          _ = ∑ q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊, ((if q.Prime then (1 : ℝ) else 0) + (if IsPrimePow q ∧ ¬ q.Prime then (1 : ℝ) else 0)) := by
              refine sum_congr rfl fun q _ => ?_; by_cases hqp : q.Prime <;> by_cases hqpp : IsPrimePow q <;> simp [hqp, hqpp]
          _ = _ := by rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
      have htriv_mul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htriv_p (by norm_num : (0 : ℝ) ≤ 2)) hfac_nn
      rw [mul_sub, mul_sub, hmain_eq] at hmul
      simp_rw [mul_assoc (Real.sqrt Nxm) (w_lo p)] at hmul htriv_mul hrhs_le
      rw [hα_eq] at htriv_mul
      linarith only [hmul, hrhs_le, htriv_mul]
    have hsum_all := sum_le_sum hper_p
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum_all
    -- Deterministic error bound: `μQ_lo n * m - main + triv ≤ 4 * √m`
    have hmain_gap : (m : ℝ) - (m : ℝ) ^ 2 / (N05 n : ℝ) - (1 / 2 : ℝ) * L05 n ≤
        2 * (Real.sqrt Nx * Real.exp (-1 / T) - Real.sqrt Nxm) * Real.sqrt Nxm := by
      have hexp_ge : 1 - 1 / T ≤ Real.exp (-1 / T) := by
        linarith only [Real.add_one_le_exp (-1 / T), show -1 / T = -(1 / T) by ring]
      have hsq_diff : (m : ℝ) / (2 * Real.sqrt Nx) ≤ Real.sqrt Nx - Real.sqrt Nxm := by
        have hprod : (Real.sqrt Nx - Real.sqrt Nxm) * (Real.sqrt Nx + Real.sqrt Nxm) = (m : ℝ) := by
          nlinarith only [Real.sq_sqrt hNx_pos.le, Real.sq_sqrt hNxm_pos.le, hdiff]
        rw [div_le_iff₀ (by positivity)]
        have hsum_le : Real.sqrt Nx + Real.sqrt Nxm ≤ 2 * Real.sqrt Nx := by linarith only [Real.sqrt_le_sqrt hNxm_le]
        have hnn : 0 ≤ Real.sqrt Nx - Real.sqrt Nxm := sub_nonneg.mpr (Real.sqrt_le_sqrt hNxm_le)
        nlinarith only [hprod, hsum_le, hnn]
      have h1 : (m : ℝ) - (m : ℝ) ^ 2 / (N05 n : ℝ) ≤ 2 * (Real.sqrt Nx - Real.sqrt Nxm) * Real.sqrt Nxm := by
        have hsub : 1 - (m : ℝ) / (N05 n : ℝ) ≤ Real.sqrt Nxm / Real.sqrt Nx := by
          have h1' : (1 - (m : ℝ) / (N05 n : ℝ)) * Real.sqrt Nx ≤ Real.sqrt Nxm := by
            by_cases hneg : 1 - (m : ℝ) / (N05 n : ℝ) ≤ 0
            · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg Nx)).trans (Real.sqrt_nonneg Nxm)
            · push Not at hneg
              have hsq : ((1 - (m : ℝ) / (N05 n : ℝ)) * Real.sqrt Nx) ^ 2 ≤ (Real.sqrt Nxm) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hNx_pos.le, Real.sq_sqrt hNxm_pos.le]
                have h2 : (1 - (m : ℝ) / (N05 n : ℝ)) ^ 2 ≤ 1 - (m : ℝ) / Nx := by
                  have hle1 : (m : ℝ) / Nx ≤ (m : ℝ) / (N05 n : ℝ) := div_le_div_of_nonneg_left hm_posR.le hNpos hNx_lo
                  nlinarith only [hle1, hneg, show 0 ≤ (m : ℝ) / (N05 n : ℝ) by positivity]
                have hm2 := mul_le_mul_of_nonneg_right h2 hNx_pos.le
                have heq : (1 - (m : ℝ) / Nx) * Nx = Nxm := by field_simp [hNx_pos.ne']; linarith only [hdiff]
                linarith only [hm2, heq]
              nlinarith only [hsq, Real.sqrt_nonneg Nxm, hneg, Real.sqrt_nonneg Nx]
          exact (le_div_iff₀ (Real.sqrt_pos.mpr hNx_pos)).mpr h1'
        have hm1 := mul_le_mul hsq_diff (show (1 - (m : ℝ) / (N05 n : ℝ)) * Real.sqrt Nx ≤ Real.sqrt Nxm from
          (le_div_iff₀ (Real.sqrt_pos.mpr hNx_pos)).mp hsub)
          (by nlinarith only [show (m : ℝ) ≤ (N05 n : ℝ) by exact_mod_cast hmN, hNpos, Real.sqrt_nonneg Nx,
            show (1 - (m : ℝ) / (N05 n : ℝ)) * (N05 n : ℝ) = (N05 n : ℝ) - (m : ℝ) by field_simp [hNpos.ne']])
          (sub_nonneg.mpr (Real.sqrt_le_sqrt hNxm_le))
        have heq : (m : ℝ) / (2 * Real.sqrt Nx) * ((1 - (m : ℝ) / (N05 n : ℝ)) * Real.sqrt Nx) =
            (1 / 2 : ℝ) * ((m : ℝ) - (m : ℝ) ^ 2 / (N05 n : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hNx_pos).ne', hNpos.ne']
        linarith only [hm1, heq]
      have h2 : 2 * Real.sqrt Nx * (1 / T) * Real.sqrt Nxm ≤ (1 / 2 : ℝ) * L05 n := by
        have hss : Real.sqrt Nx * Real.sqrt Nxm ≤ 2 * (N05 n : ℝ) := by
          have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNxm_le) (Real.sqrt_nonneg Nx)
          rw [Real.mul_self_sqrt hNx_pos.le] at this; linarith only [this, hNx_hi]
        have heq : 2 * (2 * (N05 n : ℝ)) * (1 / T) = (1 / 2 : ℝ) * L05 n := by
          dsimp only [T]; field_simp [hNpos.ne', hLpos.ne']; norm_num
        have hm := mul_le_mul_of_nonneg_right hss (by positivity : 0 ≤ 2 * (1 / T))
        linarith only [hm, heq]
      have h3 : 2 * (Real.sqrt Nx * (1 - 1 / T) - Real.sqrt Nxm) * Real.sqrt Nxm ≤
          2 * (Real.sqrt Nx * Real.exp (-1 / T) - Real.sqrt Nxm) * Real.sqrt Nxm := by
        have := mul_le_mul_of_nonneg_left hexp_ge (Real.sqrt_nonneg Nx); nlinarith only [this, Real.sqrt_nonneg Nxm]
      linarith only [h1, h2, h3]
    have hμ_nn : 0 ≤ μQ_lo n := sum_nonneg fun p hp => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
      have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have h1 : (1 : ℝ) < 2 * (N05 n : ℝ) / (p : ℝ) := by
        rw [one_lt_div hp_pos]
        have : P2 n ≤ (P2 n) ^ 2 := Nat.le_self_pow (by decide) _
        have hPN : (P2 n : ℝ) ≤ (N05 n : ℝ) := by exact_mod_cast (this.trans hP2_sq.le)
        linarith only [show (p : ℝ) ≤ (P2 n : ℝ) by exact_mod_cast hp_le, hPN, hNpos]
      exact div_nonneg zero_le_one (mul_nonneg hp_pos.le (Real.log_pos h1).le)
    have hdet_m2 : ((m : ℝ) ^ 2 / (N05 n : ℝ) + (1 / 2 : ℝ) * L05 n) * μQ_lo n ≤ 3 * Real.sqrt (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hμlo_le (by positivity : 0 ≤ (m : ℝ) ^ 2 / (N05 n : ℝ) + (1 / 2 : ℝ) * L05 n)
      have hhalf : (1 / 2 : ℝ) * L05 n * (2 / L05 n) = 1 := by field_simp [hLpos.ne']
      have hrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hm1
      have hm2_le : (m : ℝ) ^ 2 / (N05 n : ℝ) * (2 / L05 n) ≤ 2 * Real.sqrt (m : ℝ) := by
        have hsq : ((m : ℝ) ^ 2 / ((N05 n : ℝ) * L05 n)) ^ 2 ≤ (Real.sqrt (m : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hm_posR.le, div_le_iff₀ (by positivity)]
          have h3 : (m : ℝ) ^ 3 ≤ (N05 n : ℝ) ^ 2 * (L05 n) ^ 2 := by
            have h1' : (m : ℝ) ^ 3 ≤ (C_r * (2 : ℝ) ^ (10 * n) * L05 n) ^ 3 := pow_le_pow_left₀ hm_posR.le hm_le 3
            have h2' : (C_r * (2 : ℝ) ^ (10 * n) * L05 n) ^ 3 = (C_r ^ 3 * L05 n) * (2 : ℝ) ^ (30 * n) * (L05 n) ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul, show 10 * n * 3 = 30 * n by omega]; ring
            have h3' : C_r ^ 3 * L05 n ≤ (2 : ℝ) ^ (10 * n) := by
              have hCr2n : C_r ≤ (2 : ℝ) ^ n := by
                have : C_r ≤ C_r * L05 n := by nlinarith only [hCr0, hL1_top]
                linarith only [this, hCrL_le_2n]
              have hC3 : C_r ^ 3 ≤ (2 : ℝ) ^ (3 * n) := by
                have := pow_le_pow_left₀ (by linarith only [hCr]) hCr2n 3
                rwa [← pow_mul, show n * 3 = 3 * n by omega] at this
              have hm' := mul_le_mul hC3 hL_le_2n hLpos.le (by positivity)
              rw [← pow_add, show 3 * n + n = 4 * n by omega] at hm'
              have h410 : (2 : ℝ) ^ (4 * n) ≤ (2 : ℝ) ^ (10 * n) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              linarith only [hm', h410]
            have h4' : (C_r ^ 3 * L05 n) * (2 : ℝ) ^ (30 * n) ≤ (N05 n : ℝ) ^ 2 := by
              have hm' := mul_le_mul_of_nonneg_right h3' (show (0 : ℝ) ≤ (2 : ℝ) ^ (30 * n) by positivity)
              have hpow : (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (30 * n) = (N05 n : ℝ) ^ 2 := by
                unfold N05; push_cast; rw [← pow_add, ← pow_mul]; congr 1; omega
              linarith only [hm', hpow]
            have h5' := mul_le_mul_of_nonneg_right h4' (sq_nonneg (L05 n))
            linarith only [h1', h2', h5']
          have h4 := mul_le_mul_of_nonneg_left h3 hm_posR.le
          have heq : (m : ℝ) * ((N05 n : ℝ) ^ 2 * (L05 n) ^ 2) = (m : ℝ) * ((N05 n : ℝ) * L05 n) ^ 2 := by ring
          linarith only [h4, heq, show ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) * (m : ℝ) ^ 3 by ring]
        have hrt : (m : ℝ) ^ 2 / ((N05 n : ℝ) * L05 n) ≤ Real.sqrt (m : ℝ) := by
          nlinarith only [hsq, Real.sqrt_nonneg (m : ℝ), show 0 ≤ (m : ℝ) ^ 2 / ((N05 n : ℝ) * L05 n) by positivity]
        linarith only [hrt, show (m : ℝ) ^ 2 / (N05 n : ℝ) * (2 / L05 n) = 2 * ((m : ℝ) ^ 2 / ((N05 n : ℝ) * L05 n)) by ring]
      linarith only [h1, hhalf, hrt1, hm2_le, show ((m : ℝ) ^ 2 / (N05 n : ℝ) + (1 / 2 : ℝ) * L05 n) * (2 / L05 n) =
          (m : ℝ) ^ 2 / (N05 n : ℝ) * (2 / L05 n) + (1 / 2 : ℝ) * L05 n * (2 / L05 n) by ring]
    have htriv_bd : Real.sqrt Nxm * (∑ p ∈ pBand n, w_lo p * (2 * ((Real.log Nx - Real.log Nxm) / ((1 / 2 : ℝ) * L05 n)))) ≤
        Real.sqrt (m : ℝ) := by
      rw [← sum_mul]
      have hw_sum : (∑ p ∈ pBand n, w_lo p) ≤ (2 / L05 n) * (2 : ℝ) ^ (5 * n) := by
        have hsqrt_P2 : Real.sqrt (P2 n : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
          have hsq : (Real.sqrt (P2 n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (5 * n)) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, show 5 * n * 2 = 10 * n by omega]
            have hL1 : (1 : ℝ) ≤ (L05 n) ^ 3 := one_le_pow₀ (by linarith only [hL100])
            exact hP2_hi.trans (div_le_self (by positivity) hL1)
          nlinarith only [hsq, Real.sqrt_nonneg (P2 n : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ (5 * n) by positivity]
        have hpt : ∀ p ∈ pBand n, w_lo p ≤ (2 / L05 n) * Real.sqrt (P2 n : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
          intro p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
          have hp_le : (p : ℝ) ≤ (P2 n : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
          have h2 : (1 : ℝ) / Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div, div_eq_div_iff (Real.sqrt_pos.mpr hp_pos).ne' hp_pos.ne', one_mul, Real.mul_self_sqrt hp_pos.le]
          have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp_le) (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ)))
            (by positivity : 0 ≤ 2 / L05 n)
          rw [← h2, ← mul_assoc] at h3
          linarith only [(hw_lo p hp).2, h3, show (2 / L05 n) / Real.sqrt (p : ℝ) = (2 / L05 n) * (1 / Real.sqrt (p : ℝ)) by ring]
        calc
          _ ≤ (2 / L05 n) * Real.sqrt (P2 n : ℝ) * ∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ) := by rw [mul_sum]; exact sum_le_sum hpt
          _ ≤ (2 / L05 n) * Real.sqrt (P2 n : ℝ) * 1 := mul_le_mul_of_nonneg_left hSum_hi (by positivity)
          _ ≤ (2 / L05 n) * (2 : ℝ) ^ (5 * n) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hsqrt_P2 (by positivity)
      have hsqrt_Nxm : Real.sqrt Nxm ≤ 2 * (2 : ℝ) ^ (10 * n) := by
        have hsq : (Real.sqrt Nxm) ^ 2 ≤ (2 * (2 : ℝ) ^ (10 * n)) ^ 2 := by
          rw [Real.sq_sqrt hNxm_pos.le, mul_pow, ← pow_mul, show 10 * n * 2 = 20 * n by omega]
          have : Nxm ≤ 2 * (2 : ℝ) ^ (20 * n) := by have := hNxm_le.trans hNx_hi; unfold N05 at this; push_cast at this; exact this
          linarith only [this, show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * n) by positivity]
        nlinarith only [hsq, Real.sqrt_nonneg Nxm, show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity]
      have htriv_fac : 2 * ((Real.log Nx - Real.log Nxm) / ((1 / 2 : ℝ) * L05 n)) ≤ 4 * (m : ℝ) / (L05 n * (N05 n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_ratio_hi (show 0 ≤ (1 / 2 : ℝ) * L05 n by positivity)) (by norm_num : (0 : ℝ) ≤ 2)
        exact h1.trans_eq (by field_simp [hLpos.ne', hNpos.ne']; ring)
      have hprod := mul_le_mul hsqrt_Nxm (mul_le_mul hw_sum htriv_fac
        (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (Real.log_le_log hNxm_pos hNxm_le)) (by positivity))) (by positivity))
        (mul_nonneg (sum_nonneg fun p hp => (hw_lo p hp).1) (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (Real.log_le_log hNxm_pos hNxm_le)) (by positivity)))) (by positivity)
      have hsimp : (2 * (2 : ℝ) ^ (10 * n)) * (((2 / L05 n) * (2 : ℝ) ^ (5 * n)) * (4 * (m : ℝ) / (L05 n * (N05 n : ℝ)))) =
          16 * (m : ℝ) / ((2 : ℝ) ^ (5 * n) * (L05 n) ^ 2) := by
        have hN_eq : (N05 n : ℝ) = (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (5 * n) := by
          unfold N05; push_cast; rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hN_eq]; field_simp [hLpos.ne', show (2 : ℝ) ^ (10 * n) ≠ 0 by positivity, show (2 : ℝ) ^ (5 * n) ≠ 0 by positivity]; ring
      rw [hsimp] at hprod
      have hle_1 : 16 * (m : ℝ) / ((2 : ℝ) ^ (5 * n) * (L05 n) ^ 2) ≤ Real.sqrt (m : ℝ) := by
        have hsq : (16 * (m : ℝ) / ((2 : ℝ) ^ (5 * n) * (L05 n) ^ 2)) ^ 2 ≤ (Real.sqrt (m : ℝ)) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, ← pow_mul, show 5 * n * 2 = 10 * n by omega, Real.sq_sqrt hm_posR.le]
          rw [div_le_iff₀ (by positivity)]
          have h256 : 256 * C_r ≤ (L05 n) ^ 3 := by
            have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
            have hLsq : 100 * (n : ℝ) ^ 2 ≤ (L05 n) ^ 2 := by nlinarith only [hLlo, hnR]
            nlinarith only [hnCr, hLlo, hLsq, hnR]
          have hm_bd : 256 * (m : ℝ) ≤ (2 : ℝ) ^ (10 * n) * (L05 n) ^ 4 := by
            have h1 := mul_le_mul_of_nonneg_right h256 (by positivity : 0 ≤ (2 : ℝ) ^ (10 * n) * L05 n)
            have h2 := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 256)
            linarith only [h1, h2, show (L05 n) ^ 3 * ((2 : ℝ) ^ (10 * n) * L05 n) = (2 : ℝ) ^ (10 * n) * (L05 n) ^ 4 by ring]
          have h3 := mul_le_mul_of_nonneg_left hm_bd hm_posR.le
          linarith only [h3, show (m : ℝ) * (256 * (m : ℝ)) = 16 ^ 2 * (m : ℝ) ^ 2 by ring,
            show (m : ℝ) * ((2 : ℝ) ^ (10 * n) * (L05 n) ^ 4) = (m : ℝ) * ((2 : ℝ) ^ (10 * n) * ((L05 n) ^ 2) ^ 2) by ring]
        nlinarith only [hsq, Real.sqrt_nonneg (m : ℝ), show 0 ≤ 16 * (m : ℝ) / ((2 : ℝ) ^ (5 * n) * (L05 n) ^ 2) by positivity]
      exact hprod.trans hle_1
    have hspec_abs : Real.sqrt Nxm * SpecLo x ≤ Real.sqrt (2 * (N05 n : ℝ)) * |SpecLo x| := by
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self (SpecLo x)) (Real.sqrt_nonneg Nxm)
      have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hNxm_le.trans hNx_hi)) (abs_nonneg (SpecLo x))
      exact h1.trans h2
    apply max_le
    · exact add_nonneg (add_nonneg (by positivity) (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
    · have hmul_main := mul_le_mul_of_nonneg_right hmain_gap hμ_nn
      dsimp only [Epp, SpecLo] at hsum_all hspec_abs ⊢
      rw [sub_mul, sub_mul, mul_comm (m : ℝ)] at hmul_main
      unfold μQ_lo at hmul_main hdet_m2 ⊢
      linarith only [hsum_all, hmul_main, hdet_m2, htriv_bd, hspec_abs]
  -- Square `hdef_pt` and sum over `x ∈ Icc m (N05 n)`!
  have hsq_sum : errDef (uBool (semiSet n)) (μQ_lo n) (N05 n) m ≤
      64 * (m : ℝ) * (N05 n : ℝ) + 4 * (∑ x ∈ Icc m (N05 n), (Epp x) ^ 2) +
      8 * (N05 n : ℝ) * (∑ x ∈ Icc m (N05 n), (SpecLo x) ^ 2) := by
    unfold errDef
    have hpt_sq : ∀ x ∈ Icc m (N05 n),
        (max 0 (μQ_lo n * (m : ℝ) - (((Ioc (x - m) x).filter (fun i => uBool (semiSet n) i = true)).card : ℝ))) ^ 2 ≤
        64 * (m : ℝ) + 4 * (Epp x) ^ 2 + 8 * (N05 n : ℝ) * (SpecLo x) ^ 2 := by
      intro x hx
      have h1 := pow_le_pow_left₀ (le_max_left _ _) (hdef_pt x hx) 2
      set A := 4 * Real.sqrt (m : ℝ)
      set B := Epp x
      set C := Real.sqrt (2 * (N05 n : ℝ)) * |SpecLo x|
      have h3 : (A + B + C) ^ 2 ≤ 4 * A ^ 2 + 4 * B ^ 2 + 4 * C ^ 2 := by
        nlinarith only [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
      have hA : 4 * A ^ 2 = 64 * (m : ℝ) := by dsimp only [A]; rw [mul_pow, Real.sq_sqrt hm_posR.le]; ring
      have hC : 4 * C ^ 2 = 8 * (N05 n : ℝ) * (SpecLo x) ^ 2 := by
        dsimp only [C]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
      linarith only [h1, h3, hA, hC]
    have hcardN : ((Icc m (N05 n)).card : ℝ) ≤ (N05 n : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc m (N05 n)).card ≤ N05 n)
    calc
      _ ≤ ∑ x ∈ Icc m (N05 n), (64 * (m : ℝ) + 4 * (Epp x) ^ 2 + 8 * (N05 n : ℝ) * (SpecLo x) ^ 2) := sum_le_sum hpt_sq
      _ = ((Icc m (N05 n)).card : ℝ) * (64 * (m : ℝ)) + 4 * (∑ x ∈ Icc m (N05 n), (Epp x) ^ 2) +
          8 * (N05 n : ℝ) * (∑ x ∈ Icc m (N05 n), (SpecLo x) ^ 2) := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
      _ ≤ 64 * (m : ℝ) * (N05 n : ℝ) + _ + _ := by
          have := mul_le_mul_of_nonneg_right hcardN (by positivity : 0 ≤ 64 * (m : ℝ))
          linarith only [this]
  have hsp_le : (∑ x ∈ Icc m (N05 n), (SpecLo x) ^ 2) ≤ 512 * C_spec * (m : ℝ) :=
    semiSet_band_spec_l2 Z hCspec hSpec hn100 hnCr hSum_hi hm1 hmN hm_gt_L hm_le rfl hT20 hw_lo
      (by rw [abs_of_pos (by positivity : 0 < 1 / T)])
      (fun x hx => by
        have hx1 : m ≤ x := (mem_Icc.mp hx).1; have hx2 : x ≤ N05 n := (mem_Icc.mp hx).2
        have hNx_pos : (0 : ℝ) < ((N05 n + x : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N05 n + x)
        have hNxm_pos : (0 : ℝ) < ((N05 n + x - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N05 n + x - m)
        have hNx_hi : ((N05 n + x : ℕ) : ℝ) ≤ 2 * (N05 n : ℝ) := by
          calc ((N05 n + x : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + x ≤ 2 * N05 n)
            _ = 2 * (N05 n : ℝ) := by push_cast; rfl
        have hdiff : ((N05 n + x : ℕ) : ℝ) - ((N05 n + x - m : ℕ) : ℝ) = (m : ℝ) := by
          have : N05 n + x - m + m = N05 n + x := by omega
          have hR : ((N05 n + x - m : ℕ) : ℝ) + (m : ℝ) = ((N05 n + x : ℕ) : ℝ) := by exact_mod_cast this
          linarith only [hR]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hNxm_pos hNx_pos)
        rw [Real.log_div hNxm_pos.ne' hNx_pos.ne'] at hlog
        have h1 : 1 - ((N05 n + x - m : ℕ) : ℝ) / ((N05 n + x : ℕ) : ℝ) = (m : ℝ) / ((N05 n + x : ℕ) : ℝ) := by
          rw [one_sub_div hNx_pos.ne', hdiff]
        have h2 : 2 / T ≤ (m : ℝ) / ((N05 n + x : ℕ) : ℝ) := by
          have h21 : 2 / T ≤ (m : ℝ) / (2 * (N05 n : ℝ)) := by
            dsimp only [T]
            have heq : 2 / (8 * (N05 n : ℝ) / L05 n) = L05 n / (4 * (N05 n : ℝ)) := by field_simp [hNpos.ne', hLpos.ne']; ring
            rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hm_gt_L, hNpos, hLpos]
          exact h21.trans (div_le_div_of_nonneg_left hm_posR.le hNx_pos hNx_hi)
        linarith only [hlog, h1, h2, show 2 / T = 1 / T + 1 / T by ring])
  have h1 := hsq_sum.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpp_l2 (by norm_num : (0 : ℝ) ≤ 4)))
    (mul_le_mul_of_nonneg_left hsp_le (show (0 : ℝ) ≤ 8 * (N05 n : ℝ) by positivity)))
  linarith only [h1]

/-- Large-`m` surplus bound (`⌈L05 n⌉₊ < m ≤ C_r * 2^(10*n) * L05 n`) for `semiSet n` at `μQ_hi n`. -/
private lemma semiSet_errSur_large (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {C_spec C_r : ℝ} (hCspec : 0 < C_spec) (hCr : 1 ≤ C_r)
    (hSpec : ∀ (N h B : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (C_w T ε : ℝ),
      4 ≤ N → 1 ≤ h → h ≤ N → 2 ≤ B → 0 ≤ C_w →
      (∀ s ∈ S, s ∈ Icc 2 B) →
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Nat.Coprime s₁ s₂) →
      (∀ s ∈ S, 0 ≤ w s ∧ w s ≤ C_w / Real.sqrt (s : ℝ)) →
      let H_cut := max ((N : ℝ) / (h : ℝ)) (4 * (B : ℝ))
      20 ≤ H_cut → H_cut ≤ T → T ≤ 8 * (N : ℝ) →
      |ε| ≤ (h : ℝ) / (4 * (N : ℝ)) → |ε| ≤ 1 / 2 →
      (∀ x ∈ Icc h N, Real.log ((N + x - h : ℕ) : ℝ) + ε ≤ Real.log ((N + x : ℕ) : ℝ) - ε) →
      (∑ x ∈ Icc h N,
        (∑ s ∈ S, w s * (∫ u in (Real.log ((N + x - h : ℕ) : ℝ) + ε - Real.log (s : ℝ))..
            (Real.log ((N + x : ℕ) : ℝ) - ε - Real.log (s : ℝ)), spectrum Z T u)) ^ 2) ≤
      C_spec * C_w ^ 2 * (Real.log (4 * (N : ℝ))) ^ 2 *
        ((h : ℝ) ^ 2 / (N : ℝ) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) * H_cut + (S.card : ℝ)) +
         (N : ℝ) / H_cut * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut) +
         (T / (N : ℝ)) * ((∑ s ∈ S, (1 : ℝ) / (s : ℝ)) + (S.card : ℝ) / H_cut)))
    {n m : ℕ} (hn100 : 100 ≤ n) (hnCr : C_r ≤ (n : ℝ)) (hCr3 : 10 ^ 6 * C_r * (L05 n) ^ 3 ≤ (2 : ℝ) ^ n)
    (hSum_hi : (∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ)) ≤ 1)
    (hμhi : μQ_hi n ≤ 2 / L05 n)
    (hm_gt : ⌈L05 n⌉₊ < m) (hm_le : (m : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n) :
    errSur (uBool (semiSet n)) (μQ_hi n) (N05 n) m ≤ (64 + 2048 * C_spec) * (m : ℝ) * (N05 n : ℝ) := by
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hL100 : (1000 : ℝ) ≤ L05 n := by linarith only [hLlo, hnR]
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  obtain ⟨_, _, hP2_hi, _, hP2_sq⟩ := P2_bounds hn20
  have hm_gt_L : L05 n < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hm_gt)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_trans (by linarith only [hL100]) hm_gt_L
    exact_mod_cast this.le
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hCr0 : 0 ≤ C_r := by linarith only [hCr]
  have hL1_top : (1 : ℝ) ≤ L05 n := by linarith only [hL100]
  have hCrL_le_2n : C_r * L05 n ≤ (2 : ℝ) ^ n := by
    have hL2 : (1 : ℝ) ≤ (L05 n) ^ 2 := one_le_pow₀ hL1_top
    have h1 : C_r * L05 n * 1 ≤ C_r * L05 n * (L05 n) ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
    have h2 : C_r * L05 n * (L05 n) ^ 2 = C_r * (L05 n) ^ 3 := by ring
    linarith only [hCr3, h1, h2, show 0 ≤ C_r * (L05 n) ^ 3 by positivity]
  have hL_le_2n : L05 n ≤ (2 : ℝ) ^ n := by
    have : L05 n ≤ C_r * L05 n := by nlinarith only [hCr, hLpos]
    linarith only [this, hCrL_le_2n]
  have hmN : m ≤ N05 n := by
    have h2 := mul_le_mul_of_nonneg_right hCrL_le_2n (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
    have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ (10 * n) ≤ (N05 n : ℝ) := by
      unfold N05; push_cast; rw [← pow_add]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact_mod_cast (by linarith only [hm_le, h2, hpow,
      show C_r * (2 : ℝ) ^ (10 * n) * L05 n = C_r * L05 n * (2 : ℝ) ^ (10 * n) by ring] : (m : ℝ) ≤ (N05 n : ℝ))
  set T := 8 * (N05 n : ℝ) / L05 n
  have hT20 : 20 ≤ T := by
    dsimp only [T]; rw [le_div_iff₀ hLpos]
    have h1 : 20 * L05 n ≤ (2 : ℝ) ^ (n + 5) := by
      rw [pow_add]; norm_num; linarith only [hL_le_2n, show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    have h2 : (2 : ℝ) ^ (n + 5) ≤ (N05 n : ℝ) := by
      unfold N05; push_cast; exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    linarith only [h1, h2, hNpos]
  have hTpos : 0 < T := by linarith only [hT20]
  obtain ⟨_, _, hWbd⟩ := weight_bound Z hRH
  have hW := (hWbd T hT20).1
  let w_hi : ℕ → ℝ := fun p => (1 : ℝ) / (Real.sqrt (p : ℝ) * Real.log ((N05 n : ℝ) / (p : ℝ)))
  have hw_hi : ∀ p ∈ pBand n, 0 ≤ w_hi p ∧ w_hi p ≤ (2 / L05 n) / Real.sqrt (p : ℝ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hp2 : (p : ℝ) ^ 2 ≤ (N05 n : ℝ) := by exact_mod_cast ((Nat.pow_le_pow_left hp_le 2).trans hP2_sq.le)
    have hlog_ge : (1 / 2 : ℝ) * L05 n ≤ Real.log ((N05 n : ℝ) / (p : ℝ)) := by
      rw [Real.log_div hNpos.ne' hp_pos.ne']
      have h := Real.log_le_log (by positivity) hp2
      rw [Real.log_pow] at h; push_cast at h; unfold L05; linarith only [h]
    have hlog_pos : 0 < Real.log ((N05 n : ℝ) / (p : ℝ)) := by linarith only [hlog_ge, hLpos]
    refine ⟨by dsimp only [w_hi]; positivity, ?_⟩
    dsimp only [w_hi]
    have h1 : 1 / (Real.sqrt (p : ℝ) * Real.log ((N05 n : ℝ) / (p : ℝ))) ≤
        1 / (Real.sqrt (p : ℝ) * ((1 / 2 : ℝ) * L05 n)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (Real.sqrt_nonneg _))
    exact h1.trans_eq (by field_simp [(Real.sqrt_pos.mpr hp_pos).ne', hLpos.ne'])
  let SpecHi : ℕ → ℝ := fun x =>
    ∑ p ∈ pBand n, w_hi p *
      (∫ u in (Real.log ((N05 n + x - m : ℕ) : ℝ) + (-1 / T) - Real.log (p : ℝ))..
              (Real.log ((N05 n + x : ℕ) : ℝ) - (-1 / T) - Real.log (p : ℝ)), spectrum Z T u)
  have hsur_pt : ∀ x ∈ Icc m (N05 n),
      max 0 ((((Ioc (x - m) x).filter (fun i => uBool (semiSet n) i = true)).card : ℝ) - μQ_hi n * (m : ℝ)) ≤
      5 * Real.sqrt (m : ℝ) + Real.sqrt (2 * (N05 n : ℝ)) * |SpecHi x| := by
    intro x hx
    rw [card_filter_uBool, semiSet_inter_card_eq hn20 (mem_Icc.mp hx).1 (mem_Icc.mp hx).2]
    have hx1 : m ≤ x := (mem_Icc.mp hx).1
    have hx2 : x ≤ N05 n := (mem_Icc.mp hx).2
    set Nx := ((N05 n + x : ℕ) : ℝ)
    set Nxm := ((N05 n + x - m : ℕ) : ℝ)
    have hNx_lo : (N05 n : ℝ) ≤ Nx := by dsimp only [Nx]; exact_mod_cast (by omega : N05 n ≤ N05 n + x)
    have hNx_hi : Nx ≤ 2 * (N05 n : ℝ) := by
      dsimp only [Nx]
      calc ((N05 n + x : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := by exact_mod_cast (by omega : N05 n + x ≤ 2 * N05 n)
        _ = 2 * (N05 n : ℝ) := by push_cast; rfl
    have hNxm_lo : (N05 n : ℝ) ≤ Nxm := by dsimp only [Nxm]; exact_mod_cast (by omega : N05 n ≤ N05 n + x - m)
    have hdiff : Nx - Nxm = (m : ℝ) := by
      have : N05 n + x - m + m = N05 n + x := by omega
      have hR : Nxm + (m : ℝ) = Nx := by dsimp only [Nxm, Nx]; exact_mod_cast this
      linarith only [hR]
    have hNx_pos : 0 < Nx := lt_of_lt_of_le hNpos hNx_lo
    have hNxm_pos : 0 < Nxm := lt_of_lt_of_le hNpos hNxm_lo
    have hNxm_le : Nxm ≤ Nx := by linarith only [hdiff, hm_posR]
    have hlog_ratio_hi : Real.log Nx - Real.log Nxm ≤ (m : ℝ) / (N05 n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hNx_pos hNxm_pos)
      rw [Real.log_div hNx_pos.ne' hNxm_pos.ne', div_sub_one hNxm_pos.ne', hdiff] at h
      exact h.trans (div_le_div_of_nonneg_left hm_posR.le hNpos hNxm_lo)
    have hper_p : ∀ p ∈ pBand n,
        (((Ioc ⌊Nxm / (p : ℝ)⌋₊ ⌊Nx / (p : ℝ)⌋₊).filter Nat.Prime).card : ℝ) ≤
        (2 * (Real.sqrt Nx * Real.exp (1 / T) - Real.sqrt Nxm) * Real.sqrt Nx) *
            ((1 : ℝ) / ((p : ℝ) * Real.log ((N05 n : ℝ) / (p : ℝ)))) +
          Real.sqrt Nx * (w_hi p * (2 * ((Real.log Nx - Real.log Nxm + 2 / T) / ((1 / 4 : ℝ) * L05 n)))) -
          Real.sqrt Nx * (w_hi p * ∫ u in (Real.log Nxm + (-1 / T) - Real.log (p : ℝ))..(Real.log Nx - (-1 / T) - Real.log (p : ℝ)), spectrum Z T u) := by
      intro p hp
      have hp_pr : p.Prime := (mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hp_leR : (p : ℝ) ≤ (P2 n : ℝ) := by exact_mod_cast hp_le
      set ap := Nxm / (p : ℝ)
      set bp := Nx / (p : ℝ)
      have hap_ge : (2 : ℝ) ^ (10 * n) ≤ ap := by
        have h1 : (N05 n : ℝ) / (P2 n : ℝ) ≤ ap := div_le_div₀ hNxm_pos.le hNxm_lo hp_pos hp_leR
        have h2 : (2 : ℝ) ^ (10 * n) ≤ (N05 n : ℝ) / (P2 n : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by have := (P2_bounds hn20).1; omega : 0 < P2 n))]
          have hL1 : (1 : ℝ) ≤ (L05 n) ^ 3 := one_le_pow₀ (by linarith only [hL100])
          have hP2_leN : (P2 n : ℝ) ≤ (2 : ℝ) ^ (10 * n) := hP2_hi.trans (div_le_self (by positivity) hL1)
          have hpow : (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (10 * n) = (N05 n : ℝ) := by
            unfold N05; push_cast; rw [← pow_add]; congr 1; omega
          exact (mul_le_mul_of_nonneg_left hP2_leN (by positivity)).trans_eq hpow
        exact h2.trans h1
      have hap1 : 1 ≤ ap := (one_le_pow₀ (by norm_num)).trans hap_ge
      have hlogap_ge : (1 / 2 : ℝ) * L05 n ≤ Real.log ap := by
        have h1 := Real.log_le_log (by positivity) hap_ge
        rw [Real.log_pow] at h1
        have h10n : ((10 * n : ℕ) : ℝ) * Real.log 2 = (1 / 2 : ℝ) * L05 n := by rw [L05_eq]; push_cast; ring
        push_cast at h1 h10n; linarith only [h1, h10n]
      have hlog_ap : Real.log ap = Real.log Nxm - Real.log (p : ℝ) := Real.log_div hNxm_pos.ne' hp_pos.ne'
      have hlog_bp : Real.log bp = Real.log Nx - Real.log (p : ℝ) := Real.log_div hNx_pos.ne' hp_pos.ne'
      have hα_p : 2 / T ≤ Real.log ap - 1 / T := by
        have h3T : 3 / T ≤ 1 := by rw [div_le_one hTpos]; linarith only [hT20]
        have hL1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * L05 n := by linarith only [hL100]
        linarith only [h3T, hL1, hlogap_ge, show 3 / T = 2 / T + 1 / T by ring]
      have hexp := integrated_explicit_upper Z hRH hTpos hW hap1 (div_le_div_of_nonneg_right hNxm_le hp_pos.le) hα_p
      have hα_eq : Real.log ap - 1 / T = Real.log Nxm + (-1 / T) - Real.log (p : ℝ) := by rw [hlog_ap]; ring
      have hβ_eq : Real.log bp + 1 / T = Real.log Nx - (-1 / T) - Real.log (p : ℝ) := by rw [hlog_bp]; ring
      rw [hα_eq, hβ_eq] at hexp
      have hlog_quot_pos : 0 < Real.log ((N05 n : ℝ) / (p : ℝ)) := by
        apply Real.log_pos; rw [one_lt_div hp_pos]
        have : p ^ 2 ≤ (P2 n) ^ 2 := Nat.pow_le_pow_left hp_le 2
        have hp1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) _
        exact_mod_cast (lt_of_le_of_lt (hp1.trans this) hP2_sq)
      have hcnt_le : (((Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter Nat.Prime).card : ℝ) ≤
          Real.sqrt Nx * w_hi p * ∑ q ∈ Ioc ⌊ap⌋₊ ⌊bp⌋₊, Λ q / Real.sqrt (q : ℝ) := by
        have hsub := sum_le_sum_of_subset_of_nonneg (f := fun q => Λ q / Real.sqrt (q : ℝ))
          (filter_subset Nat.Prime (Ioc ⌊ap⌋₊ ⌊bp⌋₊))
          fun q _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
        have hpt_q : ∀ q ∈ (Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter Nat.Prime,
            (1 : ℝ) ≤ Real.sqrt Nx * w_hi p * (Λ q / Real.sqrt (q : ℝ)) := by
          intro q hq
          have hq_pr : q.Prime := (mem_filter.mp hq).2
          have hq_gt : ap < (q : ℝ) := (Nat.floor_lt (by linarith only [hap1])).mp (mem_Ioc.mp (mem_filter.mp hq).1).1
          have hq_le : (q : ℝ) ≤ bp := (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hq).1).2
          have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (by linarith only [hap1]) hq_gt
          rw [ArithmeticFunction.vonMangoldt_apply_prime hq_pr]
          have hlog_q : Real.log ((N05 n : ℝ) / (p : ℝ)) ≤ Real.log (q : ℝ) :=
            Real.log_le_log (by positivity) ((div_le_div_of_nonneg_right hNxm_lo hp_pos.le).trans hq_gt.le)
          have hsq_q : Real.sqrt (q : ℝ) ≤ Real.sqrt Nx / Real.sqrt (p : ℝ) := by
            rw [← Real.sqrt_div hNx_pos.le]; exact Real.sqrt_le_sqrt hq_le
          have hdiv1 : 1 ≤ Real.sqrt Nx / (Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ)) := by
            rw [one_le_div (by positivity), mul_comm]; exact (le_div_iff₀ (Real.sqrt_pos.mpr hp_pos)).mp hsq_q
          have hdiv2 : 1 ≤ Real.log (q : ℝ) / Real.log ((N05 n : ℝ) / (p : ℝ)) :=
            (one_le_div hlog_quot_pos).mpr hlog_q
          have heq : Real.sqrt Nx * w_hi p * (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) =
              (Real.sqrt Nx / (Real.sqrt (p : ℝ) * Real.sqrt (q : ℝ))) *
                (Real.log (q : ℝ) / Real.log ((N05 n : ℝ) / (p : ℝ))) := by
            dsimp only [w_hi]; field_simp [(Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne', hlog_quot_pos.ne']
          rw [heq]; exact one_le_mul_of_one_le_of_one_le hdiv1 hdiv2
        have h1 : (((Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter Nat.Prime).card : ℝ) ≤
            Real.sqrt Nx * w_hi p * ∑ q ∈ (Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter Nat.Prime, Λ q / Real.sqrt (q : ℝ) := by
          rw [mul_sum, ← mul_one (((Ioc ⌊ap⌋₊ ⌊bp⌋₊).filter Nat.Prime).card : ℝ), ← nsmul_eq_mul, ← sum_const]
          exact sum_le_sum hpt_q
        exact h1.trans (mul_le_mul_of_nonneg_left hsub (mul_nonneg (Real.sqrt_nonneg _) (hw_hi p hp).1))
      have hfac_nn : 0 ≤ Real.sqrt Nx * w_hi p := mul_nonneg (Real.sqrt_nonneg _) (hw_hi p hp).1
      have hmul := mul_le_mul_of_nonneg_left hexp hfac_nn
      have hmain_eq : Real.sqrt Nx * w_hi p * (2 * (Real.sqrt bp * Real.exp (1 / T) - Real.sqrt ap)) =
          (2 * (Real.sqrt Nx * Real.exp (1 / T) - Real.sqrt Nxm) * Real.sqrt Nx) *
            ((1 : ℝ) / ((p : ℝ) * Real.log ((N05 n : ℝ) / (p : ℝ)))) := by
        dsimp only [w_hi, ap, bp]; rw [Real.sqrt_div hNx_pos.le, Real.sqrt_div hNxm_pos.le]
        field_simp [(Real.sqrt_pos.mpr hp_pos).ne', hp_pos.ne', hlog_quot_pos.ne']
        rw [show Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) from Real.sq_sqrt hp_pos.le]
      have htriv_p : (Real.log bp - Real.log ap + 2 / T) / (Real.log ap - 1 / T) ≤
          (Real.log Nx - Real.log Nxm + 2 / T) / ((1 / 4 : ℝ) * L05 n) := by
        rw [hlog_bp, hlog_ap, show Real.log Nx - Real.log (p : ℝ) - (Real.log Nxm - Real.log (p : ℝ)) =
            Real.log Nx - Real.log Nxm by ring]
        have hden : (1 / 4 : ℝ) * L05 n ≤ Real.log Nxm - Real.log (p : ℝ) - 1 / T := by
          have h1T : 1 / T ≤ 1 := by rw [div_le_one hTpos]; linarith only [hT20]
          have hL4 : 4 ≤ L05 n := by linarith only [hL100]
          linarith only [hlogap_ge, hlog_ap, h1T, hL4]
        exact div_le_div_of_nonneg_left (by linarith only [Real.log_le_log hNxm_pos hNxm_le, show (0 : ℝ) < 2 / T by positivity])
          (by positivity) hden
      have htriv_mul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htriv_p (by norm_num : (0 : ℝ) ≤ 2)) hfac_nn
      rw [mul_sub, mul_add, hmain_eq] at hmul
      simp_rw [mul_assoc (Real.sqrt Nx) (w_hi p)] at hmul htriv_mul hcnt_le
      rw [hα_eq] at htriv_mul
      linarith only [hcnt_le, hmul, htriv_mul]
    have hsum_all := sum_le_sum hper_p
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum_all
    -- Bound deterministic terms `main - μQ_hi * m + triv ≤ 5 * √m`
    have hmain_gap : 2 * (Real.sqrt Nx * Real.exp (1 / T) - Real.sqrt Nxm) * Real.sqrt Nx ≤
        (m : ℝ) + (m : ℝ) ^ 2 / (N05 n : ℝ) + L05 n := by
      have hexp_le : Real.exp (1 / T) ≤ 1 + 2 / T := by
        have h1 : 1 - 1 / T ≤ Real.exp (-1 / T) := by
          linarith only [Real.add_one_le_exp (-1 / T), show -1 / T = -(1 / T) by ring]
        have hmul : Real.exp (1 / T) * Real.exp (-1 / T) = 1 := by
          rw [← Real.exp_add, show 1 / T + -1 / T = 0 by ring, Real.exp_zero]
        have h1T : 1 / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith only [hT20]
        have hprod : (1 + 2 / T) * (1 - 1 / T) = 1 + (1 / T) * (1 - 2 / T) := by ring
        have hge1 : 1 ≤ (1 + 2 / T) * Real.exp (-1 / T) := by
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + 2 / T)
          have h3 : 0 ≤ (1 / T) * (1 - 2 / T) := mul_nonneg (by positivity) (by linarith only [h1T, show 2 / T = 2 * (1 / T) by ring])
          linarith only [h2, hprod, h3]
        nlinarith only [hge1, hmul, Real.exp_pos (-1 / T)]
      have hsq_term : 2 * (Real.sqrt Nx - Real.sqrt Nxm) * Real.sqrt Nx ≤ (m : ℝ) + (m : ℝ) ^ 2 / (N05 n : ℝ) := by
        have hprod : (Real.sqrt Nx - Real.sqrt Nxm) * (Real.sqrt Nx + Real.sqrt Nxm) = (m : ℝ) := by
          nlinarith only [Real.sq_sqrt hNx_pos.le, Real.sq_sqrt hNxm_pos.le, hdiff]
        have hdiff_le : Real.sqrt Nx - Real.sqrt Nxm ≤ (m : ℝ) / (2 * Real.sqrt Nxm) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 2 * Real.sqrt Nxm ≤ Real.sqrt Nx + Real.sqrt Nxm := by linarith only [Real.sqrt_le_sqrt hNxm_le]
          have hnn : 0 ≤ Real.sqrt Nx - Real.sqrt Nxm := sub_nonneg.mpr (Real.sqrt_le_sqrt hNxm_le)
          nlinarith only [hprod, h1, hnn]
        have h2diff : 2 * (Real.sqrt Nx - Real.sqrt Nxm) * Real.sqrt Nx = (m : ℝ) + (Real.sqrt Nx - Real.sqrt Nxm) ^ 2 := by
          nlinarith only [hprod]
        have hsq_le : (Real.sqrt Nx - Real.sqrt Nxm) ^ 2 ≤ (m : ℝ) ^ 2 / (N05 n : ℝ) := by
          have h1 := pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt hNxm_le)) hdiff_le 2
          rw [div_pow, mul_pow, Real.sq_sqrt hNxm_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
          have h2 : (m : ℝ) ^ 2 / (4 * Nxm) ≤ (m : ℝ) ^ 2 / (N05 n : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hNpos (by linarith only [hNxm_lo, hNpos])
          exact h1.trans h2
        linarith only [h2diff, hsq_le]
      have hT_term : 4 * Nx / T ≤ L05 n := by
        dsimp only [T]
        have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNx_hi (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : 0 ≤ 8 * (N05 n : ℝ) / L05 n)
        have heq : 4 * (2 * (N05 n : ℝ)) / (8 * (N05 n : ℝ) / L05 n) = L05 n := by field_simp [hNpos.ne', hLpos.ne']; norm_num
        linarith only [h1, heq]
      have h1 : 2 * (Real.sqrt Nx * (1 + 2 / T) - Real.sqrt Nxm) * Real.sqrt Nx =
          2 * (Real.sqrt Nx - Real.sqrt Nxm) * Real.sqrt Nx + 4 * Nx / T := by
        rw [show 2 * (Real.sqrt Nx * (1 + 2 / T) - Real.sqrt Nxm) * Real.sqrt Nx =
            2 * (Real.sqrt Nx - Real.sqrt Nxm) * Real.sqrt Nx + 4 * (Real.sqrt Nx) ^ 2 / T by ring,
          Real.sq_sqrt hNx_pos.le]
      have h2 : Real.sqrt Nx * Real.exp (1 / T) - Real.sqrt Nxm ≤ Real.sqrt Nx * (1 + 2 / T) - Real.sqrt Nxm := by
        have := mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg Nx); linarith only [this]
      nlinarith only [h1, h2, hsq_term, hT_term, Real.sqrt_nonneg Nx]
    have hμ_nn : 0 ≤ μQ_hi n := sum_nonneg fun p hp => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
      have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have h1 : (1 : ℝ) < (N05 n : ℝ) / (p : ℝ) := by
        rw [one_lt_div hp_pos]
        have : p ^ 2 ≤ (P2 n) ^ 2 := Nat.pow_le_pow_left hp_le 2
        have hp1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) _
        exact_mod_cast (lt_of_le_of_lt (hp1.trans this) hP2_sq)
      exact div_nonneg zero_le_one (mul_nonneg hp_pos.le (Real.log_pos h1).le)
    have hdet_m2 : ((m : ℝ) ^ 2 / (N05 n : ℝ) + L05 n) * μQ_hi n ≤ 4 * Real.sqrt (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hμhi (by positivity : 0 ≤ (m : ℝ) ^ 2 / (N05 n : ℝ) + L05 n)
      have hL2 : L05 n * (2 / L05 n) = 2 := by field_simp [hLpos.ne']
      have hrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hm1
      have hm2_le : (m : ℝ) ^ 2 / (N05 n : ℝ) * (2 / L05 n) ≤ 2 * Real.sqrt (m : ℝ) := by
        have hsq : ((m : ℝ) ^ 2 / ((N05 n : ℝ) * L05 n)) ^ 2 ≤ (Real.sqrt (m : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hm_posR.le, div_le_iff₀ (by positivity)]
          have h3 : (m : ℝ) ^ 3 ≤ (N05 n : ℝ) ^ 2 * (L05 n) ^ 2 := by
            have h1' : (m : ℝ) ^ 3 ≤ (C_r * (2 : ℝ) ^ (10 * n) * L05 n) ^ 3 := pow_le_pow_left₀ hm_posR.le hm_le 3
            have h2' : (C_r * (2 : ℝ) ^ (10 * n) * L05 n) ^ 3 = (C_r ^ 3 * L05 n) * (2 : ℝ) ^ (30 * n) * (L05 n) ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul, show 10 * n * 3 = 30 * n by omega]; ring
            have h3' : C_r ^ 3 * L05 n ≤ (2 : ℝ) ^ (10 * n) := by
              have hCr2n : C_r ≤ (2 : ℝ) ^ n := by
                have : C_r ≤ C_r * L05 n := by nlinarith only [hCr0, hL1_top]
                linarith only [this, hCrL_le_2n]
              have hC3 : C_r ^ 3 ≤ (2 : ℝ) ^ (3 * n) := by
                have := pow_le_pow_left₀ (by linarith only [hCr]) hCr2n 3
                rwa [← pow_mul, show n * 3 = 3 * n by omega] at this
              have hm' := mul_le_mul hC3 hL_le_2n hLpos.le (by positivity)
              rw [← pow_add, show 3 * n + n = 4 * n by omega] at hm'
              have h410 : (2 : ℝ) ^ (4 * n) ≤ (2 : ℝ) ^ (10 * n) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              linarith only [hm', h410]
            have h4' : (C_r ^ 3 * L05 n) * (2 : ℝ) ^ (30 * n) ≤ (N05 n : ℝ) ^ 2 := by
              have hm' := mul_le_mul_of_nonneg_right h3' (show (0 : ℝ) ≤ (2 : ℝ) ^ (30 * n) by positivity)
              have hpow : (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (30 * n) = (N05 n : ℝ) ^ 2 := by
                unfold N05; push_cast; rw [← pow_add, ← pow_mul]; congr 1; omega
              linarith only [hm', hpow]
            have h5' := mul_le_mul_of_nonneg_right h4' (sq_nonneg (L05 n))
            linarith only [h1', h2', h5']
          have h4 := mul_le_mul_of_nonneg_left h3 hm_posR.le
          have heq : (m : ℝ) * ((N05 n : ℝ) ^ 2 * (L05 n) ^ 2) = (m : ℝ) * ((N05 n : ℝ) * L05 n) ^ 2 := by ring
          linarith only [h4, heq, show ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) * (m : ℝ) ^ 3 by ring]
        have hrt : (m : ℝ) ^ 2 / ((N05 n : ℝ) * L05 n) ≤ Real.sqrt (m : ℝ) := by
          nlinarith only [hsq, Real.sqrt_nonneg (m : ℝ), show 0 ≤ (m : ℝ) ^ 2 / ((N05 n : ℝ) * L05 n) by positivity]
        linarith only [hrt, show (m : ℝ) ^ 2 / (N05 n : ℝ) * (2 / L05 n) = 2 * ((m : ℝ) ^ 2 / ((N05 n : ℝ) * L05 n)) by ring]
      linarith only [h1, hL2, hrt1, hm2_le, show ((m : ℝ) ^ 2 / (N05 n : ℝ) + L05 n) * (2 / L05 n) =
          (m : ℝ) ^ 2 / (N05 n : ℝ) * (2 / L05 n) + L05 n * (2 / L05 n) by ring]
    have htriv_bd : Real.sqrt Nx * (∑ p ∈ pBand n, w_hi p * (2 * ((Real.log Nx - Real.log Nxm + 2 / T) / ((1 / 4 : ℝ) * L05 n)))) ≤
        Real.sqrt (m : ℝ) := by
      rw [← sum_mul]
      have hw_sum : (∑ p ∈ pBand n, w_hi p) ≤ (2 / L05 n) * (2 : ℝ) ^ (5 * n) := by
        have hsqrt_P2 : Real.sqrt (P2 n : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
          have hsq : (Real.sqrt (P2 n : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (5 * n)) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, show 5 * n * 2 = 10 * n by omega]
            have hL1 : (1 : ℝ) ≤ (L05 n) ^ 3 := one_le_pow₀ (by linarith only [hL100])
            exact hP2_hi.trans (div_le_self (by positivity) hL1)
          nlinarith only [hsq, Real.sqrt_nonneg (P2 n : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ (5 * n) by positivity]
        have hpt : ∀ p ∈ pBand n, w_hi p ≤ (2 / L05 n) * Real.sqrt (P2 n : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
          intro p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
          have hp_le : (p : ℝ) ≤ (P2 n : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
          have h2 : (1 : ℝ) / Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
            rw [mul_one_div, div_eq_div_iff (Real.sqrt_pos.mpr hp_pos).ne' hp_pos.ne', one_mul, Real.mul_self_sqrt hp_pos.le]
          have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp_le) (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ)))
            (by positivity : 0 ≤ 2 / L05 n)
          rw [← h2, ← mul_assoc] at h3
          linarith only [(hw_hi p hp).2, h3, show (2 / L05 n) / Real.sqrt (p : ℝ) = (2 / L05 n) * (1 / Real.sqrt (p : ℝ)) by ring]
        calc
          _ ≤ (2 / L05 n) * Real.sqrt (P2 n : ℝ) * ∑ p ∈ pBand n, (1 : ℝ) / (p : ℝ) := by rw [mul_sum]; exact sum_le_sum hpt
          _ ≤ (2 / L05 n) * Real.sqrt (P2 n : ℝ) * 1 := mul_le_mul_of_nonneg_left hSum_hi (by positivity)
          _ ≤ (2 / L05 n) * (2 : ℝ) ^ (5 * n) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hsqrt_P2 (by positivity)
      have hsqrt_Nx : Real.sqrt Nx ≤ 2 * (2 : ℝ) ^ (10 * n) := by
        have hsq : (Real.sqrt Nx) ^ 2 ≤ (2 * (2 : ℝ) ^ (10 * n)) ^ 2 := by
          rw [Real.sq_sqrt hNx_pos.le, mul_pow, ← pow_mul, show 10 * n * 2 = 20 * n by omega]
          unfold N05 at hNx_hi; push_cast at hNx_hi; linarith only [hNx_hi, show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * n) by positivity]
        nlinarith only [hsq, Real.sqrt_nonneg Nx, show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity]
      have h2T : 2 / T ≤ (m : ℝ) / (N05 n : ℝ) := by
        dsimp only [T]
        have heq : 2 / (8 * (N05 n : ℝ) / L05 n) = (L05 n / 4) / (N05 n : ℝ) := by field_simp [hNpos.ne', hLpos.ne']; ring
        rw [heq]; exact div_le_div_of_nonneg_right (by linarith only [hm_gt_L, hLpos]) hNpos.le
      have htriv_fac : 2 * ((Real.log Nx - Real.log Nxm + 2 / T) / ((1 / 4 : ℝ) * L05 n)) ≤
          16 * (m : ℝ) / (L05 n * (N05 n : ℝ)) := by
        have h1 : Real.log Nx - Real.log Nxm + 2 / T ≤ 2 * (m : ℝ) / (N05 n : ℝ) := by
          linarith only [hlog_ratio_hi, h2T, show 2 * (m : ℝ) / (N05 n : ℝ) = (m : ℝ) / (N05 n : ℝ) + (m : ℝ) / (N05 n : ℝ) by ring]
        have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (show 0 ≤ (1 / 4 : ℝ) * L05 n by positivity)) (by norm_num : (0 : ℝ) ≤ 2)
        exact h2.trans_eq (by field_simp [hLpos.ne', hNpos.ne']; ring)
      have hprod := mul_le_mul hsqrt_Nx (mul_le_mul hw_sum htriv_fac
        (mul_nonneg (by norm_num) (div_nonneg (by linarith only [Real.log_le_log hNxm_pos hNxm_le, show (0 : ℝ) < 2 / T by positivity]) (by positivity))) (by positivity))
        (mul_nonneg (sum_nonneg fun p hp => (hw_hi p hp).1)
          (mul_nonneg (by norm_num) (div_nonneg (by linarith only [Real.log_le_log hNxm_pos hNxm_le, show (0 : ℝ) < 2 / T by positivity]) (by positivity)))) (by positivity)
      have hsimp : (2 * (2 : ℝ) ^ (10 * n)) * (((2 / L05 n) * (2 : ℝ) ^ (5 * n)) * (16 * (m : ℝ) / (L05 n * (N05 n : ℝ)))) =
          64 * (m : ℝ) / ((2 : ℝ) ^ (5 * n) * (L05 n) ^ 2) := by
        have hN_eq : (N05 n : ℝ) = (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (5 * n) := by
          unfold N05; push_cast; rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hN_eq]; field_simp [hLpos.ne', show (2 : ℝ) ^ (10 * n) ≠ 0 by positivity, show (2 : ℝ) ^ (5 * n) ≠ 0 by positivity]; ring
      rw [hsimp] at hprod
      have hle_1 : 64 * (m : ℝ) / ((2 : ℝ) ^ (5 * n) * (L05 n) ^ 2) ≤ Real.sqrt (m : ℝ) := by
        have hsq : (64 * (m : ℝ) / ((2 : ℝ) ^ (5 * n) * (L05 n) ^ 2)) ^ 2 ≤ (Real.sqrt (m : ℝ)) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, ← pow_mul, show 5 * n * 2 = 10 * n by omega, Real.sq_sqrt hm_posR.le]
          rw [div_le_iff₀ (by positivity)]
          have h4096 : 4096 * C_r ≤ (L05 n) ^ 3 := by
            have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
            have hLsq : 100 * (n : ℝ) ^ 2 ≤ (L05 n) ^ 2 := by nlinarith only [hLlo, hnR]
            nlinarith only [hnCr, hLlo, hLsq, hnR]
          have hm_bd : 4096 * (m : ℝ) ≤ (2 : ℝ) ^ (10 * n) * (L05 n) ^ 4 := by
            have h1 := mul_le_mul_of_nonneg_right h4096 (by positivity : 0 ≤ (2 : ℝ) ^ (10 * n) * L05 n)
            have h2 := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 4096)
            linarith only [h1, h2, show (L05 n) ^ 3 * ((2 : ℝ) ^ (10 * n) * L05 n) = (2 : ℝ) ^ (10 * n) * (L05 n) ^ 4 by ring]
          have h3 := mul_le_mul_of_nonneg_left hm_bd hm_posR.le
          linarith only [h3, show (m : ℝ) * (4096 * (m : ℝ)) = 64 ^ 2 * (m : ℝ) ^ 2 by ring,
            show (m : ℝ) * ((2 : ℝ) ^ (10 * n) * (L05 n) ^ 4) = (m : ℝ) * ((2 : ℝ) ^ (10 * n) * ((L05 n) ^ 2) ^ 2) by ring]
        nlinarith only [hsq, Real.sqrt_nonneg (m : ℝ), show 0 ≤ 64 * (m : ℝ) / ((2 : ℝ) ^ (5 * n) * (L05 n) ^ 2) by positivity]
      exact hprod.trans hle_1
    have hspec_abs : -(Real.sqrt Nx * SpecHi x) ≤ Real.sqrt (2 * (N05 n : ℝ)) * |SpecHi x| := by
      have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (SpecHi x)) (Real.sqrt_nonneg Nx)
      have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hNx_hi) (abs_nonneg (SpecHi x))
      linarith only [h1, h2]
    apply max_le
    · positivity
    · have hmul_main := mul_le_mul_of_nonneg_right hmain_gap hμ_nn
      dsimp only [SpecHi] at hsum_all hspec_abs ⊢
      rw [add_mul, add_mul, mul_comm (m : ℝ)] at hmul_main
      unfold μQ_hi at hmul_main hdet_m2 ⊢
      linarith only [hsum_all, hmul_main, hdet_m2, htriv_bd, hspec_abs]
  -- Square `hsur_pt` and sum over `x ∈ Icc m (N05 n)`
  have hsq_sum : errSur (uBool (semiSet n)) (μQ_hi n) (N05 n) m ≤
      50 * (m : ℝ) * (N05 n : ℝ) + 4 * (N05 n : ℝ) * (∑ x ∈ Icc m (N05 n), (SpecHi x) ^ 2) := by
    unfold errSur
    have hpt_sq : ∀ x ∈ Icc m (N05 n),
        (max 0 ((((Ioc (x - m) x).filter (fun i => uBool (semiSet n) i = true)).card : ℝ) - μQ_hi n * (m : ℝ))) ^ 2 ≤
        50 * (m : ℝ) + 4 * (N05 n : ℝ) * (SpecHi x) ^ 2 := by
      intro x hx
      have h1 := pow_le_pow_left₀ (le_max_left _ _) (hsur_pt x hx) 2
      set A := 5 * Real.sqrt (m : ℝ)
      set B := Real.sqrt (2 * (N05 n : ℝ)) * |SpecHi x|
      have h2 : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith only [sq_nonneg (A - B)]
      have hA : 2 * A ^ 2 = 50 * (m : ℝ) := by dsimp only [A]; rw [mul_pow, Real.sq_sqrt hm_posR.le]; ring
      have hB : 2 * B ^ 2 = 4 * (N05 n : ℝ) * (SpecHi x) ^ 2 := by
        dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
      linarith only [h1, h2, hA, hB]
    have hcardN : ((Icc m (N05 n)).card : ℝ) ≤ (N05 n : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc m (N05 n)).card ≤ N05 n)
    calc
      _ ≤ ∑ x ∈ Icc m (N05 n), (50 * (m : ℝ) + 4 * (N05 n : ℝ) * (SpecHi x) ^ 2) := sum_le_sum hpt_sq
      _ = ((Icc m (N05 n)).card : ℝ) * (50 * (m : ℝ)) + 4 * (N05 n : ℝ) * (∑ x ∈ Icc m (N05 n), (SpecHi x) ^ 2) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      _ ≤ 50 * (m : ℝ) * (N05 n : ℝ) + _ := by
          have := mul_le_mul_of_nonneg_right hcardN (by positivity : 0 ≤ 50 * (m : ℝ))
          linarith only [this]
  have hsp_le : (∑ x ∈ Icc m (N05 n), (SpecHi x) ^ 2) ≤ 512 * C_spec * (m : ℝ) :=
    semiSet_band_spec_l2 Z hCspec hSpec hn100 hnCr hSum_hi hm1 hmN hm_gt_L hm_le rfl hT20 hw_hi
      (by rw [neg_div, abs_neg, abs_of_pos (by positivity)])
      (fun x hx => by
        have h1 : Real.log ((N05 n + x - m : ℕ) : ℝ) ≤ Real.log ((N05 n + x : ℕ) : ℝ) :=
          Real.log_le_log (by have := (mem_Icc.mp hx).1; exact_mod_cast (by omega : 0 < N05 n + x - m))
            (by have := (mem_Icc.mp hx).1; exact_mod_cast (by omega : N05 n + x - m ≤ N05 n + x))
        linarith only [h1, show (0 : ℝ) < 1 / T by positivity, show -1 / T = -(1 / T) by ring])
  have h1 := hsq_sum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsp_le (show (0 : ℝ) ≤ 4 * (N05 n : ℝ) by positivity)))
  have hnn : 0 ≤ (m : ℝ) * (N05 n : ℝ) := by positivity
  linarith only [h1, hnn]

/-! ### 2. Combined All-Scale `errDef` / `errSur` & Flattened Semiprime Realization -/

/-- All-scale one-sided `errDef` and `errSur` bounds for `semiSet n` (`1 ≤ m ≤ C_r * 2^(10*n) * L05 n`). -/
theorem semiSet_errDef_errSur (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    (C_r : ℝ) (hCr : 1 ≤ C_r) :
    ∃ C_def C_sur : ℝ, 0 < C_def ∧ 0 < C_sur ∧ ∃ n_l2 : ℕ, 20 ≤ n_l2 ∧
    ∀ n : ℕ, n_l2 ≤ n →
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n →
        errDef (uBool (semiSet n)) (μQ_lo n) (N05 n) m ≤ C_def * (m : ℝ) * (N05 n : ℝ) ∧
        errSur (uBool (semiSet n)) (μQ_hi n) (N05 n) m ≤ C_sur * (m : ℝ) * (N05 n : ℝ) := by
  obtain ⟨C_spec, hCspec, hSpec⟩ := spectral_window_l2 Z hRH
  obtain ⟨C_pp, hCpp, n_pp, hn_pp, hpp_l2⟩ := semiSet_pp_l2 Z hRH C_r hCr
  obtain ⟨n_M, hn_M, hMertens⟩ := pBand_mertens Z hRH
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (10 ^ 6 * C_r) (by norm_num : (1 : ℝ) < 2)
  let n_l2 : ℕ := max (max (max n_M n_pp) (2 * n₁ + 100)) (⌈C_r⌉₊ + 100)
  refine ⟨64 + 4 * C_pp + 4096 * C_spec, 64 + 2048 * C_spec, by positivity, by positivity, n_l2,
    le_trans hn_pp (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), fun n hn m hm1 hm_le => ?_⟩
  have hnM : n_M ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hnpp : n_pp ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hn1_2 : 2 * n₁ ≤ n := le_trans (by omega : 2 * n₁ ≤ 2 * n₁ + 100) ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn100 : 100 ≤ n := le_trans (by omega : 100 ≤ 2 * n₁ + 100) ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hnCr : C_r ≤ (n : ℝ) := by
    have h1 : ⌈C_r⌉₊ ≤ n := le_trans (by omega : ⌈C_r⌉₊ ≤ ⌈C_r⌉₊ + 100) ((le_max_right _ _).trans hn)
    exact (Nat.le_ceil C_r).trans (by exact_mod_cast h1)
  have hn20 : 20 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hLlo := (L05_bounds hn10).1
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hL100 : (1000 : ℝ) ≤ L05 n := by linarith only [hLlo, hnR]
  have hLhi := (L05_bounds hn10).2
  have hNpos : (0 : ℝ) < (N05 n : ℝ) := by exact_mod_cast N05_pos n
  obtain ⟨_, hSum_hi, _, hμhi⟩ := hMertens n hnM
  by_cases hsmall : m ≤ ⌈L05 n⌉₊
  · -- Small `m ≤ ⌈L05 n⌉₊`: elementary `max * sum`
    have hm_le2L : (m : ℝ) ≤ 2 * L05 n := by
      have h1 : (m : ℝ) ≤ (⌈L05 n⌉₊ : ℝ) := by exact_mod_cast hsmall
      have h2 := Nat.ceil_lt_add_one hLpos.le
      have hL1 : 1 ≤ L05 n := by linarith only [hL100]
      linarith only [h1, h2, hL1]
    have hcardN : ((Icc m (N05 n)).card : ℝ) ≤ (N05 n : ℝ) := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc m (N05 n)).card ≤ N05 n)
    have hμlo_le : μQ_lo n ≤ 2 / L05 n := by
      refine le_trans (sum_le_sum fun p hp => ?_) hμhi
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
      have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hP2_sq := (P2_bounds hn20).2.2.2.2
      have hlog_pos : 0 < Real.log ((N05 n : ℝ) / (p : ℝ)) := by
        apply Real.log_pos; rw [one_lt_div hp_pos]
        have : p ^ 2 ≤ (P2 n) ^ 2 := Nat.pow_le_pow_left hp_le 2
        have hp1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) _
        exact_mod_cast (lt_of_le_of_lt (hp1.trans this) hP2_sq)
      exact one_div_le_one_div_of_le (mul_pos hp_pos hlog_pos)
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith only [hNpos]) hp_pos.le)) hp_pos.le)
    have hDef_sm : errDef (uBool (semiSet n)) (μQ_lo n) (N05 n) m ≤ 8 * (m : ℝ) * (N05 n : ℝ) := by
      unfold errDef
      have hpt : ∀ x ∈ Icc m (N05 n),
          (max 0 (μQ_lo n * (m : ℝ) - (((Ioc (x - m) x).filter (fun i => uBool (semiSet n) i = true)).card : ℝ))) ^ 2 ≤
          8 * (m : ℝ) := by
        intro x _
        have h1 : max 0 (μQ_lo n * (m : ℝ) - (((Ioc (x - m) x).filter (fun i => uBool (semiSet n) i = true)).card : ℝ)) ≤
            (2 / L05 n) * (m : ℝ) := by
          apply max_le (by positivity)
          have h2 := mul_le_mul_of_nonneg_right hμlo_le (Nat.cast_nonneg (α := ℝ) m)
          linarith only [h2, Nat.cast_nonneg (α := ℝ) ((Ioc (x - m) x).filter (fun i => uBool (semiSet n) i = true)).card]
        have hsq := pow_le_pow_left₀ (le_max_left _ _) h1 2
        have h2 : ((2 / L05 n) * (m : ℝ)) ^ 2 ≤ 8 * (m : ℝ) := by
          have heq : ((2 / L05 n) * (m : ℝ)) ^ 2 = (4 / (L05 n) ^ 2) * (m : ℝ) * (m : ℝ) := by ring
          rw [heq]
          have h3 := mul_le_mul_of_nonneg_left hm_le2L (by positivity : 0 ≤ (4 / (L05 n) ^ 2) * (m : ℝ))
          have h4 : (4 / (L05 n) ^ 2) * (m : ℝ) * (2 * L05 n) = (8 / L05 n) * (m : ℝ) := by field_simp [hLpos.ne']; ring
          have hL1 : 1 ≤ L05 n := by linarith only [hL100]
          have h5 : 8 / L05 n ≤ 8 := div_le_self (by norm_num) hL1
          have h6 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) m)
          linarith only [h3, h4, h6]
        exact hsq.trans h2
      calc
        _ ≤ ∑ _x ∈ Icc m (N05 n), 8 * (m : ℝ) := sum_le_sum hpt
        _ = ((Icc m (N05 n)).card : ℝ) * (8 * (m : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (N05 n : ℝ) * (8 * (m : ℝ)) := mul_le_mul_of_nonneg_right hcardN (by positivity)
        _ = 8 * (m : ℝ) * (N05 n : ℝ) := by ring
    have hSur_sm : errSur (uBool (semiSet n)) (μQ_hi n) (N05 n) m ≤ 12 * (m : ℝ) * (N05 n : ℝ) := by
      unfold errSur
      have hμ_nn : 0 ≤ μQ_hi n := sum_nonneg fun p hp => by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
        have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
        have hP2_sq := (P2_bounds hn20).2.2.2.2
        have h1 : (1 : ℝ) < (N05 n : ℝ) / (p : ℝ) := by
          rw [one_lt_div hp_pos]
          have : p ^ 2 ≤ (P2 n) ^ 2 := Nat.pow_le_pow_left hp_le 2
          have hp1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) _
          exact_mod_cast (lt_of_le_of_lt (hp1.trans this) hP2_sq)
        exact div_nonneg zero_le_one (mul_nonneg hp_pos.le (Real.log_pos h1).le)
      have hpt : ∀ x ∈ Icc m (N05 n),
          (max 0 ((((Ioc (x - m) x).filter (fun i => uBool (semiSet n) i = true)).card : ℝ) - μQ_hi n * (m : ℝ))) ^ 2 ≤
          (m : ℝ) * (((semiSet n ∩ Ioc (x - m) x).card : ℝ)) := by
        intro x _
        rw [card_filter_uBool]
        have hle_cnt : max 0 (((semiSet n ∩ Ioc (x - m) x).card : ℝ) - μQ_hi n * (m : ℝ)) ≤
            ((semiSet n ∩ Ioc (x - m) x).card : ℝ) :=
          max_le (Nat.cast_nonneg _) (by linarith only [mul_nonneg hμ_nn (Nat.cast_nonneg (α := ℝ) m)])
        have hcnt_le_m : ((semiSet n ∩ Ioc (x - m) x).card : ℝ) ≤ (m : ℝ) := by
          have : (semiSet n ∩ Ioc (x - m) x).card ≤ (Ioc (x - m) x).card := card_le_card inter_subset_right
          rw [Nat.card_Ioc] at this
          exact_mod_cast (this.trans (by omega : x - (x - m) ≤ m))
        have hsq := pow_le_pow_left₀ (le_max_left _ _) hle_cnt 2
        calc
          _ ≤ ((semiSet n ∩ Ioc (x - m) x).card : ℝ) ^ 2 := hsq
          _ = ((semiSet n ∩ Ioc (x - m) x).card : ℝ) * ((semiSet n ∩ Ioc (x - m) x).card : ℝ) := sq _
          _ ≤ (m : ℝ) * ((semiSet n ∩ Ioc (x - m) x).card : ℝ) :=
              mul_le_mul_of_nonneg_right hcnt_le_m (Nat.cast_nonneg _)
      have hsum_cnt : (∑ x ∈ Icc m (N05 n), ((semiSet n ∩ Ioc (x - m) x).card : ℝ)) ≤
          (m : ℝ) * ((semiSet n).card : ℝ) := by
        have hrew : ∀ x ∈ Icc m (N05 n), ((semiSet n ∩ Ioc (x - m) x).card : ℝ) =
            ∑ i ∈ semiSet n, if i ∈ Ioc (x - m) x then (1 : ℝ) else 0 := by
          intro x _; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext i; simp only [mem_inter, mem_filter])
        rw [sum_congr rfl hrew, sum_comm]
        have hper_i : ∀ i ∈ semiSet n, (∑ x ∈ Icc m (N05 n), if i ∈ Ioc (x - m) x then (1 : ℝ) else 0) ≤ (m : ℝ) := by
          intro i _
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have hsub : (Icc m (N05 n)).filter (fun x => i ∈ Ioc (x - m) x) ⊆ Ico i (i + m) := by
            intro x hx; simp only [mem_filter, mem_Icc, mem_Ioc, mem_Ico] at hx ⊢; omega
          exact_mod_cast (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
        calc
          _ ≤ ∑ _i ∈ semiSet n, (m : ℝ) := sum_le_sum hper_i
          _ = (m : ℝ) * ((semiSet n).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      have hcard_semi := semiSet_card_le hn20 hSum_hi
      calc
        _ ≤ ∑ x ∈ Icc m (N05 n), (m : ℝ) * ((semiSet n ∩ Ioc (x - m) x).card : ℝ) := sum_le_sum hpt
        _ = (m : ℝ) * ∑ x ∈ Icc m (N05 n), ((semiSet n ∩ Ioc (x - m) x).card : ℝ) := (mul_sum ..).symm
        _ ≤ (m : ℝ) * ((m : ℝ) * (6 * (N05 n : ℝ) / L05 n)) :=
            mul_le_mul_of_nonneg_left (hsum_cnt.trans (mul_le_mul_of_nonneg_left hcard_semi (Nat.cast_nonneg m))) (Nat.cast_nonneg m)
        _ ≤ (m : ℝ) * ((2 * L05 n) * (6 * (N05 n : ℝ) / L05 n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_le2L (by positivity)) (Nat.cast_nonneg m)
        _ = 12 * (m : ℝ) * (N05 n : ℝ) := by field_simp [hLpos.ne']; ring
    have hnn : 0 ≤ (m : ℝ) * (N05 n : ℝ) := by positivity
    exact ⟨by nlinarith only [hDef_sm, hnn, hCpp, hCspec], by nlinarith only [hSur_sm, hnn, hCspec]⟩
  · -- Large `⌈L05 n⌉₊ < m ≤ C_r * 2^(10*n) * L05 n`
    push Not at hsmall
    have hCr3 : 10 ^ 6 * C_r * (L05 n) ^ 3 ≤ (2 : ℝ) ^ n := by
      have hCr_2 : 10 ^ 6 * C_r ≤ (2 : ℝ) ^ (n / 2) := by
        have : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ (n / 2) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        linarith only [hn₁, this]
      have hL3_2 : (L05 n) ^ 3 ≤ (2 : ℝ) ^ (n - n / 2) := by
        have h1 : (L05 n) ^ 3 ≤ 8000 * (n : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ hLpos.le hLhi 3; linarith only [this, show (20 * (n : ℝ)) ^ 3 = 8000 * (n : ℝ) ^ 3 by ring]
        have h2 : ∀ k : ℕ, 50 ≤ k → (8000 : ℝ) * (2 * (k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ k := by
          intro k hk; induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ r hr ih =>
            have hrR : (50 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have hstep : 2 * ((r : ℝ) + 1) + 1 ≤ (6 / 5 : ℝ) * (2 * (r : ℝ) + 1) := by linarith only [hrR]
            have hcube := pow_le_pow_left₀ (by positivity) hstep 3
            have h125 : ((6 / 5 : ℝ) * (2 * (r : ℝ) + 1)) ^ 3 ≤ 2 * (2 * (r : ℝ) + 1) ^ 3 := by
              have heq : ((6 / 5 : ℝ) * (2 * (r : ℝ) + 1)) ^ 3 = (216 / 125 : ℝ) * (2 * (r : ℝ) + 1) ^ 3 := by ring
              rw [heq]; linarith only [show (0 : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 3 by positivity]
            have hpow : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
            push_cast; rw [hpow]; linarith only [ih, hcube, h125]
        have h3 := h2 (n - n / 2) (by omega)
        have hn_le : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n - n / 2) + 1)
        have hnc := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 3
        linarith only [h1, h3, hnc]
      have hm := mul_le_mul hCr_2 hL3_2 (by positivity) (by positivity)
      rwa [← pow_add, show n / 2 + (n - n / 2) = n by omega] at hm
    exact ⟨semiSet_errDef_large Z hRH hCspec hCpp hCr hSpec hn100 hnCr hCr3 hSum_hi hμhi hsmall hm_le (hpp_l2 n hnpp m hsmall hm_le),
      semiSet_errSur_large Z hRH hCspec hCr hSpec hn100 hnCr hCr3 hSum_hi hμhi hsmall hm_le⟩

/-- **Main Semiprime Realization Theorem**: produces a flattened subset `Q_flat ⊆ semiSet n`
with EXACT constant density `d_Q = (1/2) / L05 n ≥ (9/20) / L05 n`, gap bound `(2/5)/L05 n`
at `r_max ≤ C_r * 2^(10*n) * L05 n`, and `errSq ≤ C_Q * m * N05 n` for ALL `1 ≤ m ≤ N05 n`! -/
theorem semi_flat_realize (hRH : RiemannHypothesis) :
    ∃ C_Q C_r : ℝ, 1 ≤ C_Q ∧ 1 ≤ C_r ∧ ∃ n₀ : ℕ, 20 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n →
      ∃ r_max : ℕ, ∃ Q_flat : Finset ℕ,
        Q_flat ⊆ semiSet n ∧
        (40 : ℝ) * L05 n ≤ (r_max : ℝ) ∧
        (r_max : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n ∧
        (∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
          (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((Q_flat ∩ Ioc (u - r) u).card : ℝ)) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ N05 n →
          errSq (uBool Q_flat) ((1 / 2 : ℝ) / L05 n) (N05 n) m ≤ C_Q * (m : ℝ) * (N05 n : ℝ)) := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨C_g, hCg1, n_g, hn_g, hgap_raw⟩ := semiSet_gap Z hRH
  obtain ⟨C_def, C_sur, hCdef_pos, hCsur_pos, n_l2, hn_l2, hl2_raw⟩ :=
    semiSet_errDef_errSur Z hRH (400 * C_g) (by linarith only [hCg1])
  obtain ⟨n_M, hn_M, hMertens⟩ := pBand_mertens Z hRH
  let C_Q : ℝ := 4 * 65 ^ 2 + 260 * C_def + 2 * C_sur + 130 * 60 ^ 2 * C_def + 1
  let C_r : ℝ := 8000 * C_g
  let n₀ : ℕ := max (max n_g n_l2) (max n_M 20)
  refine ⟨C_Q, C_r, by dsimp only [C_Q]; linarith only [hCdef_pos, hCsur_pos],
    by dsimp only [C_r]; linarith only [hCg1], n₀, le_trans (le_max_right _ _) (le_max_right _ _), fun n hn => ?_⟩
  have hng : n_g ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnl2 : n_l2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnM : n_M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn20 : 20 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn10 : 10 ≤ n := by omega
  have hLpos := L05_pos hn10
  have hL200 : (200 : ℝ) ≤ L05 n := by
    have h1 := (L05_bounds hn10).1
    have h2 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
    linarith only [h1, h2]
  obtain ⟨_, _, hμlo, hμhi⟩ := hMertens n hnM
  set r_base := 200 * ⌈C_g * (2 : ℝ) ^ (10 * n) * L05 n⌉₊
  obtain ⟨h40L, hgap_base⟩ := hgap_raw n hng
  set d := (1 / 2 : ℝ) / L05 n
  have hd_pos : 0 < d := by positivity
  have hd_le1 : d ≤ 1 := by dsimp only [d]; rw [div_le_one hLpos]; linarith only [hL200]
  -- Check `(33/32) * d < μQ_lo n` and `γ_hi ≤ 60`
  have hμ_gap : (1 / 30 : ℝ) / L05 n ≤ μQ_lo n - (33 / 32 : ℝ) * d := by
    dsimp only [d]
    have h1 : (55 / 100 : ℝ) / L05 n - (33 / 32 : ℝ) * ((1 / 2 : ℝ) / L05 n) =
        ((55 / 100 - 33 / 64 : ℝ)) / L05 n := by ring
    have h2 : (1 / 30 : ℝ) ≤ 55 / 100 - 33 / 64 := by norm_num
    have h3 := div_le_div_of_nonneg_right h2 hLpos.le
    linarith only [hμlo, h1, h3]
  have hμ_lt : (33 / 32 : ℝ) * d < μQ_lo n := by
    have : 0 < (1 / 30 : ℝ) / L05 n := by positivity
    linarith only [hμ_gap, this]
  have hγ_le : μQ_hi n / (μQ_lo n - (33 / 32 : ℝ) * d) ≤ 60 := by
    rw [div_le_iff₀ (sub_pos.mpr hμ_lt)]
    have h1 := mul_le_mul_of_nonneg_left hμ_gap (by norm_num : (0 : ℝ) ≤ 60)
    have h60 : 60 * ((1 / 30 : ℝ) / L05 n) = 2 / L05 n := by ring
    linarith only [h1, h60, hμhi]
  -- Check `r_base ≤ 400 * C_g * 2^(10*n) * L05 n`
  have hrbase_le : (r_base : ℝ) ≤ 400 * C_g * (2 : ℝ) ^ (10 * n) * L05 n := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ C_g * (2 : ℝ) ^ (10 * n) * L05 n by positivity)
    have h1 : 1 ≤ C_g * (2 : ℝ) ^ (10 * n) * L05 n :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCg1 (one_le_pow₀ (by norm_num))) (by linarith only [hL200])
    dsimp only [r_base]; push_cast; linarith only [hlt, h1]
  have hdef_base : ∀ m : ℕ, 1 ≤ m → m ≤ r_base →
      errDef (uBool (semiSet n)) (μQ_lo n) (N05 n) m ≤ C_def * (m : ℝ) * (N05 n : ℝ) := fun m hm1 hm2 =>
    (hl2_raw n hnl2 m hm1 ((by exact_mod_cast hm2 : (m : ℝ) ≤ (r_base : ℝ)).trans hrbase_le)).1
  have hsur_base : ∀ m : ℕ, 1 ≤ m → m ≤ r_base →
      errSur (uBool (semiSet n)) (μQ_hi n) (N05 n) m ≤ C_sur * (m : ℝ) * (N05 n : ℝ) := fun m hm1 hm2 =>
    (hl2_raw n hnl2 m hm1 ((by exact_mod_cast hm2 : (m : ℝ) ≤ (r_base : ℝ)).trans hrbase_le)).2
  obtain ⟨hQ_sub, hQ_gap_raw, hQ_l2_raw⟩ := flatten_band_l2 (N := N05 n) (r_max := r_base)
    (d := d) (μ_lo := μQ_lo n) (μ_hi := μQ_hi n) (C_def := C_def) (C_sur := C_sur) (U := semiSet n)
    hd_pos hμ_lt hCdef_pos.le hCsur_pos.le hgap_base hdef_base hsur_base
  let Q_flat := (Icc 1 (N05 n)).filter (fun i => qPick (uBool (semiSet n)) d i = true)
  let r_max := 20 * r_base
  refine ⟨r_max, Q_flat, hQ_sub, ?_, ?_, ?_, ?_⟩
  · dsimp only [r_max]; push_cast; linarith only [h40L, hLpos]
  · dsimp only [r_max, C_r]; push_cast; linarith only [hrbase_le]
  · intro u r hr hru huN
    have hg := hQ_gap_raw u r hru huN
    have h1_le : (1 : ℝ) ≤ (r_base : ℝ) * d := by
      dsimp only [d]
      have h1 : (40 : ℝ) * L05 n * ((1 / 2 : ℝ) / L05 n) = 20 := by field_simp [hLpos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_right h40L (show 0 ≤ (1 / 2 : ℝ) / L05 n by positivity)
      linarith only [h1, h2]
    have h20 : 20 * (r_base : ℝ) ≤ (r : ℝ) := by dsimp only [r_max] at hr; exact_mod_cast hr
    have hstep : 1 + (r_base : ℝ) * d ≤ (1 / 10 : ℝ) * (d * (r : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_right h20 hd_pos.le
      linarith only [h1_le, h2]
    have h910 : (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ (9 / 10 : ℝ) * (d * (r : ℝ)) := by
      dsimp only [d]; have hr_nn : 0 ≤ (r : ℝ) / L05 n := div_nonneg (Nat.cast_nonneg r) hLpos.le
      have heq1 : (2 / 5 : ℝ) / L05 n * (r : ℝ) = (2 / 5 : ℝ) * ((r : ℝ) / L05 n) := by ring
      have heq2 : (9 / 10 : ℝ) * ((1 / 2 : ℝ) / L05 n * (r : ℝ)) = (9 / 20 : ℝ) * ((r : ℝ) / L05 n) := by ring
      linarith only [hr_nn, heq1, heq2]
    linarith only [hg, hstep, h910]
  · intro m hm1 hmN
    have hl2 := hQ_l2_raw m hm1 hmN
    have hcoef : 4 * (1 + 64 * d) ^ 2 + 260 * C_def + 2 * C_sur +
        130 * (μQ_hi n / (μQ_lo n - (33 / 32 : ℝ) * d)) ^ 2 * C_def ≤ C_Q := by
      have h65 : (1 + 64 * d) ^ 2 ≤ 65 ^ 2 := by nlinarith only [hd_pos, hd_le1]
      have hγ_nn : 0 ≤ μQ_hi n / (μQ_lo n - (33 / 32 : ℝ) * d) := div_nonneg (by
        exact sum_nonneg fun p hp => by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
          have hp_le : p ≤ P2 n := (mem_Ioc.mp (mem_filter.mp hp).1).2
          have hP2_sq := (P2_bounds hn20).2.2.2.2
          have h1 : (1 : ℝ) < (N05 n : ℝ) / (p : ℝ) := by
            rw [one_lt_div hp_pos]
            have : p ^ 2 ≤ (P2 n) ^ 2 := Nat.pow_le_pow_left hp_le 2
            have hp1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) _
            exact_mod_cast (lt_of_le_of_lt (hp1.trans this) hP2_sq)
          exact div_nonneg zero_le_one (mul_nonneg hp_pos.le (Real.log_pos h1).le)) (sub_pos.mpr hμ_lt).le
      have hγ2 : (μQ_hi n / (μQ_lo n - (33 / 32 : ℝ) * d)) ^ 2 ≤ 60 ^ 2 :=
        pow_le_pow_left₀ hγ_nn hγ_le 2
      have h130 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ2 (by norm_num : (0 : ℝ) ≤ 130)) hCdef_pos.le
      dsimp only [C_Q]; linarith only [h65, h130]
    exact hl2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg m)) (Nat.cast_nonneg (N05 n)))

end X05Semi
