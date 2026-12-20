import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.MinorGrid

/-
Adapted under Apache-2.0 from xilin3 (Xilin3), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean
Commit 3f6f61a26a5a8a6e840963ca676be046ffff9290.
lean/Conjectures/Goldbach/ChowlaTypicalMoebiusCancellation.lean
Commit 9e8bb859b51ee818cb08bb58eef83a41b1a0e3de.
The lower length exponent is a parameter throughout the grid argument.
-/

open Finset Complex ChowlaMinor
open scoped BigOperators Classical
noncomputable section
namespace ReflectedWindow.Minor

/- Unified `ε`-parametric asymptotic hypothesis bundle (every inequality holds for all sufficiently large `L`). -/
structure MinorSec6Asym (k : ℕ)
    (ε δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br C_hat L : ℝ) : Prop where
  hL100 : 100 ≤ L
  hLγ2 : 2 ≤ L ^ (ε / 32)
  hLα4 : 4 ≤ L ^ (ε / 8)
  hLρ32 : 32 ≤ L ^ (1 / 2 - ε / 16)
  hY_big : 16 * L ^ (5 * A0) + 4 ≤ Real.exp (5 * L ^ (ε / 8))
  hZ_cut : 5 * Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) + 2 ≤ Real.exp (L ^ (1 / 2 - ε / 16))
  hY_log : 8 * (k : ℝ) * L ^ (1 / 2 - ε / 8) ≤ L
  hY_MN : (k : ℝ) * L ^ (1 / 2 - ε / 8) + (A_pos + 5) * Real.log L ≤ L / 16
  hD_cnt : (4 * (k : ℝ) + 4) * L ^ (1 / 2 - 3 * ε / 32) ≤ L
  hR_DY : 56 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) ≤ L ^ (1 / 2 - ε / 16)
  hR_α : 4 * L ^ (ε / 8) ≤ L ^ (1 / 2 - ε / 16)
  hM0_le : 2 * (k : ℝ) * L ^ (1 / 2 - ε / 16) ≤ L ^ (1 / 2 - ε / 32)
  hnB_le : 4 * (k : ℝ) * L ^ (1 / 2 - ε / 16) ≤ L
  hWbd_pref : 82032 * L ^ (1 / 2 - ε / 16) ≤ Real.exp (2 * L ^ (1 / 2 - 3 * ε / 32))
  hsmall_q : 8 * L ^ (2 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (ε / 8))
  hsup_le : max C_alpha 1 * L ^ C_beta ≤ L ^ (2 * C_exp)
  hCrude : (768 : ℝ) ^ k * 1513 * L ^ ((1 / 2 - ε / 32) * (k : ℝ) + 3 * A0) ≤ L ^ c_crude
  hU1 : 18 * ((10 : ℝ) ^ (18 : ℕ)) * (8 : ℝ) ^ k * C_hat * L ^ (1 : ℝ) ≤ L ^ (2 : ℝ)
  hU2 : 6 * (k : ℝ) * 8 * 1513 * L ^ (3 * A0 + E0 + 5) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8))
  hR1a : (2 * 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 17 * (24 : ℝ) ^ k * 17 * (8 : ℝ) ^ k) *
      L ^ ((1 / 2 - ε / 32) + 2 * (E0 + 5)) ≤ L ^ ((k : ℝ) * (ε / 32))
  hR1b : (2 * 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 17 * (24 : ℝ) ^ k * 17 * (8 : ℝ) ^ k) *
      L ^ ((1 / 2 - ε / 32) * (k : ℝ) + 2 * (E0 + 5)) ≤ Real.exp ((1 / 8 : ℝ) * L ^ (ε / 8))
  hM1 : (9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 1496 * (24 : ℝ) ^ k * 69696 * (8 : ℝ) ^ k * 3) *
      L ^ ((1 / 2 - ε / 32) * (k : ℝ) + 6 * A0 + 2 * (E0 + 5)) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8))
  hκ_dom : (32 / ε) * (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * L ^ (ε / 16) ≤ L ^ (ε / 8)
  hL_exp : L ^ (1 : ℝ) ≤ Real.exp (L ^ (ε / 32))
  hsup2_LA3 : 2 * (max C_alpha 1) ^ 2 * 89 * L ^ (2 * C_beta + 3 * A0) ≤ Real.exp (L ^ (1 - ε / 8))
  hsub_env : (100 * (k : ℝ) + 40 * (E0 + 4) + 20 * (max A0 0 + 2) + 400) * L ^ (1 - 5 * ε / 32) ≤ L ^ (1 - ε / 8)
  hconst_env : 2 * ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * L ^ (A_pos + 1) ≤ Real.exp (L ^ (1 - ε / 8))
  hBad_le : 8 * 270 * (4 * (2 : ℝ) ^ k + 200 * (8 : ℝ) ^ k) * (178 * (max C_alpha 1) ^ 2 + 1) *
      L ^ (2 * (k : ℝ) * (ε / 32) + 2 * C_beta + 3 * A0 + A_pos + 1) ≤ Real.exp ((1 / 12 : ℝ) * L ^ (ε / 8))
  hxag_beat : (40000 / δ0) * L ^ (1 - ε / 8) ≤ L ^ (1 : ℝ)
  hRecon : (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2) * ((10 : ℝ) ^ (10 : ℕ)) *
      L ^ (2 * C_beta + 3 * A0 + 6 + A_pos) ≤ Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8))

set_option maxHeartbeats 2000000 in
lemma qne_eps {k : ℕ}
    {ε δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br C_hat : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ0) (_hCb : 0 ≤ C_beta) (hApos : 0 ≤ A_pos)
    (hCexp : C_beta < 2 * C_exp) (hE0 : 0 ≤ E0) (hA0 : 0 ≤ A0)
    (hcrude : (1 / 2 - ε / 32) * (k : ℝ) + 3 * A0 < c_crude)
    (hR1a_exp : (1 / 2 - ε / 32) + 2 * (E0 + 5) < (k : ℝ) * (ε / 32))
    (hCrem : 0 < C_rem) (hCbr : 0 < C_br) (hChat : 0 ≤ C_hat) :
    ∃ L0 : ℝ, 100 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L →
      MinorSec6Asym k ε δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br C_hat L := by
  have hc_nn : 0 ≤ c_crude := le_trans (by
    have : 0 ≤ 1 / 2 - ε / 32 := by linarith
    positivity) hcrude.le
  obtain ⟨L1, _, h1⟩ := exp_rpow_beats_poly_min (C := 20) (α := 5 * A0) (c := 5) (β := ε / 8) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨L2, _, h2⟩ := poly_beats_poly_min (C := 2 * (k : ℝ) + 10) (α1 := 1 / 2 - ε / 8) (α2 := 1 / 2 - ε / 16) (by positivity) (by linarith)
  obtain ⟨L3, _, h3⟩ := poly_beats_poly_min (C := 8 * (k : ℝ)) (α1 := 1 / 2 - ε / 8) (α2 := 1) (by positivity) (by linarith)
  obtain ⟨L4, _, h4⟩ := poly_beats_poly_min (C := 32 * ((k : ℝ) + A_pos + 6)) (α1 := 1 / 2) (α2 := 1) (by positivity) (by norm_num)
  obtain ⟨L5, _, h5⟩ := poly_beats_poly_min (C := 4 * (k : ℝ) + 4) (α1 := 1 / 2 - 3 * ε / 32) (α2 := 1) (by positivity) (by linarith)
  obtain ⟨L6, _, h6⟩ := poly_beats_poly_min (C := 56 * (k : ℝ)) (α1 := 1 / 2 - 3 * ε / 32) (α2 := 1 / 2 - ε / 16) (by positivity) (by linarith)
  obtain ⟨L7, _, h7⟩ := poly_beats_poly_min (C := 4) (α1 := ε / 8) (α2 := 1 / 2 - ε / 16) (by norm_num) (by linarith)
  obtain ⟨L8, _, h8⟩ := poly_beats_poly_min (C := 2 * (k : ℝ)) (α1 := 1 / 2 - ε / 16) (α2 := 1 / 2 - ε / 32) (by positivity) (by linarith)
  obtain ⟨L9, _, h9⟩ := poly_beats_poly_min (C := 4 * (k : ℝ)) (α1 := 1 / 2 - ε / 16) (α2 := 1) (by positivity) (by linarith)
  obtain ⟨L10, _, h10⟩ := exp_rpow_beats_poly_min (C := 82032) (α := 1 / 2 - ε / 16) (c := 2) (β := 1 / 2 - 3 * ε / 32) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨L11, _, h11⟩ := exp_rpow_beats_poly_min (C := 8) (α := 2) (c := 1 / 4) (β := ε / 8) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨L12, _, h12⟩ := poly_beats_poly_min (C := max C_alpha 1) (α1 := C_beta) (α2 := 2 * C_exp) (by positivity) hCexp
  obtain ⟨L13, _, h13⟩ := poly_beats_poly_min (C := (768 : ℝ) ^ k * 1513) (α1 := (1 / 2 - ε / 32) * (k : ℝ) + 3 * A0) (α2 := c_crude) (by positivity) hcrude
  obtain ⟨L14, _, h14⟩ := poly_beats_poly_min (C := 18 * ((10 : ℝ) ^ (18 : ℕ)) * (8 : ℝ) ^ k * C_hat) (α1 := 1) (α2 := 2) (by positivity) (by norm_num)
  obtain ⟨L15, _, h15⟩ := exp_rpow_beats_poly_min (C := 6 * (k : ℝ) * 8 * 1513) (α := 3 * A0 + E0 + 5) (c := 1 / 2) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L16, _, h16⟩ := poly_beats_poly_min (C := 2 * 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 17 * (24 : ℝ) ^ k * 17 * (8 : ℝ) ^ k)
    (α1 := (1 / 2 - ε / 32) + 2 * (E0 + 5)) (α2 := (k : ℝ) * (ε / 32)) (by positivity) hR1a_exp
  obtain ⟨L17, _, h17⟩ := exp_rpow_beats_poly_min (C := 2 * 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 17 * (24 : ℝ) ^ k * 17 * (8 : ℝ) ^ k)
    (α := (1 / 2 - ε / 32) * (k : ℝ) + 2 * (E0 + 5)) (c := 1 / 8) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L18, _, h18⟩ := exp_rpow_beats_poly_min (C := 9 * (16 : ℝ) ^ k * (24 : ℝ) ^ k * 1496 * (24 : ℝ) ^ k * 69696 * (8 : ℝ) ^ k * 3)
    (α := (1 / 2 - ε / 32) * (k : ℝ) + 6 * A0 + 2 * (E0 + 5)) (c := 1 / 2) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L19, _, h19⟩ := poly_beats_poly_min (C := (32 / ε) * (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))))
    (α1 := ε / 16) (α2 := ε / 8) (by positivity) (by linarith)
  obtain ⟨L20, _, h20⟩ := exp_rpow_beats_poly_min (C := 1) (α := 1) (c := 1) (β := ε / 32) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨L21, _, h21⟩ := exp_rpow_beats_poly_min (C := 2 * (max C_alpha 1) ^ 2 * 89) (α := 2 * C_beta + 3 * A0) (c := 1) (β := 1 - ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L22, _, h22⟩ := poly_beats_poly_min (C := 100 * (k : ℝ) + 40 * (E0 + 4) + 20 * (max A0 0 + 2) + 400)
    (α1 := 1 - 5 * ε / 32) (α2 := 1 - ε / 8) (by positivity) (by linarith)
  obtain ⟨L23, _, h23⟩ := exp_rpow_beats_poly_min (C := 2 * ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br)) (α := A_pos + 1) (c := 1) (β := 1 - ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L24, _, h24⟩ := exp_rpow_beats_poly_min (C := 8 * 270 * (4 * (2 : ℝ) ^ k + 200 * (8 : ℝ) ^ k) * (178 * (max C_alpha 1) ^ 2 + 1))
    (α := 2 * (k : ℝ) * (ε / 32) + 2 * C_beta + 3 * A0 + A_pos + 1) (c := 1 / 12) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  obtain ⟨L25, _, h25⟩ := poly_beats_poly_min (C := 40000 / δ0) (α1 := 1 - ε / 8) (α2 := 1) (by positivity) (by linarith)
  obtain ⟨L26, _, h26⟩ := exp_rpow_beats_poly_min (C := (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2) * ((10 : ℝ) ^ (10 : ℕ)))
    (α := 2 * C_beta + 3 * A0 + 6 + A_pos) (c := 1 / 2) (β := ε / 8) (by positivity) (by norm_num) (by linarith)
  let Bpow : ℝ := max (max 100 ((2 : ℝ) ^ (32 / ε))) (max ((4 : ℝ) ^ (8 / ε)) ((32 : ℝ) ^ (1 / (1 / 2 - ε / 16))))
  let B0 : ℝ := max (max (max L1 L2) (max L3 L4)) (max (max L5 L6) (max L7 L8))
  let B1 : ℝ := max (max (max L9 L10) (max L11 L12)) (max (max L13 L14) (max L15 L16))
  let B2 : ℝ := max (max (max L17 L18) (max L19 L20)) (max (max L21 L22) (max (max L23 L24) (max L25 L26)))
  let L0 : ℝ := max (max Bpow B0) (max B1 B2)
  have h100_le : 100 ≤ L0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨L0, h100_le, fun L hL => ?_⟩
  have hBp : Bpow ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hB0 : B0 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hB1 : B1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hB2 : B2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL100 : 100 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hBp
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hLγ2 : 2 ≤ L ^ (ε / 32) := by
    have hle : (2 : ℝ) ^ (32 / ε) ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hBp
    have hpow := Real.rpow_le_rpow (by positivity) hle (show 0 ≤ ε / 32 by linarith)
    rw [← Real.rpow_mul (by norm_num), show (32 / ε) * (ε / 32) = 1 by field_simp [hε0.ne'], Real.rpow_one] at hpow
    exact hpow
  have hLα4 : 4 ≤ L ^ (ε / 8) := by
    have hle : (4 : ℝ) ^ (8 / ε) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hBp
    have hpow := Real.rpow_le_rpow (by positivity) hle (show 0 ≤ ε / 8 by linarith)
    rw [← Real.rpow_mul (by norm_num), show (8 / ε) * (ε / 8) = 1 by field_simp [hε0.ne'], Real.rpow_one] at hpow
    exact hpow
  have hLρ32 : 32 ≤ L ^ (1 / 2 - ε / 16) := by
    have hle : (32 : ℝ) ^ (1 / (1 / 2 - ε / 16)) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hBp
    have hpow := Real.rpow_le_rpow (by positivity) hle (show 0 ≤ 1 / 2 - ε / 16 by linarith)
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith : (1 / 2 - ε / 16 : ℝ) ≠ 0), Real.rpow_one] at hpow
    exact hpow
  have hY_big : 16 * L ^ (5 * A0) + 4 ≤ Real.exp (5 * L ^ (ε / 8)) := by
    have h1L := h1 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB0)
    have hge1 : 1 ≤ L ^ (5 * A0) := Real.one_le_rpow hL1 (by linarith)
    linarith only [h1L, hge1]
  have hZ_cut : 5 * Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) + 2 ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by
    have h2L := h2 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB0)
    have hge1 : (1 : ℝ) ≤ L ^ (1 / 2 - ε / 8) := Real.one_le_rpow hL1 (by linarith)
    have hexp7 : (7 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [h2]) 2
      have h3 : (7 : ℝ) ≤ Real.exp 2 := by
        have h1' : (2.7 : ℝ) ≤ Real.exp 1 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
          simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith
        have := pow_le_pow_left₀ (by norm_num) h1' 2
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      exact h3
    have h7exp : 5 * Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) + 2 ≤ Real.exp (2 + (k : ℝ) * L ^ (1 / 2 - ε / 8)) := by
      have hge1' : 1 ≤ Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := Real.one_le_exp (by positivity)
      rw [Real.exp_add]
      nlinarith only [hexp7, hge1']
    exact h7exp.trans (Real.exp_le_exp.mpr (by nlinarith only [h2L, hge1, Nat.cast_nonneg (α := ℝ) k]))
  have hY_MN : (k : ℝ) * L ^ (1 / 2 - ε / 8) + (A_pos + 5) * Real.log L ≤ L / 16 := by
    have h4L := h4 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB0)
    rw [Real.rpow_one] at h4L
    have hβ_half : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hlog_half : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
      have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 2 : ℝ))
      rw [Real.log_rpow hLpos] at hl; linarith
    have h1 : (k : ℝ) * L ^ (1 / 2 - ε / 8) ≤ (k : ℝ) * L ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hβ_half (Nat.cast_nonneg _)
    have h2 : (A_pos + 5) * Real.log L ≤ 2 * (A_pos + 5) * L ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_half (by linarith : 0 ≤ A_pos + 5); linarith
    have hnn : 0 ≤ L ^ (1 / 2 : ℝ) := by positivity
    nlinarith only [h1, h2, h4L, hnn, hApos, Nat.cast_nonneg (α := ℝ) k]
  exact
    { hL100 := hL100, hLγ2 := hLγ2, hLα4 := hLα4, hLρ32 := hLρ32, hY_big := hY_big, hZ_cut := hZ_cut,
      hY_log := by simpa only [Real.rpow_one] using h3 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB0),
      hY_MN := hY_MN,
      hD_cnt := by simpa only [Real.rpow_one] using h5 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB0),
      hR_DY := h6 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB0),
      hR_α := h7 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB0),
      hM0_le := h8 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB0),
      hnB_le := by simpa only [Real.rpow_one] using h9 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1),
      hWbd_pref := h10 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB1),
      hsmall_q := h11 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1),
      hsup_le := h12 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB1),
      hCrude := h13 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1),
      hU1 := h14 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB1),
      hU2 := h15 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1),
      hR1a := h16 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB1),
      hR1b := h17 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2),
      hM1 := h18 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB2),
      hκ_dom := h19 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2),
      hL_exp := by simpa only [one_mul] using h20 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB2),
      hsup2_LA3 := by simpa only [one_mul] using h21 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB2),
      hsub_env := h22 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB2),
      hconst_env := by simpa only [one_mul] using h23 L ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB2)),
      hBad_le := h24 L ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB2)),
      hxag_beat := h25 L ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB2)),
      hRecon := h26 L ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB2)) }

set_option maxHeartbeats 2000000 in
lemma qoj_eps (i : GoldbachMod8bComp.Mod8bDynCfg)
    {ε δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br lamMin : ℝ}
    (hε0 : 0 < ε) (h0 : MinorSec6Asym i.k ε δ0 C_alpha C_beta A_pos C_exp E0 i.A0 c_crude C_rem C_br i.b.C_hat i.L)
    (hCb : 0 ≤ C_beta) (hA0 : 0 ≤ i.A0)
    (hJ1 : (i.J_aux + 1 : ℝ) ≤ 2 * i.L ^ (ε / 32))
    (hYlo : (1 / 4 : ℝ) * Real.exp (5 * i.L ^ (ε / 8)) ≤ i.Y)
    (hlam : (1 / 2 : ℝ) * i.L ^ (ε / 8) ≤ lamMin) :
    let sup_f : ℝ := max C_alpha 1 * i.L ^ C_beta
    270 * (2 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) * (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) +
      (2 ^ i.k : ℝ) * 200 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin)) ≤
      (1 / 8 : ℝ) * i.L ^ (-A_pos - 1) / (2 * sup_f ^ 2 * (1 + 88 * i.L ^ i.A0 * (i.L ^ i.A0) ^ 2) + 1) := by
  intro sup_f
  have hL100 : 100 ≤ i.L := h0.hL100
  have hL1 : 1 ≤ i.L := by linarith only [hL100]
  have hLpos : 0 < i.L := by linarith only [hL100]
  have hJk : (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ≤ (2 : ℝ) ^ i.k * i.L ^ ((i.k : ℝ) * (ε / 32)) := by
    push_cast
    calc ((i.J_aux : ℝ) + 1) ^ i.k ≤ (2 * i.L ^ (ε / 32)) ^ i.k := pow_le_pow_left₀ (by positivity) hJ1 _
      _ = (2 : ℝ) ^ i.k * (i.L ^ (ε / 32)) ^ i.k := mul_pow _ _ _
      _ = (2 : ℝ) ^ i.k * i.L ^ ((i.k : ℝ) * (ε / 32)) := by
          rw [← Real.rpow_natCast (i.L ^ (ε / 32)) i.k, ← Real.rpow_mul hLpos.le]; congr 2; ring
  have hJk2 : (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) := by
    calc (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ i.k * i.L ^ ((i.k : ℝ) * (ε / 32))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJk 2
      _ = ((2 : ℝ) ^ 2) ^ i.k * (i.L ^ ((i.k : ℝ) * (ε / 32))) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm i.k 2, pow_mul]
      _ = (4 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) := by
          rw [show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_natCast (i.L ^ _), ← Real.rpow_mul hLpos.le]; congr 2; push_cast; ring
  have hJk_up : (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ≤ (2 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) :=
    hJk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by
      have : 0 ≤ (i.k : ℝ) * (ε / 32) := by positivity
      linarith)) (by positivity))
  have hYtail : (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) ≤ 2 * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by
    have h1 : (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) ≤ i.Y ^ (-(1 / 2 : ℝ)) :=
      calc _ ≤ i.Y ^ (1 / 5 : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by have := i.Y_pos; positivity)) (by have := i.Y_pos; positivity)
        _ = i.Y ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add i.Y_pos]; congr 1; norm_num
    have h2 : i.Y ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.exp (-(5 / 2 : ℝ) * i.L ^ (ε / 8)) :=
      calc i.Y ^ (-(1 / 2 : ℝ)) ≤ ((1 / 4 : ℝ) * Real.exp (5 * i.L ^ (ε / 8))) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hYlo (by norm_num)
        _ = (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.exp (5 * i.L ^ (ε / 8))) ^ (-(1 / 2 : ℝ)) :=
            Real.mul_rpow (by norm_num) (Real.exp_nonneg _)
        _ = 2 * Real.exp (-(5 / 2 : ℝ) * i.L ^ (ε / 8)) := by
            have h14 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
                show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            rw [h14, ← Real.exp_mul]; congr 2; ring
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [Real.rpow_nonneg hLpos.le (ε / 8)])) (by norm_num)))
  have hlam_exp : Real.exp (-(5 / 28 : ℝ) * lamMin) ≤ Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hlam, Real.rpow_nonneg hLpos.le (ε / 8)])
  have hbad_le : 270 * (2 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) * (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) +
      (2 ^ i.k : ℝ) * 200 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin)) ≤
      270 * (4 * (2 : ℝ) ^ i.k + 200 * (8 : ℝ) ^ i.k) * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by
    have hm : 2 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) * (⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ)) ≤
        4 * (2 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
      calc _ = 2 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) * ((⌊i.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * i.Y ^ (-(7 / 10 : ℝ))) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32))) * (2 * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJk_up (by norm_num)) hYtail (by have := i.Y_pos; positivity) (by positivity)
        _ = _ := by ring
    have hn : (2 ^ i.k : ℝ) * 200 * (((i.J_aux + 1) ^ i.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin) ≤
        200 * (8 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
      calc _ ≤ (2 : ℝ) ^ i.k * 200 * ((4 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32))) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJk2 (by positivity)) hlam_exp (by positivity) (by positivity)
        _ = 200 * ((2 : ℝ) ^ i.k * (4 : ℝ) ^ i.k) * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by ring
        _ = 200 * (8 : ℝ) ^ i.k * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by rw [← mul_pow]; norm_num
    linarith only [hm, hn]
  have hden : 2 * sup_f ^ 2 * (1 + 88 * i.L ^ i.A0 * (i.L ^ i.A0) ^ 2) + 1 ≤
      (178 * (max C_alpha 1) ^ 2 + 1) * i.L ^ (2 * C_beta + 3 * i.A0) := by
    have h3A : i.L ^ i.A0 * (i.L ^ i.A0) ^ 2 = i.L ^ (3 * i.A0) := by
      rw [show i.L ^ i.A0 * (i.L ^ i.A0) ^ 2 = (i.L ^ i.A0) ^ (3 : ℕ) by ring, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have hsup2 : sup_f ^ 2 = (max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta) := by
      dsimp [sup_f]; rw [mul_pow, ← Real.rpow_natCast (i.L ^ C_beta) 2, ← Real.rpow_mul hLpos.le]; congr 2; push_cast; ring
    have h1a : 1 ≤ i.L ^ (2 * C_beta + 3 * i.A0) := Real.one_le_rpow hL1 (by linarith only [hCb, hA0])
    have h1b : 1 ≤ i.L ^ (3 * i.A0) := Real.one_le_rpow hL1 (by linarith only [hA0])
    rw [hsup2, mul_assoc 88, h3A]
    have h8 : 2 * ((max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta)) * (1 + 88 * i.L ^ (3 * i.A0)) ≤
        178 * (max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta + 3 * i.A0) :=
      calc _ ≤ 2 * ((max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta)) * (89 * i.L ^ (3 * i.A0)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1b]) (by positivity)
        _ = 178 * (max C_alpha 1) ^ 2 * (i.L ^ (2 * C_beta) * i.L ^ (3 * i.A0)) := by ring
        _ = 178 * (max C_alpha 1) ^ 2 * i.L ^ (2 * C_beta + 3 * i.A0) := by rw [← Real.rpow_add hLpos]
    linarith only [h8, h1a]
  have hden_pos : 0 < 2 * sup_f ^ 2 * (1 + 88 * i.L ^ i.A0 * (i.L ^ i.A0) ^ 2) + 1 := by positivity
  rw [le_div_iff₀ hden_pos]
  calc _ ≤ (270 * (4 * (2 : ℝ) ^ i.k + 200 * (8 : ℝ) ^ i.k) * i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8))) *
          ((178 * (max C_alpha 1) ^ 2 + 1) * i.L ^ (2 * C_beta + 3 * i.A0)) :=
        mul_le_mul hbad_le hden hden_pos.le (by positivity)
    _ = (1 / 8 : ℝ) * i.L ^ (-A_pos - 1) *
          ((8 * 270 * (4 * (2 : ℝ) ^ i.k + 200 * (8 : ℝ) ^ i.k) * (178 * (max C_alpha 1) ^ 2 + 1) *
            i.L ^ (2 * (i.k : ℝ) * (ε / 32) + 2 * C_beta + 3 * i.A0 + A_pos + 1)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8))) := by
        have hadd : i.L ^ (-A_pos - 1) * i.L ^ (2 * (i.k : ℝ) * (ε / 32) + 2 * C_beta + 3 * i.A0 + A_pos + 1) =
            i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * i.L ^ (2 * C_beta + 3 * i.A0) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        calc _ = 270 * (4 * (2 : ℝ) ^ i.k + 200 * (8 : ℝ) ^ i.k) * (178 * (max C_alpha 1) ^ 2 + 1) *
                (i.L ^ (2 * (i.k : ℝ) * (ε / 32)) * i.L ^ (2 * C_beta + 3 * i.A0)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) := by ring
          _ = _ := by rw [← hadd]; ring
    _ ≤ (1 / 8 : ℝ) * i.L ^ (-A_pos - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ Real.exp ((1 / 12 : ℝ) * i.L ^ (ε / 8)) * Real.exp (-(1 / 12 : ℝ) * i.L ^ (ε / 8)) :=
              mul_le_mul_of_nonneg_right h0.hBad_le (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add]; simp
    _ = (1 / 8 : ℝ) * i.L ^ (-A_pos - 1) := mul_one _

set_option maxHeartbeats 2000000 in
lemma qkw_eps (l : GoldbachMod8bComp.Mod8bDynCfg) (G : GoldbachMod8bComp.Mod8bGrid) (lam : Fin l.k → ℝ)
    {M0 : ℕ} {ε δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br pMin lamMin : ℝ}
    (_hε0 : 0 < ε) (v : MinorSec6Asym l.k ε δ0 C_alpha C_beta A_pos C_exp E0 l.A0 c_crude C_rem C_br l.b.C_hat l.L)
    (hE0 : 0 ≤ E0) (hA0 : 0 ≤ l.A0) (hA0_eq : l.A0 = E0 + 7)
    (hLA1 : 1 ≤ l.L ^ l.A0) (hY1 : 1 ≤ l.Y) (hY_big : 4 * (l.L ^ l.A0) ^ 5 ≤ l.Y)
    (hYlo : (1 / 4 : ℝ) * Real.exp (5 * l.L ^ (ε / 8)) ≤ l.Y)
    (hYhi : l.Y ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)))
    (hM01 : 1 ≤ M0) (hM0_le : (M0 : ℝ) ≤ l.L ^ (1 / 2 - ε / 32))
    (hJ1_ge : l.L ^ (ε / 32) ≤ (l.J_aux + 1 : ℝ))
    (hpMin_ge : Real.exp ((1 / 2 : ℝ) * l.L ^ (ε / 8)) ≤ pMin)
    (hp_ge : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), pMin ≤ (p.1 : ℝ))
    (hVlo : ∀ i : Fin l.k, (1 / 8 : ℝ) ≤ l.P.V i)
    (hVhi : ∀ i : Fin l.k, l.P.V i ≤ 3)
    (hlam_p : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), Real.exp (lam i) ≤ (p.1 : ℝ))
    (hlam_min : ∀ i, lamMin ≤ lam i) (hlam_lo : (1 / 2 : ℝ) * l.L ^ (ε / 8) ≤ lamMin) :
    (∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l)) (GoldbachMod8bComp.q7w l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3)) ∧
    (∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l)) (GoldbachMod8bComp.q7e l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3)) ∧
    (∀ Q : G.Cell, GoldbachQuasiRh.q0x (GoldbachQuasiRh.jz l.P (GoldbachMod8bComp.ju l)) (GoldbachMod8bComp.q7d l G Q lam (M0 := M0)) (l.L ^ (-(E0 + 5)) / 3)) := by
  have hL100 : 100 ≤ l.L := v.hL100
  have hL1 : 1 ≤ l.L := by linarith only [hL100]
  have hLpos : 0 < l.L := by linarith only [hL100]
  have hpPos : 0 < pMin := lt_of_lt_of_le (Real.exp_pos _) hpMin_ge
  have hmaxM0 : max (M0 : ℝ) 1 = (M0 : ℝ) := max_eq_left (by exact_mod_cast hM01)
  have hL3A : (l.L ^ l.A0) ^ 3 = l.L ^ (3 * l.A0) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
  have hL3A1 : 1 ≤ l.L ^ (3 * l.A0) := Real.one_le_rpow hL1 (by linarith only [hA0])
  have hU1 : (3 * ((10 : ℝ) ^ (18 : ℕ))) * (8 : ℝ) ^ l.k * l.b.C_hat * (1 + Real.log (l.Y + 1)) / l.L ^ l.A0 ≤ l.L ^ (-(E0 + 5)) / 6 := by
    have hlogY : 1 + Real.log (l.Y + 1) ≤ l.L := by
      have h1 : l.Y + 1 ≤ Real.exp (2 + 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)) := by
        have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
        calc l.Y + 1 ≤ 2 * l.Y := by linarith only [hY1]
          _ ≤ Real.exp 2 * Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)) := mul_le_mul h2 hYhi l.Y_pos.le (by positivity)
          _ = Real.exp (2 + 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)) := (Real.exp_add _ _).symm
      have h2 := Real.log_le_log (by linarith only [hY1]) h1
      rw [Real.log_exp] at h2; linarith only [h2, v.hY_log, hL100]
    have hadd : l.L ^ (-(E0 + 5)) * l.L ^ l.A0 = l.L ^ (2 : ℝ) := by rw [← Real.rpow_add hLpos, hA0_eq]; congr 1; ring
    rw [div_le_div_iff₀ (by positivity) (by norm_num), hadd]
    calc (3 * ((10 : ℝ) ^ (18 : ℕ))) * (8 : ℝ) ^ l.k * l.b.C_hat * (1 + Real.log (l.Y + 1)) * 6
        ≤ 18 * ((10 : ℝ) ^ (18 : ℕ)) * (8 : ℝ) ^ l.k * l.b.C_hat * l.L ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          have hnn : 0 ≤ 18 * ((10 : ℝ) ^ (18 : ℕ)) * (8 : ℝ) ^ l.k * l.b.C_hat := by have := l.b.hC_hat; positivity
          linarith only [mul_le_mul_of_nonneg_left hlogY hnn]
      _ ≤ l.L ^ (2 : ℝ) := v.hU1
  have hU2 : (l.k : ℝ) * (8 / pMin) * (17 + 1496 * (l.L ^ l.A0) ^ 3) ≤ l.L ^ (-(E0 + 5)) / 6 := by
    rw [hL3A, le_div_iff₀ (by norm_num), Real.rpow_neg hLpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    have hinv : 1 / pMin ≤ Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hpMin_ge
    have hadd : l.L ^ (3 * l.A0) * l.L ^ (E0 + 5) = l.L ^ (3 * l.A0 + E0 + 5) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    calc (l.k : ℝ) * (8 / pMin) * (17 + 1496 * l.L ^ (3 * l.A0)) * 6 * l.L ^ (E0 + 5)
        ≤ (l.k : ℝ) * (8 * (1 / pMin)) * (1513 * l.L ^ (3 * l.A0)) * 6 * l.L ^ (E0 + 5) := by
          rw [mul_one_div]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hL3A1]) (by positivity)) (by norm_num)) (by positivity)
      _ = (6 * (l.k : ℝ) * 8 * 1513 * l.L ^ (3 * l.A0 + E0 + 5)) * (1 / pMin) := by rw [← hadd]; ring
      _ ≤ Real.exp ((1 / 2 : ℝ) * l.L ^ (ε / 8)) * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := mul_le_mul v.hU2 hinv (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_add]; simp
  have h16k : ((2 : ℝ) ^ (2 * l.k)) ^ 2 = (16 : ℝ) ^ l.k := by rw [← pow_mul, mul_comm (2 * l.k) 2, ← mul_assoc, pow_mul]; norm_num
  have hsqE : (l.L ^ (-(E0 + 5))) ^ 2 = l.L ^ (-(2 * (E0 + 5))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
  have hM0k : (8 * max (M0 : ℝ) 1) ^ l.k ≤ (8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) := by
    rw [hmaxM0, mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (M0 : ℝ) ^ l.k ≤ (l.L ^ (1 / 2 - ε / 32)) ^ l.k := pow_le_pow_left₀ (Nat.cast_nonneg _) hM0_le _
      _ = l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
  have hR1 : (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * (M0 : ℝ) / ((l.J_aux + 1 : ℝ) ^ l.k) +
      17 * (8 * max (M0 : ℝ) 1) ^ l.k * Real.exp (-lamMin / 4)) ≤
      min 1 ((l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 17)) := by
    set T_R : ℝ := (l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 17)
    have hTR : T_R = l.L ^ (-(2 * (E0 + 5))) / (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17) := by
      dsimp [T_R]; rw [div_pow, mul_pow, h16k, hsqE, div_div]; norm_num; ring
    have hTR1 : T_R ≤ 1 := by
      rw [hTR, div_le_one (by positivity)]
      have he : l.L ^ (-(2 * (E0 + 5))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith only [hE0])
      have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
      have h24 : (1 : ℝ) ≤ (24 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
      nlinarith only [he, h16, h24]
    have hJk_lo : l.L ^ ((l.k : ℝ) * (ε / 32)) ≤ (l.J_aux + 1 : ℝ) ^ l.k :=
      calc l.L ^ ((l.k : ℝ) * (ε / 32)) = (l.L ^ (ε / 32)) ^ l.k := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring
        _ ≤ (l.J_aux + 1 : ℝ) ^ l.k := pow_le_pow_left₀ (by positivity) hJ1_ge _
    have hpartA : (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * (M0 : ℝ) / ((l.J_aux + 1 : ℝ) ^ l.k)) ≤ T_R / 2 := by
      rw [hTR, div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have hadd : l.L ^ (1 / 2 - ε / 32) * l.L ^ (2 * (E0 + 5)) = l.L ^ ((1 / 2 - ε / 32) + 2 * (E0 + 5)) := by rw [← Real.rpow_add hLpos]
      calc (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * (M0 : ℝ)) * (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * 2)
          ≤ (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * l.L ^ (1 / 2 - ε / 32)) * (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM0_le (by positivity)) (by positivity)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) * ((2 * 9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * (24 : ℝ) ^ l.k * 17 * (8 : ℝ) ^ l.k) *
              l.L ^ ((1 / 2 - ε / 32) + 2 * (E0 + 5))) := by rw [← hadd, Real.rpow_neg hLpos.le]; field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
        _ ≤ l.L ^ (-(2 * (E0 + 5))) * l.L ^ ((l.k : ℝ) * (ε / 32)) := mul_le_mul_of_nonneg_left v.hR1a (by positivity)
        _ ≤ l.L ^ (-(2 * (E0 + 5))) * (l.J_aux + 1 : ℝ) ^ l.k := mul_le_mul_of_nonneg_left hJk_lo (by positivity)
    have hpartB : (24 : ℝ) ^ l.k * (17 * (8 * max (M0 : ℝ) 1) ^ l.k * Real.exp (-lamMin / 4)) ≤ T_R / 2 := by
      rw [hTR, div_div, le_div_iff₀ (by positivity)]
      have hlam_e : Real.exp (-lamMin / 4) ≤ Real.exp (-((1 / 8 : ℝ) * l.L ^ (ε / 8))) := Real.exp_le_exp.mpr (by linarith only [hlam_lo])
      have hadd : l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) * l.L ^ (2 * (E0 + 5)) = l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 2 * (E0 + 5)) := by rw [← Real.rpow_add hLpos]
      calc (24 : ℝ) ^ l.k * (17 * (8 * max (M0 : ℝ) 1) ^ l.k * Real.exp (-lamMin / 4)) * (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * 2)
          ≤ (24 : ℝ) ^ l.k * (17 * ((8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ))) * Real.exp (-((1 / 8 : ℝ) * l.L ^ (ε / 8)))) *
              (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hM0k (by norm_num)) hlam_e (Real.exp_nonneg _) (by positivity)) (by positivity)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) * (((2 * 9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 17 * (24 : ℝ) ^ l.k * 17 * (8 : ℝ) ^ l.k) *
              l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 2 * (E0 + 5))) * Real.exp (-((1 / 8 : ℝ) * l.L ^ (ε / 8)))) := by
            rw [← hadd, Real.rpow_neg hLpos.le]; field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
        _ ≤ l.L ^ (-(2 * (E0 + 5))) * (Real.exp ((1 / 8 : ℝ) * l.L ^ (ε / 8)) * Real.exp (-((1 / 8 : ℝ) * l.L ^ (ε / 8)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v.hR1b (Real.exp_nonneg _)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) := by rw [← Real.exp_add]; simp
    have hsum : (24 : ℝ) ^ l.k * (17 * (8 : ℝ) ^ l.k * (M0 : ℝ) / ((l.J_aux + 1 : ℝ) ^ l.k) +
        17 * (8 * max (M0 : ℝ) 1) ^ l.k * Real.exp (-lamMin / 4)) ≤ T_R := by rw [mul_add]; linarith only [hpartA, hpartB]
    exact le_min (hsum.trans hTR1) hsum
  have hM1 : (24 : ℝ) ^ l.k * 69696 * (l.L ^ l.A0) ^ 3 * (8 * max (M0 : ℝ) 1) ^ l.k * (pMin⁻¹ + l.Y ^ (-(1 / 10 : ℝ))) ≤
      min 1 ((l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 1496 * (l.L ^ l.A0) ^ 3)) := by
    set T_M : ℝ := (l.L ^ (-(E0 + 5)) / (3 * (2 : ℝ) ^ (2 * l.k))) ^ 2 / ((24 : ℝ) ^ l.k * 1496 * (l.L ^ l.A0) ^ 3)
    have hTM : T_M = l.L ^ (-(2 * (E0 + 5))) / (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 1496 * l.L ^ (3 * l.A0)) := by
      dsimp [T_M]; rw [div_pow, mul_pow, h16k, hsqE, hL3A, div_div]; norm_num; ring
    have hTM1 : T_M ≤ 1 := by
      rw [hTM, div_le_one (by positivity)]
      have he : l.L ^ (-(2 * (E0 + 5))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith only [hE0])
      have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
      have h24 : (1 : ℝ) ≤ (24 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
      have hprod : (1 : ℝ) ≤ (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k := by nlinarith only [h16, h24]
      nlinarith only [he, hprod, hL3A1]
    have hsum_inv : pMin⁻¹ + l.Y ^ (-(1 / 10 : ℝ)) ≤ 3 * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by
      have hp1 : pMin⁻¹ ≤ Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hpMin_ge
      have hY10 : l.Y ^ (-(1 / 10 : ℝ)) ≤ 2 * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by
        have h14 : (1 / 4 : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 2 := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          calc (4 : ℝ) ^ (1 / 10 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        calc l.Y ^ (-(1 / 10 : ℝ)) ≤ ((1 / 4 : ℝ) * Real.exp (5 * l.L ^ (ε / 8))) ^ (-(1 / 10 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hYlo (by norm_num)
          _ = (1 / 4 : ℝ) ^ (-(1 / 10 : ℝ)) * (Real.exp (5 * l.L ^ (ε / 8))) ^ (-(1 / 10 : ℝ)) :=
              Real.mul_rpow (by norm_num) (Real.exp_nonneg _)
          _ = (1 / 4 : ℝ) ^ (-(1 / 10 : ℝ)) * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := by rw [← Real.exp_mul]; congr 2; ring
          _ ≤ 2 * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8))) := mul_le_mul_of_nonneg_right h14 (Real.exp_nonneg _)
      linarith only [hp1, hY10]
    have hbd : (24 : ℝ) ^ l.k * 69696 * (l.L ^ l.A0) ^ 3 * (8 * max (M0 : ℝ) 1) ^ l.k * (pMin⁻¹ + l.Y ^ (-(1 / 10 : ℝ))) ≤ T_M := by
      rw [hTM, hL3A, le_div_iff₀ (by positivity)]
      have hadd : l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) * l.L ^ (3 * l.A0) * l.L ^ (3 * l.A0) * l.L ^ (2 * (E0 + 5)) =
          l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 6 * l.A0 + 2 * (E0 + 5)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      calc _ ≤ (24 : ℝ) ^ l.k * 69696 * l.L ^ (3 * l.A0) * ((8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ))) *
              (3 * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8)))) * (9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 1496 * l.L ^ (3 * l.A0)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hM0k (by positivity)) hsum_inv (by positivity) (by positivity)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) * (((9 * (16 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * 1496 * (24 : ℝ) ^ l.k * 69696 * (8 : ℝ) ^ l.k * 3) *
              l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 6 * l.A0 + 2 * (E0 + 5))) * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8)))) := by
            rw [← hadd, Real.rpow_neg hLpos.le]; field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
        _ ≤ l.L ^ (-(2 * (E0 + 5))) * (Real.exp ((1 / 2 : ℝ) * l.L ^ (ε / 8)) * Real.exp (-((1 / 2 : ℝ) * l.L ^ (ε / 8)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v.hM1 (Real.exp_nonneg _)) (by positivity)
        _ = l.L ^ (-(2 * (E0 + 5))) := by rw [← Real.exp_add]; simp
    exact le_min (hbd.trans hTM1) hbd
  exact qnx_local l G lam M0 hLA1 hY_big hpPos hp_ge hVlo hVhi hlam_p hlam_min hU1 hU2 hR1 hM1

set_option maxHeartbeats 2000000 in
lemma qh4_eps (l : GoldbachMod8bComp.Mod8bDynCfg) (G : GoldbachMod8bComp.Mod8bGrid) (lam : Fin l.k → ℝ)
    {pMax : ℕ} {ε x_ag δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br pMin lamMin : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (o : MinorSec6Asym l.k ε δ0 C_alpha C_beta A_pos C_exp E0 l.A0 c_crude C_rem C_br l.b.C_hat l.L)
    (hδ0 : 0 < δ0) (_hδ1 : δ0 ≤ 1) (_hCa : 0 ≤ C_alpha) (hCb : 0 ≤ C_beta) (hApos : 0 ≤ A_pos)
    (hCexp : 0 ≤ C_exp) (hE0 : 0 ≤ E0) (hA0 : 0 ≤ l.A0) (hc : 0 ≤ c_crude) (hCrem : 0 < C_rem) (hCbr : 0 < C_br)
    (hE0_eq : E0 = A_pos + 4 * C_exp + 2) (hA0_eq : l.A0 = E0 + 7)
    (hG : G = gridOf x_ag δ0)
    (hx16 : 16 ≤ x_ag) (hx_exp : Real.exp (l.L / 2) ≤ x_ag)
    (hh2x : (l.h : ℝ) ≤ 2 * x_ag) (hA2 : 2 ≤ l.A_box) (hB2 : 2 ≤ l.B_box)
    (hxA : x_ag ^ δ0 ≤ l.A_box) (hxB : x_ag ^ δ0 ≤ l.B_box) (hhAB : (l.h : ℝ) < l.A_box * l.B_box)
    (hR16 : 16 ≤ l.R) (hR_le : (l.R : ℝ) ≤ l.L ^ (1 / 2 - ε / 16)) (hR_α : l.L ^ (ε / 8) ≤ (l.R : ℝ))
    (hJ1_ge : l.L ^ (ε / 32) ≤ (l.J_aux + 1 : ℝ)) (hJ1_le : (l.J_aux + 1 : ℝ) ≤ 2 * l.L ^ (ε / 32))
    (hD1 : 1 ≤ l.D) (hYlo : (1 / 4 : ℝ) * Real.exp (5 * l.L ^ (ε / 8)) ≤ l.Y)
    (hYhi : l.Y ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)))
    (hDY_le : l.D * l.Y ≤ Real.exp (7 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)))
    (hDY_rpow : (l.D * l.Y) ^ (1 / (2 * (l.R : ℝ))) ≤ 2)
    (hVlo : ∀ i : Fin l.k, (1 / 8 : ℝ) ≤ l.P.V i) (hVhi : ∀ i : Fin l.k, l.P.V i ≤ 3)
    (hpMin_ge : Real.exp ((1 / 2 : ℝ) * l.L ^ (ε / 8)) ≤ pMin)
    (hp_ge : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), pMin ≤ (p.1 : ℝ))
    (hpMax_le : (pMax : ℝ) ≤ Real.exp (2 * l.L ^ (1 / 2 - ε / 8)))
    (hp_le : ∀ i : Fin l.k, ∀ p ∈ l.P.pool i, p ≤ pMax)
    (hPcard_le : ((∏ i : Fin l.k, (l.P.pool i).card : ℕ) : ℝ) ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 8)))
    (hlam_nn : ∀ i, 0 ≤ lam i) (hsep : ∀ i1 i2 : Fin l.k, i1 < i2 → 8 * lam i1 ≤ lam i2)
    (hcard_lam : ∀ i, ((l.P.pool i).card : ℝ) ≤ Real.exp (2 * lam i))
    (hlam_p : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), Real.exp (lam i) ≤ (p.1 : ℝ))
    (hlam_min : ∀ i, lamMin ≤ lam i) (hlam_lo : (1 / 2 : ℝ) * l.L ^ (ε / 8) ≤ lamMin)
    (hcV_bd : ∀ v ∈ l.physGoodV, ‖l.cV v‖ ≤ max C_alpha 1 * l.L ^ C_beta)
    (hRem_thm : ∀ (G' : GoldbachMod8bComp.Mod8bGrid) (cfg' : GoldbachMod8bComp.Mod8bDynCfg) (x_ag' : ℝ) (lam' : Fin cfg'.k → ℝ)
      {lamMin' sup_f' : ℝ} {pMax' : ℕ},
      let c := δ0 / 100; let h1 := x_ag' ^ (-(c / 5)); let h3 := x_ag' ^ (-(c / 10))
      16 ≤ x_ag' → (cfg'.h : ℝ) ≤ 2 * x_ag' → 2 ≤ cfg'.A_box → 2 ≤ cfg'.B_box →
      x_ag' ^ δ0 ≤ cfg'.A_box → x_ag' ^ δ0 ≤ cfg'.B_box → (cfg'.h : ℝ) < cfg'.A_box * cfg'.B_box →
      15 / (G'.N1 : ℝ) ≤ h1 → 1 / (G'.N2 : ℝ) ≤ h1 → 1 / (G'.N3 : ℝ) ≤ h3 →
      0 ≤ sup_f' → (∀ v ∈ cfg'.physGoodV, ‖cfg'.cV v‖ ≤ sup_f') →
      1 ≤ cfg'.L ^ cfg'.A0 → 1 ≤ cfg'.Y →
      (∀ i, 0 ≤ lam' i) → (∀ i1 i2 : Fin cfg'.k, i1 < i2 → 8 * lam' i1 ≤ lam' i2) →
      (∀ i, ((cfg'.P.pool i).card : ℝ) ≤ Real.exp (2 * lam' i)) →
      (∀ i, lamMin' ≤ lam' i) → (∀ i : Fin cfg'.k, ∀ p ∈ cfg'.P.pool i, p ≤ pMax') →
      10 * cfg'.D * cfg'.Y / (G'.N3 : ℝ) ≤ 1 / 16 →
      let Dmax : ℕ := ⌊8 * cfg'.D * cfg'.Y⌋₊ + 1; let Lmax : ℕ := ⌊cfg'.Y ^ (1 / 5 : ℝ)⌋₊
      let Pcard : ℕ := ∏ i : Fin cfg'.k, (cfg'.P.pool i).card
      let BndMax : ℕ := 4 * ((cfg'.J_aux + 1) ^ cfg'.k * Lmax * (⌈((Lmax * Dmax : ℕ) : ℝ)⌉₊ + 2) +
          2 ^ cfg'.k * ((cfg'.J_aux + 1) ^ cfg'.k * Pcard) ^ 2 * Pcard * (⌈((Dmax * pMax' ^ cfg'.k : ℕ) : ℝ)⌉₊ + 2))
      let BadMeas : ℝ := 2 * (((cfg'.J_aux + 1) ^ cfg'.k : ℕ) : ℝ) * (Lmax : ℝ) * cfg'.Y ^ (-(7 / 10 : ℝ)) +
          (2 ^ cfg'.k : ℝ) * 200 * (((cfg'.J_aux + 1) ^ cfg'.k : ℕ) : ℝ) ^ 2 * Real.exp (-(5 / 28 : ℝ) * lamMin')
      let Smax : ℝ := 2 * cfg'.D * (4 * cfg'.Y) ^ 2; let W1max : ℕ := 16 + ⌊10 * cfg'.D * cfg'.Y⌋₊ + 1
      ‖GoldbachQuasiRh.q2c (fun _ : cfg'.PhysState => cfg'.κ_J) cfg'.fD
          (GoldbachQuasiRh.q0k (fun _ : cfg'.PhysState => cfg'.κ_J) cfg'.TD cfg'.fD) -
       GoldbachQuasiRh.q2c (fun _ : cfg'.PhysState => cfg'.κ_J) cfg'.fD
          (GoldbachQuasiRh.q0k (fun _ : cfg'.PhysState => cfg'.κ_J) (GoldbachMod8bComp.q5q cfg' lam') cfg'.fD)‖ /
          (cfg'.A_box * cfg'.B_box) ≤
        2 * sup_f' ^ 2 * (1 + 88 * cfg'.L ^ cfg'.A0 * (cfg'.L ^ cfg'.A0) ^ 2) *
          (270 * BadMeas + 810 * ((BndMax : ℝ) / (G'.N3 : ℝ)) +
            8 * C_rem * cfg'.κ_J * (1 / cfg'.V_tot) * (Pcard : ℝ) ^ (cfg'.J_aux + 2) * ((2 * W1max + 1 : ℕ) : ℝ) *
              ((G'.N1 * G'.N2 * G'.N3 : ℕ) : ℝ) * Smax ^ 3 * (Smax ^ 2 * x_ag' ^ (-c) + h1 ^ 2 * h3 * x_ag' ^ (-(c / 10)))))
    (hBr_thm : ∀ (G' : GoldbachMod8bComp.Mod8bGrid) (cfg' : GoldbachMod8bComp.Mod8bDynCfg) (x_ag' : ℝ) (lam' : Fin cfg'.k → ℝ)
      {M0' pMax' : ℕ},
      let c := δ0 / 100; let h1 := x_ag' ^ (-(c / 5)); let h3 := x_ag' ^ (-(c / 10))
      16 ≤ x_ag' → (cfg'.h : ℝ) ≤ 2 * x_ag' → 2 ≤ cfg'.A_box → 2 ≤ cfg'.B_box →
      x_ag' ^ δ0 ≤ cfg'.A_box → x_ag' ^ δ0 ≤ cfg'.B_box → (cfg'.h : ℝ) < cfg'.A_box * cfg'.B_box →
      15 / (G'.N1 : ℝ) ≤ h1 → 1 / (G'.N2 : ℝ) ≤ h1 → 1 / (G'.N3 : ℝ) ≤ h3 →
      2 * cfg'.R * cfg'.k ≤ M0' → 1 ≤ cfg'.L ^ cfg'.A0 → 1 ≤ cfg'.Y →
      (∀ i : Fin cfg'.k, ∀ p ∈ cfg'.P.pool i, p ≤ pMax') →
      (GoldbachMod8bComp.q1c cfg' : ℝ) / (G'.N3 : ℝ) ≤ 1 / 64 →
      let Wbd : ℕ := GoldbachMod8bComp.q1c cfg'; let Pcard : ℕ := ∏ i : Fin cfg'.k, (cfg'.P.pool i).card
      let dMax : ℕ := pMax' ^ (cfg'.k * cfg'.J_aux); let Lmax : ℕ := ⌊cfg'.Y ^ (1 / 5 : ℝ)⌋₊
      let BndG : ℕ := 4 * ((cfg'.J_aux + 1) ^ cfg'.k * Lmax * (⌈((Lmax * dMax : ℕ) : ℝ) * 4096⌉₊ + 2) +
          2 ^ cfg'.k * ((cfg'.J_aux + 1) ^ cfg'.k * Pcard) ^ 2 * Pcard * (⌈((dMax * pMax' ^ cfg'.k : ℕ) : ℝ) * 4096⌉₊ + 2))
      let Smax : ℝ := (pMax' : ℝ) ^ ((2 * cfg'.R + 1) * cfg'.k * (cfg'.J_aux + 1))
      let Wtot : ℝ := ((((2 * Wbd + 1 : ℕ) : ℝ) ^ 2 * (Pcard : ℝ) ^ (cfg'.J_aux + 1)) ^ (2 * cfg'.R + 1)) *
          (cfg'.κ_J * (1 / cfg'.V_tot) ^ (2 * cfg'.R)) * ((1 + 8 * (cfg'.L ^ cfg'.A0) ^ 3) ^ (2 * cfg'.R))
      |GoldbachMod8bComp.qbg cfg' lam' / (cfg'.D * cfg'.Y * (cfg'.M : ℝ) * (cfg'.N : ℝ)) -
        (∑ σ : Equiv.Perm (Fin (GoldbachMod8bComp.q0y cfg')),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * GoldbachMod8bComp.q6h cfg' G' lam' M0' σ).re| ≤
        Wtot * (30 * ((2 * cfg'.R + 1 : ℝ) * (11000 * (Wbd : ℝ) * (1 / (G'.N1 : ℝ) + 1 / (G'.N2 : ℝ) + 1 / (G'.N3 : ℝ)) +
            (BndG : ℝ) / (G'.N3 : ℝ))) +
          8 * C_br * ((G'.N1 * G'.N2 * G'.N3 : ℕ) : ℝ) * Smax ^ 3 * (Smax ^ 2 * x_ag' ^ (-c) + h1 ^ 2 * h3 * x_ag' ^ (-(c / 10))))) :
    ‖GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) / (l.D : ℂ)‖ ≤
      (1 / 2 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by
  have hL100 : 100 ≤ l.L := o.hL100
  have hL2 : 2 ≤ l.L := by linarith only [hL100]
  have hL1 : 1 ≤ l.L := by linarith only [hL100]
  have hLpos : 0 < l.L := by linarith only [hL100]
  have hLA1 : 1 ≤ l.L ^ l.A0 := Real.one_le_rpow hL1 hA0
  have hY_big : 4 * (l.L ^ l.A0) ^ 5 ≤ l.Y := by
    have h5 : (l.L ^ l.A0) ^ 5 = l.L ^ (5 * l.A0) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    rw [h5]; linarith only [hYlo, o.hY_big]
  have hY1 : 1 ≤ l.Y := by have : (1 : ℝ) ≤ (l.L ^ l.A0) ^ 5 := one_le_pow₀ hLA1; linarith only [this, hY_big]
  have hpPos : 0 < pMin := lt_of_lt_of_le (Real.exp_pos _) hpMin_ge
  set M0 : ℕ := 2 * l.R * l.k
  set lam1 : ℝ := (1 / 2 : ℝ) * l.L ^ (ε / 8)
  set Δ : ℝ := 8 / pMin
  set sup_f : ℝ := max C_alpha 1 * l.L ^ C_beta
  set C0 : ℝ := 2 * (2 * c_crude + E0 + 5)
  set κ0 : ℕ := ⌈C0 * (2 * (l.R : ℝ) * Real.log l.L) / lam1⌉₊
  have hlam1 : 0 < lam1 := by dsimp [lam1]; positivity
  have hM01 : 1 ≤ M0 := by dsimp [M0]; have := l.hk; nlinarith only [hR16, this]
  have hM0_le : (M0 : ℝ) ≤ l.L ^ (1 / 2 - ε / 32) := by
    dsimp [M0]; push_cast
    calc 2 * (l.R : ℝ) * (l.k : ℝ) ≤ 2 * l.L ^ (1 / 2 - ε / 16) * (l.k : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (by norm_num)) (Nat.cast_nonneg _)
      _ = 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 16) := by ring
      _ ≤ l.L ^ (1 / 2 - ε / 32) := o.hM0_le
  have hmaxM0 : max (M0 : ℝ) 1 = (M0 : ℝ) := max_eq_left (by exact_mod_cast hM01)
  have hnB_le : (GoldbachMod8bComp.q0y l : ℝ) ≤ l.L := by
    unfold GoldbachMod8bComp.q0y; push_cast
    have hγρ : l.L ^ (ε / 32) ≤ l.L ^ (1 / 2 - ε / 16) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h1 : (l.k : ℝ) * ((l.J_aux : ℝ) + 1) ≤ 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 16) :=
      calc _ ≤ (l.k : ℝ) * (2 * l.L ^ (ε / 32)) := mul_le_mul_of_nonneg_left hJ1_le (Nat.cast_nonneg _)
        _ ≤ (l.k : ℝ) * (2 * l.L ^ (1 / 2 - ε / 16)) := mul_le_mul_of_nonneg_left (by linarith only [hγρ]) (Nat.cast_nonneg _)
        _ = 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 16) := by ring
    have h2 : 2 * (l.R : ℝ) * (l.k : ℝ) ≤ 2 * (l.k : ℝ) * l.L ^ (1 / 2 - ε / 16) := by
      have := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ 2 * (l.k : ℝ)); linarith only [this]
    linarith only [h1, h2, o.hnB_le]
  have hq1c_le : ((GoldbachMod8bComp.q1c l : ℕ) : ℝ) ≤ Real.exp (9 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) := by
    unfold GoldbachMod8bComp.q1c; push_cast
    have hfl := Nat.floor_le (by have := l.D_pos; have := l.Y_pos; positivity : (0 : ℝ) ≤ 82000 * (l.R : ℝ) * l.D * l.Y)
    have hR1 : (1 : ℝ) ≤ (l.R : ℝ) := by exact_mod_cast (by omega : 1 ≤ l.R)
    have hDY1 : 1 ≤ l.D * l.Y := by nlinarith only [hD1, hY1]
    have hk1 : (1 : ℝ) ≤ (l.k : ℝ) := by exact_mod_cast l.hk
    have hpref : 82032 * (l.R : ℝ) ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) :=
      calc 82032 * (l.R : ℝ) ≤ 82032 * l.L ^ (1 / 2 - ε / 16) := mul_le_mul_of_nonneg_left hR_le (by norm_num)
        _ ≤ Real.exp (2 * l.L ^ (1 / 2 - 3 * ε / 32)) := o.hWbd_pref
        _ ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hk1, Real.rpow_nonneg hLpos.le (1 / 2 - 3 * ε / 32)])
    calc (⌊82000 * (l.R : ℝ) * l.D * l.Y⌋₊ : ℝ) + 32 ≤ (82032 * (l.R : ℝ)) * (l.D * l.Y) := by nlinarith only [hfl, hR1, hDY1]
      _ ≤ Real.exp (2 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) * Real.exp (7 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) :=
          mul_le_mul hpref hDY_le (by positivity) (by positivity)
      _ = Real.exp (9 * (l.k : ℝ) * l.L ^ (1 / 2 - 3 * ε / 32)) := by rw [← Real.exp_add]; congr 1; ring
  have hsup2_LA3 : 2 * sup_f ^ 2 * (1 + 88 * l.L ^ l.A0 * (l.L ^ l.A0) ^ 2) ≤ Real.exp (l.L ^ (1 - ε / 8)) := by
    have h3A : l.L ^ l.A0 * (l.L ^ l.A0) ^ 2 = l.L ^ (3 * l.A0) := by
      rw [show l.L ^ l.A0 * (l.L ^ l.A0) ^ 2 = (l.L ^ l.A0) ^ (3 : ℕ) by ring, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have h3A1 : 1 ≤ l.L ^ (3 * l.A0) := Real.one_le_rpow hL1 (by linarith only [hA0])
    have hsup2 : sup_f ^ 2 = (max C_alpha 1) ^ 2 * l.L ^ (2 * C_beta) := by
      dsimp [sup_f]; rw [mul_pow, ← Real.rpow_natCast (l.L ^ C_beta) 2, ← Real.rpow_mul hLpos.le]; congr 2; push_cast; ring
    rw [hsup2, mul_assoc 88, h3A]
    calc 2 * ((max C_alpha 1) ^ 2 * l.L ^ (2 * C_beta)) * (1 + 88 * l.L ^ (3 * l.A0))
        ≤ 2 * ((max C_alpha 1) ^ 2 * l.L ^ (2 * C_beta)) * (89 * l.L ^ (3 * l.A0)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h3A1]) (by positivity)
      _ = 2 * (max C_alpha 1) ^ 2 * 89 * (l.L ^ (2 * C_beta) * l.L ^ (3 * l.A0)) := by ring
      _ = 2 * (max C_alpha 1) ^ 2 * 89 * l.L ^ (2 * C_beta + 3 * l.A0) := by rw [← Real.rpow_add hLpos]
      _ ≤ Real.exp (l.L ^ (1 - ε / 8)) := o.hsup2_LA3
  have hconst_env : ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * (1 + l.L ^ A_pos) * l.L ≤ Real.exp (l.L ^ (1 - ε / 8)) := by
    have h1 : 1 ≤ l.L ^ A_pos := Real.one_le_rpow hL1 hApos
    calc _ ≤ ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * (2 * l.L ^ A_pos) * l.L :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)) hLpos.le
      _ = 2 * ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * (l.L ^ A_pos * l.L ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * ((10 : ℝ) ^ (13 : ℕ)) * (1 + C_rem + C_br) * l.L ^ (A_pos + 1) := by rw [← Real.rpow_add hLpos]
      _ ≤ Real.exp (l.L ^ (1 - ε / 8)) := o.hconst_env
  have hBad_le := qoj_eps l hε0 o hCb hA0 hJ1_le hYlo hlam_lo
  have hxag_beat : Real.exp (20 * l.L ^ (1 - ε / 8)) ≤ x_ag ^ (δ0 / 1000) := by
    have h1 : 20 * l.L ^ (1 - ε / 8) ≤ (δ0 / 2000) * l.L := by
      have h := o.hxag_beat; rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hδ0] at h; linarith only [h]
    calc Real.exp (20 * l.L ^ (1 - ε / 8)) ≤ Real.exp ((l.L / 2) * (δ0 / 1000)) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = (Real.exp (l.L / 2)) ^ (δ0 / 1000) := Real.exp_mul _ _
      _ ≤ x_ag ^ (δ0 / 1000) := Real.rpow_le_rpow (Real.exp_nonneg _) hx_exp (by positivity)
  have hqnf := qnf_eps l G ε x_ag δ0 (pMax := pMax) (C_rem := C_rem) (C_br := C_br)
    (E0 := E0) (A_pos := A_pos) (sup_f := sup_f) (lamMin := lamMin)
    hε0 hε1 hL2 hE0 hApos (by dsimp [sup_f]; positivity) hCrem hCbr hδ0 hLA1 hY1 hD1 hVlo
    hG hx16 (by simpa only [Real.rpow_one] using o.hL_exp)
    hJ1_le hR_le hDY_le hq1c_le hpMax_le hPcard_le hsup2_LA3 o.hsub_env hconst_env hBad_le hxag_beat
  dsimp only at hqnf
  rcases hqnf with ⟨h10DY_N3, hWbd_N3, hRem_rhs, hBr_rhs⟩
  have hgp := gridOf_props hx16 hδ0; rw [← hG] at hgp
  rcases hgp with ⟨hN1_le, hN2_le, hN3_le, _, _, _, _⟩
  have hRem := (hRem_thm G l x_ag lam (lamMin' := lamMin) (sup_f' := sup_f) (pMax' := pMax)
    hx16 hh2x hA2 hB2 hxA hxB hhAB hN1_le hN2_le hN3_le (by dsimp [sup_f]; positivity) hcV_bd
    hLA1 hY1 hlam_nn hsep hcard_lam hlam_min hp_le h10DY_N3).trans hRem_rhs
  have hBr := (hBr_thm G l x_ag lam (M0' := M0) (pMax' := pMax)
    hx16 hh2x hA2 hB2 hxA hxB hhAB hN1_le hN2_le hN3_le le_rfl hLA1 hY1 hp_le hWbd_N3).trans hBr_rhs
  have hOp := qkw_eps l G lam (M0 := M0) hε0 o hE0 hA0 hA0_eq hLA1 hY1 hY_big
    hYlo hYhi hM01 hM0_le hJ1_ge hpMin_ge hp_ge hVlo hVhi hlam_p hlam_min hlam_lo
  have hκ : (C0 * (2 * (l.R : ℝ) * Real.log l.L)) / lam1 ≤ (κ0 : ℝ) ∧
      (1 ≤ κ0 → ((κ0 : ℝ) * (2 * Real.log (max (GoldbachMod8bComp.q0y l : ℝ) 1) +
        2 * (c_crude + (E0 + 5)) * Real.log l.L)) + Real.log (κ0 : ℝ) ≤ 2 * (l.R : ℝ) * Real.log l.L) := by
    have hlog1 : 1 ≤ Real.log l.L := by
      rw [Real.le_log_iff_exp_le hLpos]; linarith only [Real.exp_one_lt_d9, hL100]
    have hlog_rpow : Real.log l.L ≤ (16 / ε) * l.L ^ (ε / 16) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (ε / 16))
      rw [Real.log_rpow hLpos] at h1
      have h2 : 0 < ε / 16 := by linarith
      have := (le_div_iff₀' h2).mpr (by linarith : (ε / 16) * Real.log l.L ≤ l.L ^ (ε / 16))
      rwa [div_eq_mul_inv, show (ε / 16)⁻¹ = 16 / ε by field_simp [hε0.ne'], mul_comm] at this
    have hdom : (2 * (2 * c_crude + E0 + 5) * (2 * (l.R : ℝ) * Real.log l.L) / lam1 + 1) *
        ((2 + 2 * (c_crude + (E0 + 5))) * Real.log l.L + 1) ≤ 2 * (l.R : ℝ) * Real.log l.L := by
      have hj : 1 ≤ 2 * (l.R : ℝ) * Real.log l.L / lam1 := by
        rw [one_le_div hlam1]; dsimp [lam1]; nlinarith only [hR_α, hlog1, Real.rpow_nonneg hLpos.le (ε / 8)]
      have c3 : 2 * (2 * c_crude + E0 + 5) * (2 * (l.R : ℝ) * Real.log l.L) / lam1 + 1 ≤
          (2 * (2 * c_crude + E0 + 5) + 1) * (2 * (l.R : ℝ) * Real.log l.L / lam1) := by rw [mul_div_assoc]; nlinarith only [hj]
      have c4 : (2 + 2 * (c_crude + (E0 + 5))) * Real.log l.L + 1 ≤ (3 + 2 * (c_crude + (E0 + 5))) * Real.log l.L := by nlinarith only [hlog1]
      have hle1 : (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * Real.log l.L / lam1 ≤ 1 := by
        rw [div_le_one hlam1]; dsimp [lam1]
        have hnn : 0 ≤ (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) := by positivity
        have d1 := mul_le_mul_of_nonneg_left hlog_rpow hnn
        have hrew : (32 / ε) * (2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * l.L ^ (ε / 16) =
            2 * ((2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * ((16 / ε) * l.L ^ (ε / 16))) := by ring
        linarith only [d1, o.hκ_dom, hrew]
      calc _ ≤ ((2 * (2 * c_crude + E0 + 5) + 1) * (2 * (l.R : ℝ) * Real.log l.L / lam1)) *
              ((3 + 2 * (c_crude + (E0 + 5))) * Real.log l.L) := mul_le_mul c3 c4 (by positivity) (by positivity)
        _ = (2 * (l.R : ℝ) * Real.log l.L) * ((2 * (2 * c_crude + E0 + 5) + 1) * (3 + 2 * (c_crude + (E0 + 5))) * Real.log l.L / lam1) := by ring
        _ ≤ (2 * (l.R : ℝ) * Real.log l.L) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = 2 * (l.R : ℝ) * Real.log l.L := mul_one _
    exact qng_local hL2 hE0 hc hlam1 (by omega) hnB_le hdom
  have hΔ_ge : ∀ (i : Fin l.k) (p : GoldbachQuasiRh.q01 l.P i), GoldbachQuasiRh.q00 l.P i p.1 ≤ Δ := fun i p => by
    unfold GoldbachQuasiRh.q00; dsimp [Δ]
    have hi : (1 / 8 : ℝ) * pMin ≤ l.P.V i * ((p.1 : ℝ) + 1) :=
      mul_le_mul (hVlo i) (by linarith only [hp_ge i p]) hpPos.le (by linarith only [hVlo i])
    calc 1 / (l.P.V i * ((p.1 : ℝ) + 1)) ≤ 1 / ((1 / 8 : ℝ) * pMin) := one_div_le_one_div_of_le (by positivity) hi
      _ = 8 / pMin := by field_simp [hpPos.ne']
  have h_small_q : 1 * ((GoldbachMod8bComp.q0y l : ℝ) ^ 2) * Δ ≤ Real.exp (-(lam1 / 2)) := by
    have hΔ_le : Δ ≤ 8 * Real.exp (-lam1) := by
      dsimp [Δ, lam1]; rw [Real.exp_neg, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hpMin_ge
    have hsq : l.L ^ (2 : ℕ) = l.L ^ (2 : ℝ) := (Real.rpow_natCast l.L 2).symm
    calc 1 * ((GoldbachMod8bComp.q0y l : ℝ) ^ 2) * Δ
        ≤ l.L ^ 2 * (8 * Real.exp (-lam1)) := by rw [one_mul]; exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnB_le 2) hΔ_le (by dsimp [Δ]; positivity) (by positivity)
      _ = (8 * l.L ^ (2 : ℝ)) * Real.exp (-lam1) := by rw [← hsq]; ring
      _ ≤ Real.exp ((1 / 4 : ℝ) * l.L ^ (ε / 8)) * Real.exp (-lam1) := mul_le_mul_of_nonneg_right o.hsmall_q (Real.exp_nonneg _)
      _ = Real.exp (-(lam1 / 2)) := by rw [← Real.exp_add]; congr 1; dsimp [lam1]; ring
  have h_half : Real.exp (-(lam1 / 2)) ≤ 1 / 2 := by
    have hlog2 : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h1 : Real.log 2 ≤ lam1 / 2 := by dsimp [lam1]; linarith only [hlog2, o.hLα4]
    calc Real.exp (-(lam1 / 2)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have h15 : (15 : ℝ) ≤ l.L ^ c_crude := by
    have h768 : (1 : ℝ) ≤ (768 : ℝ) ^ l.k := one_le_pow₀ (by norm_num)
    have hpow : (1 : ℝ) ≤ l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 3 * l.A0) := Real.one_le_rpow hL1 (by
      have : 0 ≤ 1 / 2 - ε / 32 := by linarith
      positivity)
    exact (by nlinarith only [h768, hpow] : (15 : ℝ) ≤ _).trans o.hCrude
  have hcrude : ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * (l.L ^ l.A0) ^ 3) ≤ l.L ^ c_crude := by
    have h3A : (l.L ^ l.A0) ^ 3 = l.L ^ (3 * l.A0) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have h3A1 : 1 ≤ l.L ^ (3 * l.A0) := Real.one_le_rpow hL1 (by linarith only [hA0])
    have hM0k : (8 * max (M0 : ℝ) 1) ^ l.k ≤ (8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) := by
      rw [hmaxM0, mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (M0 : ℝ) ^ l.k ≤ (l.L ^ (1 / 2 - ε / 32)) ^ l.k := pow_le_pow_left₀ (Nat.cast_nonneg _) hM0_le _
        _ = l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    have h768 : ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * ((8 : ℝ) ^ l.k) = (768 : ℝ) ^ l.k := by rw [← mul_pow, ← mul_pow]; norm_num
    rw [h3A]
    calc ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * (8 * max (M0 : ℝ) 1) ^ l.k * (17 + 1496 * l.L ^ (3 * l.A0))
        ≤ ((4 : ℝ) ^ l.k) * ((24 : ℝ) ^ l.k) * ((8 : ℝ) ^ l.k * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ))) * (1513 * l.L ^ (3 * l.A0)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM0k (by positivity)) (by linarith only [h3A1]) (by positivity) (by positivity)
      _ = ((4 : ℝ) ^ l.k * (24 : ℝ) ^ l.k * (8 : ℝ) ^ l.k) * 1513 * (l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ)) * l.L ^ (3 * l.A0)) := by ring
      _ = (768 : ℝ) ^ l.k * 1513 * l.L ^ ((1 / 2 - ε / 32) * (l.k : ℝ) + 3 * l.A0) := by rw [h768, ← Real.rpow_add hLpos]
      _ ≤ l.L ^ c_crude := o.hCrude
  have hq0 := qh0_local l G lam M0 κ0 hE0 hCexp hc (by dsimp [Δ]; positivity) hlam1 (by dsimp [sup_f]; positivity)
    (by nlinarith only [hD1, hY1]) hR16 hLA1 hY1 hVlo hVhi hΔ_ge hcV_bd o.hsup_le hDY_rpow
    h_small_q h_half hκ.1 le_rfl hκ.2 h15 hcrude hOp.1 hOp.2.1 hOp.2.2 hBr
  have hmain : ‖GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD) / (l.D : ℂ)‖ ≤
      (1 / 4 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by
    have hexp : 4 * C_exp - (E0 + 4) = (-A_pos - 1) - 5 := by rw [hE0_eq]; ring
    have hL5 : (4608 : ℝ) ≤ l.L ^ (5 : ℝ) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (100 : ℝ) ^ 5 ≤ l.L ^ 5 := pow_le_pow_left₀ (by norm_num) hL100 5; norm_num at this; linarith only [this]
    have hc2 : 1152 * l.L ^ (4 * C_exp - (E0 + 4)) ≤ (1 / 4 : ℝ) * l.L ^ (-A_pos - 1) := by
      rw [hexp, sub_eq_add_neg, Real.rpow_add hLpos, Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
        show 1152 * (l.L ^ (-A_pos - 1) / l.L ^ (5 : ℝ)) = (1152 / l.L ^ (5 : ℝ)) * l.L ^ (-A_pos - 1) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLpos.le _)
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]; linarith only [hL5]
    calc _ ≤ 1152 * (l.Y * (l.M : ℝ) * (l.N : ℝ)) * l.L ^ (4 * C_exp - (E0 + 4)) := hq0
      _ = ((l.M * l.N : ℕ) : ℝ) * l.Y * (1152 * l.L ^ (4 * C_exp - (E0 + 4))) := by push_cast; ring
      _ ≤ ((l.M * l.N : ℕ) : ℝ) * l.Y * ((1 / 4 : ℝ) * l.L ^ (-A_pos - 1)) := mul_le_mul_of_nonneg_left hc2 (by have := l.Y_pos; positivity)
      _ = (1 / 4 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by ring
  have herr : ‖(GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) -
      GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD)) / (l.D : ℂ)‖ ≤
      (1 / 4 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg l.D_pos.le]
    have hAB : l.A_box * l.B_box = l.D * (((l.M * l.N : ℕ) : ℝ) * l.Y) := by
      unfold GoldbachMod8bComp.Mod8bDynCfg.A_box GoldbachMod8bComp.Mod8bDynCfg.B_box; push_cast; ring
    have ha : 0 < ((l.M * l.N : ℕ) : ℝ) * l.Y := by have := l.Y_pos; have := Nat.mul_pos l.hM l.hN; positivity
    have hrew : ‖GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) -
          GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD)‖ / l.D =
        (‖GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) -
          GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD)‖ /
          (l.A_box * l.B_box)) * (((l.M * l.N : ℕ) : ℝ) * l.Y) := by
      rw [hAB, ← div_div, div_mul_cancel₀ _ ha.ne']
    rw [hrew]
    calc _ ≤ ((1 / 4 : ℝ) * l.L ^ (-A_pos - 1)) * (((l.M * l.N : ℕ) : ℝ) * l.Y) := mul_le_mul_of_nonneg_right hRem ha.le
      _ = (1 / 4 : ℝ) * ((l.M * l.N : ℕ) : ℝ) * l.Y * l.L ^ (-A_pos - 1) := by ring
  have hsplit : GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) / (l.D : ℂ) =
      (GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) l.TD l.fD) -
       GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD)) / (l.D : ℂ) +
      GoldbachQuasiRh.q2c (fun _ : l.PhysState => l.κ_J) l.fD
        (GoldbachQuasiRh.q0k (fun _ : l.PhysState => l.κ_J) (GoldbachMod8bComp.q5q l lam) l.fD) / (l.D : ℂ) := by ring
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith only [herr, hmain])

/- Part 4: Top-level `minor_arc_chowla_bound` -/

set_option maxHeartbeats 2000000 in
lemma cV_bound_local (cfg : GoldbachMod8bComp.Mod8bDynCfg) {Cα Cβ : ℝ} (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ)
    (hα : ∀ m ∈ Ioc cfg.M (2 * cfg.M), ‖cfg.α m‖ ≤ Cα)
    (hβ : ∀ n ∈ Ioc cfg.N (2 * cfg.N), ‖cfg.β n‖ ≤ Cβ) (v : cfg.PhysBaseV) :
    ‖cfg.cV v‖ ≤ Cα * Cβ := by
  unfold GoldbachMod8bComp.Mod8bDynCfg.cV; dsimp only
  split_ifs with hc
  · rw [norm_mul, Complex.norm_conj]; exact mul_le_mul (hα _ hc.2.2.2.1) (hβ _ hc.2.2.2.2) (norm_nonneg _) hCα
  · rw [norm_zero]; exact mul_nonneg hCα hCβ

/- Complete unconditional minor-arc closure for arbitrary `ε ∈ (0, 1)`, arbitrary `A_pos > 0`,
and arbitrary NON-ROUGH `β` bounded by `L^{C_beta}` and supported on numbers coprime to `h`. -/
set_option maxHeartbeats 2000000 in
theorem arc {δ0 : ℝ} (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1) {ε A_pos C_alpha C_beta : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hApos : 0 < A_pos) (hCa : 0 ≤ C_alpha) (hCb : 0 ≤ C_beta) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A0 : ℝ, 1 ≤ A0 ∧ ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H h M N : ℕ) (P : GoldbachQuasiRh.PrimePoolData k) (lam : Fin k → ℝ) (α β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → h ∣ H →
        (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (h : ℝ) →
        1 ≤ M → 1 ≤ N →
        (h : ℝ) / (Real.log (H : ℝ)) ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) → M * N ≤ 2 * h →
        (h : ℝ) ^ δ0 ≤ (M : ℝ) → (h : ℝ) ^ δ0 ≤ (N : ℝ) →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i ∧ P.V i ≤ 3) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        (∀ i : Fin k, (Real.log (H : ℝ)) ^ (ε / 8) ≤ lam i) →
        (∀ i1 i2 : Fin k, i1 < i2 → 8 * lam i1 ≤ lam i2) →
        (∀ i : Fin k, ((P.pool i).card : ℝ) ≤ Real.exp (2 * lam i)) →
        (∀ i : Fin k, ∀ p ∈ P.pool i, Real.exp (lam i) ≤ (p : ℝ)) →
        (∀ m ∈ Ioc M (2 * M), ‖α m‖ ≤ C_alpha) →
        (∀ m ∈ Ioc M (2 * M), α m ≠ 0 →
          m.Coprime h ∧ ∀ p ∈ m.primeFactors, ⌊Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 16))⌋₊ < p) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖minorSum P h M N α β j A0 (Real.log (H : ℝ))‖ ≤
          ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_pos) := by
  let C_exp : ℝ := C_beta + 1
  let E0 : ℝ := A_pos + 4 * C_exp + 2
  let A0 : ℝ := E0 + 7
  let k : ℕ := ⌈(32 / ε) * (2 * (E0 + 5) + 2)⌉₊ + 5
  let c_crude : ℝ := (k : ℝ) + 3 * A0 + 2
  have hk5 : 5 ≤ k := by dsimp [k]; omega
  have hk1 : 1 ≤ k := by omega
  have hCexp_nn : 0 ≤ C_exp := by dsimp [C_exp]; linarith
  have hE0_nn : 0 ≤ E0 := by dsimp [E0]; linarith
  have hA0_ge1 : 1 ≤ A0 := by dsimp [A0]; linarith
  have hc_crude_gt : (1 / 2 - ε / 32) * (k : ℝ) + 3 * A0 < c_crude := by
    dsimp [c_crude]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith only [hε0, this]
  have hR1a_exp : (1 / 2 - ε / 32) + 2 * (E0 + 5) < (k : ℝ) * (ε / 32) := by
    have hceil : (32 / ε) * (2 * (E0 + 5) + 2) ≤ (⌈(32 / ε) * (2 * (E0 + 5) + 2)⌉₊ : ℝ) := Nat.le_ceil _
    have hk_ge : (32 / ε) * (2 * (E0 + 5) + 2) ≤ (k : ℝ) := by dsimp [k]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right hk_ge (show 0 ≤ ε / 32 by linarith)
    rw [show (32 / ε) * (2 * (E0 + 5) + 2) * (ε / 32) = 2 * (E0 + 5) + 2 by field_simp [hε0.ne']] at hmul
    linarith
  obtain ⟨C_rem, hCrem, hRem_thm⟩ := GoldbachMod8bComp.qff (δ0 := δ0) hδ0 hδ1
  obtain ⟨C_br, hCbr, hBr_thm⟩ := GoldbachMod8bComp.qjj (δ0 := δ0) hδ0 hδ1
  obtain ⟨L0, hL0_100, hAsym⟩ := qne_eps (k := k) (ε := ε) (δ0 := δ0)
    (C_alpha := C_alpha) (C_beta := C_beta) (A_pos := A_pos) (C_exp := C_exp) (E0 := E0) (A0 := A0)
    (c_crude := c_crude) (C_rem := C_rem) (C_br := C_br) (C_hat := GoldbachMod8bComp.q4y.C_hat)
    hε0 hε1 hδ0 hCb hApos.le (by dsimp [C_exp]; linarith) hE0_nn (by linarith)
    hc_crude_gt hR1a_exp hCrem hCbr GoldbachMod8bComp.q4y.hC_hat
  let H₀ : ℕ := max 100 (⌈Real.exp (max L0 (max 1000 (2 / δ0)))⌉₊ + 1)
  refine ⟨k, hk1, A0, hA0_ge1, H₀, le_max_left _ _, ?_⟩
  intro H h M N P lam α β j hH hhdvd hh_lo hM1 hN1 hMN_lo hMN_hi hM_ge hN_ge
    hV_eq hV_bd hpool hlam_lo hsep hcard_lam hlam_p hα_bd hα_rough hβ_bd hβ_cop
  set L : ℝ := Real.log (H : ℝ)
  set Y : ℝ := (2 : ℝ) ^ j
  set Z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
  have hYpos : 0 < Y := by dsimp [Y]; positivity
  -- Case 1: jv j vanishes on all of prodSet P → minorSum = 0
  by_cases hex_jv : ∃ a0 ∈ prodSet P, GoldbachVaughan.jv j a0 ≠ 0
  · -- Case 2: Nonempty jv-support
    have hL_ge : max L0 (max 1000 (2 / δ0)) ≤ L := by
      have h1 : (⌈Real.exp (max L0 (max 1000 (2 / δ0)))⌉₊ : ℝ) < (H : ℝ) := by
        have : ⌈Real.exp (max L0 (max 1000 (2 / δ0)))⌉₊ + 1 ≤ H := (le_max_right _ _).trans hH
        exact_mod_cast (by omega : ⌈Real.exp (max L0 (max 1000 (2 / δ0)))⌉₊ < H)
      have h2 : Real.exp (max L0 (max 1000 (2 / δ0))) ≤ (H : ℝ) := (Nat.le_ceil _).trans h1.le
      calc max L0 (max 1000 (2 / δ0)) = Real.log (Real.exp (max L0 (max 1000 (2 / δ0)))) := (Real.log_exp _).symm
        _ ≤ Real.log (H : ℝ) := Real.log_le_log (Real.exp_pos _) h2
    have hL0_le : L0 ≤ L := (le_max_left _ _).trans hL_ge
    have hL1000 : 1000 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)
    have hLδ : 2 ≤ L * δ0 := (div_le_iff₀ hδ0).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge))
    have hLpos : 0 < L := by linarith only [hL1000]
    have hL1 : 1 ≤ L := by linarith only [hL1000]
    have hL2 : 2 ≤ L := by linarith only [hL1000]
    have hLA0_ge1 : 1 ≤ L ^ A0 := Real.one_le_rpow hL1 (by linarith only [hA0_ge1])
    have ho := hAsym L hL0_le
    -- h bounds: exp(L/2) ≤ h ≤ exp(L)
    have hh_ge_half : Real.exp (L / 2) ≤ (h : ℝ) := by
      have hH_eq : (H : ℝ) = Real.exp L := (Real.exp_log (by exact_mod_cast (by omega : 0 < H))).symm
      have h35 : L ^ (3 / 5 : ℝ) ≤ L / 2 := by
        have h4 : (2 : ℝ) ^ (5 : ℕ) ≤ L ^ (2 : ℕ) := by nlinarith only [hL1000]
        have h2 : (2 : ℝ) ≤ L ^ (2 / 5 : ℝ) := by
          have := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ 1 / 5 by norm_num)
          rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le] at this
          norm_num at this; exact this
        have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hLpos.le (3 / 5 : ℝ))
        rw [← Real.rpow_add hLpos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one] at hmul
        linarith
      calc Real.exp (L / 2) ≤ Real.exp (L - L ^ (3 / 5 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp L * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [sub_eq_add_neg, Real.exp_add]
        _ = (H : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [hH_eq]
        _ ≤ (h : ℝ) := hh_lo
    have hh1 : 1 ≤ h := by
      have : (1 : ℝ) ≤ (h : ℝ) := (Real.one_le_exp (by linarith)).trans hh_ge_half
      exact_mod_cast this
    have hh_le_expL : (h : ℝ) ≤ Real.exp L := by
      have hle : h ≤ H := Nat.le_of_dvd (by omega) hhdvd
      calc (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hle
        _ = Real.exp L := (Real.exp_log (by exact_mod_cast (by omega : 0 < H))).symm
    -- Y bounds from hex_jv
    have hY_bounds : (1 / 4 : ℝ) * Real.exp (5 * L ^ (ε / 8)) ≤ Y ∧
        Y ≤ Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := by
      obtain ⟨a0, ha0_mem, ha0_jv⟩ := hex_jv
      have ha0_v := GoldbachVaughan.q0v ha0_jv
      rw [prodSet_eq_image_q01] at ha0_mem
      obtain ⟨ta0, _, rfl⟩ := mem_image.mp ha0_mem
      have hlo : Real.exp ((k : ℝ) * L ^ (ε / 8)) ≤ ((∏ i : Fin k, (ta0 i).1 : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        calc Real.exp ((k : ℝ) * L ^ (ε / 8)) = (Real.exp (L ^ (ε / 8))) ^ k := Real.exp_nat_mul _ k
          _ = ∏ _i : Fin k, Real.exp (L ^ (ε / 8)) := by simp
          _ ≤ ∏ i : Fin k, ((ta0 i).1 : ℝ) := by gcongr with i _; exact (hpool i _ (ta0 i).2).2.1.le
      have hhi : ((∏ i : Fin k, (ta0 i).1 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := by
        rw [Nat.cast_prod]
        calc ∏ i : Fin k, ((ta0 i).1 : ℝ) ≤ ∏ _i : Fin k, Real.exp (L ^ (1 / 2 - ε / 8)) := by
              gcongr with i _; exact (hpool i _ (ta0 i).2).2.2
          _ = (Real.exp (L ^ (1 / 2 - ε / 8))) ^ k := by simp
          _ = Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := (Real.exp_nat_mul _ k).symm
      have h5k : Real.exp (5 * L ^ (ε / 8)) ≤ Real.exp ((k : ℝ) * L ^ (ε / 8)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk5) (by positivity))
      exact ⟨by linarith [ha0_v.2.2, hlo, h5k], by linarith [ha0_v.2.1, hhi]⟩
    have hYhi2 : Y ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - ε / 8)) :=
      hY_bounds.2.trans (Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) k, Real.rpow_nonneg hLpos.le (1 / 2 - ε / 8)]))
    have hY_big : 4 * (L ^ A0) ^ 5 ≤ Y := by
      have h5 : (L ^ A0) ^ 5 = L ^ (5 * A0) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      rw [h5]; linarith only [hY_bounds.1, ho.hY_big]
    have hY1 : 1 ≤ Y := by have : (1 : ℝ) ≤ (L ^ A0) ^ 5 := one_le_pow₀ hLA0_ge1; linarith only [this, hY_big]
    -- Parameter choices: J_aux, R_pow, D_cnt, pMin, pMax
    let J_aux : ℕ := ⌈L ^ (ε / 32)⌉₊
    let R_pow : ℕ := Nat.log 2 ⌊L ^ (1 / 2 - ε / 16)⌋₊
    let R : ℕ := 2 ^ R_pow
    let pMax : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 8))⌋₊
    let D_cnt : ℕ := ⌈(2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2⌉₊ + 2
    let pMin : ℝ := Real.exp (L ^ (ε / 8))
    let x_ag : ℝ := (h : ℝ)
    let G : GoldbachMod8bComp.Mod8bGrid := gridOf x_ag δ0
    have hJ1_ge : L ^ (ε / 32) ≤ (J_aux + 1 : ℝ) := (Nat.le_ceil _).trans (by linarith)
    have hJ_le_2 : (J_aux : ℝ) ≤ 2 * L ^ (ε / 32) := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ (ε / 32))).le; linarith only [this, ho.hLγ2]
    have hJ1_le : (J_aux + 1 : ℝ) ≤ 2 * L ^ (ε / 32) := by
      have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ (ε / 32))).le
      have h2 : (2 : ℝ) ≤ L ^ (ε / 32) := ho.hLγ2
      dsimp only [J_aux]; linarith only [hlt, h2]
    have hJ_le_L : (J_aux : ℝ) ≤ L := by
      have h1 : L ^ (ε / 32) ≤ L ^ (1 / 2 - 3 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith only [hJ_le_2, h1, ho.hD_cnt, hk1R, Real.rpow_nonneg hLpos.le (1 / 2 - 3 * ε / 32)]
    have hR_le : (R : ℝ) ≤ L ^ (1 / 2 - ε / 16) := by
      have hfl_pos : 1 ≤ ⌊L ^ (1 / 2 - ε / 16)⌋₊ := Nat.le_floor (by linarith only [ho.hLρ32])
      have h1 : R ≤ ⌊L ^ (1 / 2 - ε / 16)⌋₊ := Nat.pow_log_le_self 2 (by omega)
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hR_lo : L ^ (1 / 2 - ε / 16) / 4 ≤ (R : ℝ) := by
      have h1 : ⌊L ^ (1 / 2 - ε / 16)⌋₊ < 2 ^ (R_pow + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h1R : (⌊L ^ (1 / 2 - ε / 16)⌋₊ : ℝ) < 2 * (R : ℝ) := by
        have : ((⌊L ^ (1 / 2 - ε / 16)⌋₊ : ℕ) : ℝ) < ((2 ^ (R_pow + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at this; exact this
      have hfl := Nat.lt_floor_add_one (L ^ (1 / 2 - ε / 16))
      linarith only [h1R, hfl, ho.hLρ32]
    have hR16 : 16 ≤ R := by
      have h1 : (8 : ℝ) ≤ (R : ℝ) := by linarith only [hR_lo, ho.hLρ32]
      have h16 : (16 : ℝ) ≤ (R : ℝ) := by
        have hfl_ge : 32 ≤ ⌊L ^ (1 / 2 - ε / 16)⌋₊ := Nat.le_floor ho.hLρ32
        have hlog5 : 5 ≤ R_pow := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hpow : 2 ^ 5 ≤ R := Nat.pow_le_pow_right (by norm_num) hlog5
        exact_mod_cast (by omega : 16 ≤ R)
      exact_mod_cast h16
    have hR_α : L ^ (ε / 8) ≤ (R : ℝ) := by linarith only [hR_lo, ho.hR_α]
    have hDcnt_le_L : (D_cnt : ℝ) ≤ L := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2 ≤ 4 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have hnn : 0 ≤ (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) := by positivity
        nlinarith only [hlog2, hnn]
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2)).le
      have h1 : (1 : ℝ) ≤ L ^ (1 / 2 - 3 * ε / 32) := Real.one_le_rpow hL1 (by linarith)
      dsimp only [D_cnt]; push_cast; linarith only [hceil, hdiv, ho.hD_cnt, h1]
    have hp_le_pMax : ∀ i : Fin k, ∀ p ∈ P.pool i, p ≤ pMax := fun i p hp => Nat.le_floor (hpool i p hp).2.2
    have hpMax_le1 : (pMax : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 8)) := Nat.floor_le (Real.exp_nonneg _)
    have hpMax_le : (pMax : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) :=
      hpMax_le1.trans (Real.exp_le_exp.mpr (by linarith only [Real.rpow_nonneg hLpos.le (1 / 2 - ε / 8)]))
    have hPcard_le : ((∏ i : Fin k, (P.pool i).card : ℕ) : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - ε / 8)) := by
      have h1 : ∀ i : Fin k, (P.pool i).card ≤ pMax := fun i => by
        have hsub : P.pool i ⊆ Icc 1 pMax := fun p hp => mem_Icc.mpr ⟨(P.prime_mem i p hp).one_le, hp_le_pMax i p hp⟩
        exact (card_le_card hsub).trans (by simp)
      have h2 : ∏ i : Fin k, (P.pool i).card ≤ pMax ^ k :=
        (Finset.prod_le_prod fun i _ => h1 i).trans_eq (by simp)
      calc ((∏ i : Fin k, (P.pool i).card : ℕ) : ℝ) ≤ (pMax : ℝ) ^ k := by exact_mod_cast h2
        _ ≤ (Real.exp (L ^ (1 / 2 - ε / 8))) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hpMax_le1 k
        _ = Real.exp ((k : ℝ) * L ^ (1 / 2 - ε / 8)) := (Real.exp_nat_mul _ k).symm
        _ ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - ε / 8)) :=
            Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) k, Real.rpow_nonneg hLpos.le (1 / 2 - ε / 8)])
    have hpool_le_Z : ∀ i : Fin k, ∀ p ∈ P.pool i, p ≤ Z := fun i p hp =>
      Nat.le_floor ((hpool i p hp).2.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))))
    have h5Y_lt_Z : 5 * Y < (Z : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Real.exp (L ^ (1 / 2 - ε / 16)))
      have h1 : 5 * Y + 2 ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by linarith only [hY_bounds.2, ho.hZ_cut]
      linarith only [h1, hfl]
    have hpMax_D : ∀ (S : (i : Fin k) → Finset ℕ),
        (∀ i : Fin k, S i ⊆ P.pool i ∧ (S i).card = J_aux) →
        ((∏ i : Fin k, ∏ p ∈ S i, p : ℕ) : ℝ) < (2 : ℝ) ^ D_cnt := by
      intro S hS
      have hprod : ∏ i : Fin k, ∏ p ∈ S i, p ≤ pMax ^ (k * J_aux) := by
        have hper : ∀ i : Fin k, ∏ p ∈ S i, p ≤ pMax ^ J_aux := fun i =>
          (Finset.prod_le_prod fun p hp => hp_le_pMax i p ((hS i).1 hp)).trans_eq (by rw [prod_const, (hS i).2])
        calc ∏ i : Fin k, ∏ p ∈ S i, p ≤ ∏ _i : Fin k, pMax ^ J_aux := Finset.prod_le_prod fun i _ => hper i
          _ = (pMax ^ J_aux) ^ k := by simp
          _ = pMax ^ (k * J_aux) := by rw [← pow_mul, mul_comm]
      have h1 : ((∏ i : Fin k, ∏ p ∈ S i, p : ℕ) : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by
        have hadd : L ^ (ε / 32) * L ^ (1 / 2 - ε / 8) = L ^ (1 / 2 - 3 * ε / 32) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        calc ((∏ i : Fin k, ∏ p ∈ S i, p : ℕ) : ℝ) ≤ (pMax : ℝ) ^ (k * J_aux) := by exact_mod_cast hprod
          _ ≤ (Real.exp (L ^ (1 / 2 - ε / 8))) ^ (k * J_aux) := pow_le_pow_left₀ (Nat.cast_nonneg _) hpMax_le1 _
          _ = Real.exp (((k * J_aux : ℕ) : ℝ) * L ^ (1 / 2 - ε / 8)) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by
              apply Real.exp_le_exp.mpr; push_cast
              have hJ : (J_aux : ℝ) * L ^ (1 / 2 - ε / 8) ≤ 2 * L ^ (1 / 2 - 3 * ε / 32) :=
                calc _ ≤ (2 * L ^ (ε / 32)) * L ^ (1 / 2 - ε / 8) := mul_le_mul_of_nonneg_right hJ_le_2 (by positivity)
                  _ = 2 * L ^ (1 / 2 - 3 * ε / 32) := by rw [mul_assoc, hadd]
              have := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg (α := ℝ) k); linarith only [this]
      have h2 : Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) < (2 : ℝ) ^ D_cnt := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hceil := Nat.le_ceil ((2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2)
        have hlt : (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) < (D_cnt : ℝ) * Real.log 2 := by
          have hmul := (div_le_iff₀ hlog2).mp hceil
          dsimp only [D_cnt]; push_cast; nlinarith only [hmul, hlog2]
        calc Real.exp (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32))
            < Real.exp ((D_cnt : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hlt
          _ = (2 : ℝ) ^ D_cnt := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      exact h1.trans_lt h2
    have hlog2N : (Nat.log 2 (2 * N) : ℝ) ≤ 8 * L := by
      have h2N : (2 * N : ℕ) ≤ 4 * h := by have : N ≤ M * N := Nat.le_mul_of_pos_left N hM1; omega
      have hpow : (2 : ℝ) ^ Nat.log 2 (2 * N) ≤ 4 * Real.exp L :=
        (by exact_mod_cast (Nat.pow_log_le_self 2 (by omega : 2 * N ≠ 0)).trans h2N : (2 : ℝ) ^ Nat.log 2 (2 * N) ≤ 4 * (h : ℝ)).trans
          (by linarith only [hh_le_expL])
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_ne_zero L), Real.log_exp] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      nlinarith only [hlog, hlog2, hlog4, hL1000]
    -- Apply qf2_chowla!
    let cfgOf : ℕ → GoldbachMod8bComp.Mod8bDynCfg := fun D_idx =>
      { x := 16, h := h, k := k, M := M, N := N, J_aux := J_aux, R_pow := R_pow, D_idx := D_idx,
        hx := le_rfl, hh := hh1, hk := hk1, hM := hM1, hN := hN1, P := P,
        hV_eq := hV_eq, hPoolCopH := fun i p hp => (hpool i p hp).1,
        j := j, A0 := A0, L := L, hL := hL2,
        b := GoldbachMod8bComp.q4y, α := α, β := β }
    have hqf2 := qf2_chowla (J_aux := J_aux) (R_pow := R_pow) (D_cnt := D_cnt) (Z := Z)
      hh1 hk1 hM1 hN1 P hV_eq (fun i p hp => (hpool i p hp).1) α β j
      (A0 := A0) (L := L) (Cα := max C_alpha 1) (Cβ := L ^ C_beta) (pMin := pMin) (Vmin := 1 / 8)
      hL2 hLA0_ge1 (by positivity) (by positivity) (Real.exp_pos _) (by norm_num)
      hpool_le_Z h5Y_lt_Z hpMax_D hlog2N (fun i p hp => (hpool i p hp).2.1.le) (fun i => (hV_bd i).1)
      (fun m hm => (hα_bd m hm).trans (le_max_left _ _)) hβ_bd hα_rough hβ_cop
    dsimp only at hqf2
    -- Bound the reconstruction error via qkx_chowla
    have hrecon_le :
        16 * Y ^ 2 * ((((k * J_aux ^ 2 : ℕ) : ℝ) + ((k * J_aux : ℕ) : ℝ) * (2 * (k : ℝ) + 16 * L)) * (1 / (pMin * (1 / 8 : ℝ)))) *
          ((max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 *
            (4 * ((4 * ((M * N : ℕ) : ℝ) / Y) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
              ((4 * (M * N) : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 2) +
            (8 * (L ^ A0) ^ 2 * L ^ A0 / Y) * (88 * ((M * N : ℕ) : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3))) +
        16 * Y ^ 2 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) *
          ((max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 *
            (4 * ((4 * ((M * N : ℕ) : ℝ) / Y) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
              ((4 * (M * N) : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 2))) +
        11264 * ((k : ℝ) / (pMin * (1 / 8 : ℝ))) * ((M * N : ℕ) : ℝ) * Y * (max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 *
          ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 +
        45056 * (k : ℝ) * (max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 * ((M * N : ℕ) : ℝ) * Y *
          ((L ^ A0) ^ 2 * L ^ A0) * (1 + Real.log ((4 * (M * N) : ℕ) : ℝ)) ^ 3 / Real.sqrt pMin ≤
        (1 / 4 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos) := by
      have hMN1 : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM1 hN1
      have hpMin1 : 1 ≤ pMin := Real.one_le_exp (by positivity)
      have hY_le_MN : Y ≤ ((M * N : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : Real.exp (L / 2 - (A_pos + 5) * Real.log L) ≤ ((M * N : ℕ) : ℝ) := by
          have hpow : L ^ (A_pos + 5) = Real.exp ((A_pos + 5) * Real.log L) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
          calc Real.exp (L / 2 - (A_pos + 5) * Real.log L)
              = Real.exp (L / 2) / Real.exp ((A_pos + 5) * Real.log L) := Real.exp_sub _ _
            _ = Real.exp (L / 2) / L ^ (A_pos + 5) := by rw [hpow]
            _ ≤ (h : ℝ) / L ^ (A_pos + 5) := div_le_div_of_nonneg_right hh_ge_half (by positivity)
            _ ≤ ((M * N : ℕ) : ℝ) := hMN_lo
        have h2 : Real.exp (L / 16) ≤ ((M * N : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          have hexp_le : L / 4 ≤ L / 2 - (A_pos + 5) * Real.log L := by
            have hk_nn : 0 ≤ (k : ℝ) * L ^ (1 / 2 - ε / 8) := by positivity
            linarith only [ho.hY_MN, hk_nn, hL1000]
          calc Real.exp (L / 16) = (Real.exp (L / 4)) ^ (1 / 4 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
            _ ≤ (Real.exp (L / 2 - (A_pos + 5) * Real.log L)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.exp_nonneg _) (Real.exp_le_exp.mpr hexp_le) (by norm_num)
            _ ≤ ((M * N : ℕ) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.exp_nonneg _) h1 (by norm_num)
        have h3 : (k : ℝ) * L ^ (1 / 2 - ε / 8) ≤ L / 16 := by
          have hlog_nn : 0 ≤ (A_pos + 5) * Real.log L := mul_nonneg (by linarith) (Real.log_nonneg hL1)
          linarith only [ho.hY_MN, hlog_nn]
        exact hY_bounds.2.trans ((Real.exp_le_exp.mpr h3).trans h2)
      have hlog_4MN : 1 + Real.log (4 * ((M * N : ℕ) : ℝ)) ≤ 4 * L := by
        have h1 : 4 * ((M * N : ℕ) : ℝ) ≤ 8 * Real.exp L := by
          have : ((M * N : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hMN_hi
          linarith only [this, hh_le_expL]
        have hlog := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero L), Real.log_exp] at hlog
        have hlog8 : Real.log 8 ≤ 3 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        linarith only [hlog, hlog8, hL1000]
      have hsqrt_beat : (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2) *
          ((10 : ℝ) ^ (10 : ℕ)) * L ^ (3 * A0 + 6 + A_pos) ≤ Real.sqrt pMin := by
        have hsq : Real.sqrt pMin = Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8)) := by
          dsimp [pMin]; rw [← Real.exp_half]; ring_nf
        rw [hsq]
        have hL2Cb : (L ^ C_beta) ^ 2 = L ^ (2 * C_beta) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        have hL2Cb1 : 1 ≤ L ^ (2 * C_beta) := Real.one_le_rpow hL1 (by linarith)
        have h1 : 1 + (max C_alpha 1) ^ 2 * (L ^ C_beta) ^ 2 ≤ (1 + (max C_alpha 1) ^ 2) * L ^ (2 * C_beta) := by
          rw [hL2Cb]; nlinarith only [hL2Cb1]
        have hadd : L ^ (2 * C_beta) * L ^ (3 * A0 + 6 + A_pos) = L ^ (2 * C_beta + 3 * A0 + 6 + A_pos) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        calc _ ≤ (1 + (k : ℝ)) ^ 2 * ((1 + (max C_alpha 1) ^ 2) * L ^ (2 * C_beta)) * ((10 : ℝ) ^ (10 : ℕ)) * L ^ (3 * A0 + 6 + A_pos) := by gcongr
          _ = (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2) * ((10 : ℝ) ^ (10 : ℕ)) * (L ^ (2 * C_beta) * L ^ (3 * A0 + 6 + A_pos)) := by ring
          _ = (1 + (k : ℝ)) ^ 2 * (1 + (max C_alpha 1) ^ 2) * ((10 : ℝ) ^ (10 : ℕ)) * L ^ (2 * C_beta + 3 * A0 + 6 + A_pos) := by rw [hadd]
          _ ≤ Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8)) := ho.hRecon
      have hqkx := qkx_chowla (L := L) (Y := Y) (MN := ((M * N : ℕ) : ℝ)) (pMin := pMin)
        (Cα := max C_alpha 1) (Cβ := L ^ C_beta) (A0 := A0) (A_pos := A_pos) (k := k) (J_aux := J_aux)
        hL2 hY1 hMN1 hpMin1 (by positivity) (by positivity) hLA0_ge1 hApos.le hY_le_MN hlog_4MN hJ_le_L hsqrt_beat
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hqkx
    -- Apply qh4_eps to each D_idx ∈ range D_cnt
    have hper_D : ∀ D_idx ∈ range D_cnt,
        ‖GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
          (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
          ((cfgOf D_idx).D : ℂ)‖ ≤
        (1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos - 1) := by
      intro D_idx hDmem
      have hDlt : D_idx < D_cnt := mem_range.mp hDmem
      have hD1 : (1 : ℝ) ≤ (cfgOf D_idx).D := by
        unfold GoldbachMod8bComp.Mod8bDynCfg.D; dsimp only [cfgOf]; exact one_le_pow₀ (by norm_num)
      have hD_le : (cfgOf D_idx).D ≤ Real.exp (6 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by
        unfold GoldbachMod8bComp.Mod8bDynCfg.D; dsimp only [cfgOf]
        have h1 : (2 : ℝ) ^ D_idx ≤ (2 : ℝ) ^ D_cnt := pow_le_pow_right₀ (by norm_num) hDlt.le
        have hlog2 : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith only [Real.add_one_le_exp (1 : ℝ)]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2)).le
        have hexp_le : (D_cnt : ℝ) * Real.log 2 ≤ 6 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) := by
          have h1' : (1 : ℝ) ≤ L ^ (1 / 2 - 3 * ε / 32) := Real.one_le_rpow hL1 (by linarith)
          have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hmul : (⌈(2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤
              2 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) + Real.log 2 := by
            have := mul_le_mul_of_nonneg_right hceil hlog2_pos.le
            rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at this; exact this
          dsimp only [D_cnt]; push_cast; nlinarith only [hmul, hlog2, h1', hk1R]
        calc (2 : ℝ) ^ D_idx ≤ (2 : ℝ) ^ D_cnt := h1
          _ = Real.exp ((D_cnt : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          _ ≤ Real.exp (6 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := Real.exp_le_exp.mpr hexp_le
      have hDY_le : (cfgOf D_idx).D * (cfgOf D_idx).Y ≤ Real.exp (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by
        have hβ_le : L ^ (1 / 2 - ε / 8) ≤ L ^ (1 / 2 - 3 * ε / 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have hY_le' : (cfgOf D_idx).Y ≤ Real.exp ((k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) :=
          hY_bounds.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hβ_le (Nat.cast_nonneg _)))
        calc (cfgOf D_idx).D * (cfgOf D_idx).Y
            ≤ Real.exp (6 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) * Real.exp ((k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) :=
              mul_le_mul hD_le hY_le' (cfgOf D_idx).Y_pos.le (Real.exp_nonneg _)
          _ = Real.exp (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) := by rw [← Real.exp_add]; congr 1; ring
      have hDY_rpow : ((cfgOf D_idx).D * (cfgOf D_idx).Y) ^ (1 / (2 * ((cfgOf D_idx).R : ℝ))) ≤ 2 := by
        have hRpos : (0 : ℝ) < ((cfgOf D_idx).R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv : 7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) / (2 * ((cfgOf D_idx).R : ℝ)) ≤ Real.log 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32)) ≤ (1 / 4 : ℝ) * L ^ (1 / 2 - ε / 16) := by
            have hnn : 0 ≤ (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) := by positivity
            linarith only [ho.hR_DY, hnn]
          have h2 : (1 / 4 : ℝ) * L ^ (1 / 2 - ε / 16) ≤ ((cfgOf D_idx).R : ℝ) := by
            unfold GoldbachMod8bComp.Mod8bDynCfg.R; dsimp only [cfgOf]; linarith only [hR_lo]
          nlinarith only [h1, h2, hlog2, hRpos]
        calc ((cfgOf D_idx).D * (cfgOf D_idx).Y) ^ (1 / (2 * ((cfgOf D_idx).R : ℝ)))
            ≤ (Real.exp (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32))) ^ (1 / (2 * ((cfgOf D_idx).R : ℝ))) :=
              Real.rpow_le_rpow (by have := (cfgOf D_idx).D_pos; have := (cfgOf D_idx).Y_pos; positivity) hDY_le (by positivity)
          _ = Real.exp (7 * (k : ℝ) * L ^ (1 / 2 - 3 * ε / 32) / (2 * ((cfgOf D_idx).R : ℝ))) := by
              rw [← Real.exp_mul, mul_one_div]
          _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hdiv
          _ = 2 := Real.exp_log (by norm_num)
      have hx16 : 16 ≤ x_ag := by
        have h1 : (16 : ℝ) ≤ Real.exp (L / 2) := by
          have := Real.add_one_le_exp (L / 2); linarith only [this, hL1000]
        exact h1.trans hh_ge_half
      have hxδ_ge2 : 2 ≤ x_ag ^ δ0 := by
        have h1 : Real.exp (L / 2 * δ0) ≤ x_ag ^ δ0 := by
          rw [Real.exp_mul]
          exact Real.rpow_le_rpow (Real.exp_nonneg _) hh_ge_half hδ0.le
        linarith only [Real.add_one_le_exp (L / 2 * δ0), hLδ, h1]
      have hxA : x_ag ^ δ0 ≤ (cfgOf D_idx).A_box := by
        unfold GoldbachMod8bComp.Mod8bDynCfg.A_box; dsimp only [cfgOf]
        have hD1' : (1 : ℝ) ≤ (2 : ℝ) ^ D_idx := one_le_pow₀ (by norm_num)
        have hDY1 : 1 ≤ (2 : ℝ) ^ D_idx * (2 : ℝ) ^ j := by nlinarith only [hD1', hY1]
        have : (M : ℝ) ≤ (2 : ℝ) ^ D_idx * (2 : ℝ) ^ j * (M : ℝ) := by nlinarith only [hDY1, Nat.cast_nonneg (α := ℝ) M]
        exact hM_ge.trans this
      have hxB : x_ag ^ δ0 ≤ (cfgOf D_idx).B_box := hN_ge
      have hhAB : ((cfgOf D_idx).h : ℝ) < (cfgOf D_idx).A_box * (cfgOf D_idx).B_box := by
        unfold GoldbachMod8bComp.Mod8bDynCfg.A_box GoldbachMod8bComp.Mod8bDynCfg.B_box; dsimp only [cfgOf]
        have hY_gt : L ^ (A_pos + 5) < Y := by
          have h1 : L ^ (A_pos + 5) ≤ (L ^ A0) ^ 5 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A0, E0, C_exp]; linarith)
          linarith only [h1, hY_big, Real.rpow_pos_of_pos hLpos (A_pos + 5)]
        have hMNc : (M : ℝ) * (N : ℝ) = ((M * N : ℕ) : ℝ) := by push_cast; rfl
        have h1 : (h : ℝ) < Y * ((M * N : ℕ) : ℝ) := by
          have hpos : 0 < (h : ℝ) / L ^ (A_pos + 5) := div_pos (Nat.cast_pos.mpr hh1) (Real.rpow_pos_of_pos hLpos _)
          calc (h : ℝ) = L ^ (A_pos + 5) * ((h : ℝ) / L ^ (A_pos + 5)) := by field_simp [(Real.rpow_pos_of_pos hLpos _).ne']
            _ < Y * ((h : ℝ) / L ^ (A_pos + 5)) := mul_lt_mul_of_pos_right hY_gt hpos
            _ ≤ Y * ((M * N : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hMN_lo hYpos.le
        have h2 : Y * ((M * N : ℕ) : ℝ) ≤ (2 : ℝ) ^ D_idx * Y * (M : ℝ) * (N : ℝ) := by
          rw [← hMNc]; have hMNnn : 0 ≤ (M : ℝ) * (N : ℝ) := by positivity
          have hD1' : (1 : ℝ) ≤ (2 : ℝ) ^ D_idx := one_le_pow₀ (by norm_num)
          have : Y ≤ (2 : ℝ) ^ D_idx * Y := by nlinarith only [hD1', hYpos]
          nlinarith only [this, hMNnn]
        exact h1.trans_le h2
      have hpMin_ge : Real.exp ((1 / 2 : ℝ) * L ^ (ε / 8)) ≤ pMin :=
        Real.exp_le_exp.mpr (by linarith only [Real.rpow_nonneg hLpos.le (ε / 8)])
      have hlam_min : ∀ i, L ^ (ε / 8) ≤ lam i := hlam_lo
      have hlam_lo' : (1 / 2 : ℝ) * L ^ (ε / 8) ≤ L ^ (ε / 8) := by linarith only [Real.rpow_nonneg hLpos.le (ε / 8)]
      have hcV_bd : ∀ v ∈ (cfgOf D_idx).physGoodV, ‖(cfgOf D_idx).cV v‖ ≤ max C_alpha 1 * L ^ C_beta := fun v _ =>
        cV_bound_local (cfgOf D_idx) (by positivity) (by positivity)
          (fun m hm => (hα_bd m hm).trans (le_max_left _ _)) hβ_bd v
      exact qh4_eps (cfgOf D_idx) G lam (pMax := pMax) (ε := ε) (x_ag := x_ag) (δ0 := δ0)
        (C_alpha := C_alpha) (C_beta := C_beta) (A_pos := A_pos) (C_exp := C_exp) (E0 := E0)
        (c_crude := c_crude) (C_rem := C_rem) (C_br := C_br) (pMin := pMin) (lamMin := L ^ (ε / 8))
        hε0 hε1 ho hδ0 hδ1 hCa hCb hApos.le hCexp_nn hE0_nn (by linarith)
        (by dsimp [c_crude]; linarith) hCrem hCbr rfl rfl rfl hx16 hh_ge_half (by dsimp [x_ag, cfgOf]; linarith)
        (hxδ_ge2.trans hxA) (hxδ_ge2.trans hxB) hxA hxB hhAB hR16 hR_le hR_α hJ1_ge hJ1_le
        hD1 hY_bounds.1 hYhi2 hDY_le hDY_rpow (fun i => (hV_bd i).1) (fun i => (hV_bd i).2)
        hpMin_ge (fun i p => (hpool i p.1 p.2).2.1.le) hpMax_le hp_le_pMax hPcard_le
        (fun i => (Real.rpow_nonneg hLpos.le _).trans (hlam_lo i)) hsep hcard_lam
        (fun i p => hlam_p i p.1 p.2) hlam_min hlam_lo' hcV_bd hRem_thm hBr_thm
    -- Combine hqf2 + hrecon_le + ∑ D_idx, hper_D
    have hsumD_le :
        ‖∑ D_idx ∈ range D_cnt,
          GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
            (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
            ((cfgOf D_idx).D : ℂ)‖ ≤
        (1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos) := by
      have hL_mul : L * L ^ (-A_pos - 1) = L ^ (-A_pos) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]; congr 1; ring
      calc _ ≤ ∑ D_idx ∈ range D_cnt,
              ‖GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
                (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
                ((cfgOf D_idx).D : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _D_idx ∈ range D_cnt, ((1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos - 1)) := sum_le_sum hper_D
        _ = (D_cnt : ℝ) * ((1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos - 1)) := by simp
        _ ≤ L * ((1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos - 1)) :=
            mul_le_mul_of_nonneg_right hDcnt_le_L (by positivity)
        _ = (1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * (L * L ^ (-A_pos - 1)) := by ring
        _ = (1 / 2 : ℝ) * ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos) := by rw [hL_mul]
    have htri : ‖minorSum P h M N α β j A0 L‖ ≤
        ‖minorSum P h M N α β j A0 L -
          ∑ D_idx ∈ range D_cnt,
            GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
              (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
              ((cfgOf D_idx).D : ℂ)‖ +
        ‖∑ D_idx ∈ range D_cnt,
          GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
            (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
            ((cfgOf D_idx).D : ℂ)‖ := by
      have := norm_add_le (minorSum P h M N α β j A0 L -
        ∑ D_idx ∈ range D_cnt,
          GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
            (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
            ((cfgOf D_idx).D : ℂ))
        (∑ D_idx ∈ range D_cnt,
          GoldbachQuasiRh.q2c (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).fD
            (GoldbachQuasiRh.q0k (fun _ : (cfgOf D_idx).PhysState => (cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD) /
            ((cfgOf D_idx).D : ℂ))
      rwa [sub_add_cancel] at this
    have hnn_rhs : 0 ≤ ((M * N : ℕ) : ℝ) * Y * L ^ (-A_pos) := by positivity
    linarith only [htri, hqf2, hrecon_le, hsumD_le, hnn_rhs]
  · -- Trivial case: jv j vanishes everywhere on prodSet P
    push Not at hex_jv
    have h0 : minorSum P h M N α β j A0 L = 0 := by
      unfold minorSum ramareEnergy majSumGen; dsimp only
      have h1 : (∑ a ∈ prodSet P, ∑ b ∈ prodSet P, (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          ∑ q ∈ Icc (-((⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1 : ℕ) : ℤ)) (((⌊((4 * M * N + h : ℕ) : ℝ) / Y⌋₊ + 1 : ℕ) : ℤ)),
            ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
              if (h : ℤ) - (m * n : ℤ) = (a : ℤ) * q ∧ (h : ℤ) - (r * s : ℤ) = (b : ℤ) * q then
                α m * star (α r) * β n * star (β s) else 0) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun _ _ => by simp [hex_jv a ha]
      have h2 : (∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
            (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
            α m * star (α r) * β n * star (β s) *
            GoldbachMod8aComp.q5f_comp h A0 L Y ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
          sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp [hex_jv a ha]
      rw [h1, h2]; ring
    rw [h0, norm_zero]
    have hLnn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by have : 100 ≤ H := (le_max_left _ _).trans hH; omega : 1 ≤ H))
    positivity

end ReflectedWindow.Minor
