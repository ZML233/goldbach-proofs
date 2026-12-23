import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S01DivisorBound
import Conjectures.PaperProblems.SerreTorsionUniform.S44Frobenius
import Conjectures.PaperProblems.SerreTorsionUniform.S50Reduction
import Conjectures.PaperProblems.SerreTorsionUniform.S51RootDiscriminant

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Main.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Modular NumberField Real Module

namespace Serre

variable {p k : ℕ} [Fact p.Prime] {A : ℝ}

theorem SmallImagePoint.logRadical_le (S : SmallImagePoint p) :
    logRadical S.lambda ≤ log S.badModulus := by

  refine truncatedCount_le_log_of_p_dvd (NeZero.ne _) fun v hv ↦ by_contra fun good ↦
    not_and_or.2 hv ?_
  obtain ⟨O, hO⟩ := v.valuationRing.exists_liesOver (L := ℂ)
  have unit := hO.valuation_natCast_eq_one_iff.2 good
  simpa only [← hO.valuation_algebraMap_eq_one_iff, map_sub, map_one, S.map_lambda]
    using valuation_modularLambda (S.valuation_twelve unit) (S.jInvariant_mem unit)

theorem absLogHeight₁_legendreJ_le {K : Type} [Field K] [NumberField K] (l : K) :
    absLogHeight₁ (legendreJ l) ≤ 13 * absLogHeight₁ l + 300 := by
  grw [legendreJ, absLogHeight₁_div_le, absLogHeight₁_mul_le, absLogHeight₁_pow, absLogHeight₁_pow,
    absLogHeight₁_add_le, absLogHeight₁_sub_le, absLogHeight₁_mul_le, absLogHeight₁_sub_le]
  simp only [absLogHeight₁_pow, absLogHeight₁_one, absLogHeight₁_ofNat, Nat.cast_ofNat]
  linarith [log_le_self (x := 256) (by norm_num), log_le_self (x := 2) (by norm_num)]

namespace SmallImagePoint

variable (S : SmallImagePoint p)

theorem smallIsogenyCount_mul_le {x : ℝ} (large : exp (2 ^ 135) ≤ x) (hp : x ^ 448 = p)
    (card_le : S.conjugates.card ≤ x ^ 112) :
    (1 + S.smallIsogenyCount) * (1 + log p) ^ 5 ≤ x ^ 56 / 10 ^ 51 := by

  have hx : 10 ^ 30 ≤ x := by linarith [add_one_le_exp (2 ^ 135)]
  have pos : 0 < x := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 128 := ⟨_, rfl⟩
  have constant_le : (e : ℝ) ^ 2 ^ e ≤ x := by
    have base_le : e ≤ exp e := by linarith [add_one_le_exp (e : ℝ)]
    grw [base_le, ← exp_nat_mul, ← large]
    norm_num [he]
  have few (d : ℕ) (le : d ≤ p ^ 2) : d.divisors.card ≤ x ^ 8 := by
    have d_le : d ≤ (x ^ 7) ^ e := by grw [le, Nat.cast_pow, ← hp, he, ← pow_mul, ← pow_mul]
    grw [Nat.card_divisors_le_mul_of_le_pow (by omega) (by positivity) d_le, constant_le,
      ← pow_succ']
  have count_le : S.smallIsogenyCount ≤ x ^ 46 := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
    grw [S.smallIsogenyCount_pow_le few, card_le, ← pow_mul, ← pow_mul, ← pow_add]
  have log_le : 1 + log p ≤ x ^ 2 / 10 ^ 11 := by
    grw [← hp, log_pow, log_le_self pos.le, Nat.cast_ofNat]
    linarith [show 10 ^ 30 * x ≤ x * x by gcongr]
  calc _ ≤ (x ^ 46 + x ^ 46) * (x ^ 2 / 10 ^ 11) ^ 5 := by
        gcongr
        exact one_le_pow₀ (by linarith)
    _ ≤ _ := by linarith [pow_pos pos 56]

structure IsScale (k : ℕ) : Prop where
  pow_le : k ^ 8 ≤ p

  finrank_le : (finrank ℚ S.lambdaField : ℝ) ≤ k ^ 2 / 10 ^ 50

  count_le : (1 + S.smallIsogenyCount) * (1 + log p) ^ 5 ≤ k / 10 ^ 50

namespace IsScale

variable {S} (hk : S.IsScale k)
include hk

theorem one_add_count_le : (1 + S.smallIsogenyCount : ℝ) ≤ k / 10 ^ 50 := by
  grw [← hk.count_le, ← log_natCast_nonneg p]
  simp

theorem log_pow_le : (1 + log p) ^ 5 ≤ k / 10 ^ 50 := by
  grw [← hk.count_le, ← S.smallIsogenyCount.cast_nonneg]
  simp

theorem ten_pow_le : (10 ^ 50 : ℝ) ≤ k := by
  linarith [hk.one_add_count_le, S.smallIsogenyCount.cast_nonneg (α := ℝ)]

theorem mul_finrank_le : (1 + log p) * finrank ℚ S.lambdaField ≤ p / 10 ^ 50 := by
  have log_le : 1 + log p ≤ k := by
    linarith [hk.log_pow_le, hk.ten_pow_le,
      le_self_pow₀ (a := 1 + log p) (n := 5) (by simp [log_natCast_nonneg]) (by simp)]
  calc _ ≤ (k * (k ^ 2 / 10 ^ 50) : ℝ) := by grw [log_le, hk.finrank_le]
    _ = k ^ 3 / 10 ^ 50 := by ring
    _ ≤ _ := by
        grw [pow_le_pow_right₀ (by linarith [hk.ten_pow_le]) (by norm_num : 3 ≤ 8), ← hk.pow_le,
          Nat.cast_pow]

theorem le_referenceHeight_div : k ≤ S.referenceHeight / 100 := by

  have large := hk.ten_pow_le
  have size_nonneg := S.referenceHeight_nonneg
  have n_ge : 100 ≤ k ^ 2 := (Nat.le_self_pow two_ne_zero k).trans' (by rify; linarith)
  refine le_of_mul_le_mul_right (a := (k : ℝ) ^ 3) ?_ (by positivity)
  calc (k * k ^ 3 : ℝ) = (k ^ 2) ^ 2 := by ring
    _ ≤ 10 ^ 43 * S.referenceHeight * (finrank ℚ S.lambdaField + k ^ 2 * S.smallIsogenyCount) := by
        simpa only [Nat.cast_pow] using
          S.sq_le_referenceHeight n_ge (by simpa [← pow_mul] using hk.pow_le)
    _ ≤ 10 ^ 43 * S.referenceHeight * (k ^ 2 * (k / 10 ^ 50)) := by
        grw [← hk.one_add_count_le, hk.finrank_le, div_le_self (by positivity) (by norm_num),
          mul_one_add]
    _ ≤ _ := by linarith [show 0 ≤ S.referenceHeight * k ^ 3 by positivity]

theorem mul_log_badModulus_le : (1 + log p) * log S.badModulus ≤ S.referenceHeight / 1000 := by

  have size_nonneg := S.referenceHeight_nonneg
  calc _ ≤ 12 * ((1 + S.smallIsogenyCount) * (1 + log p) ^ 5) +
          (1 + log p) * finrank ℚ S.lambdaField / p * (79 * S.referenceHeight) := by
        grw [S.log_badModulus_le, ← show 2 ≤ 5 by norm_num]
        · exact le_of_eq (by ring)
        · simp [log_natCast_nonneg]
    _ ≤ 12 * (k / 10 ^ 50) + p / 10 ^ 50 / p * (79 * S.referenceHeight) := by
        grw [hk.count_le, hk.mul_finrank_le]
    _ = 12 * (k / 10 ^ 50) + 79 / 10 ^ 50 * S.referenceHeight := by field [NeZero.ne p]
    _ ≤ _ := by linarith [hk.le_referenceHeight_div]

theorem log_rootDiscr_le_referenceHeight :
    log (rootDiscr S.lambdaField) ≤ S.referenceHeight / 100 := by

  have size_nonneg := S.referenceHeight_nonneg
  have log_nonneg := log_natCast_nonneg p
  have pos : (0 : ℝ) < k := by linarith [hk.ten_pow_le]
  have degree_le : (finrank ℚ S.lambdaField : ℝ) ≤ p := by nlinarith [hk.mul_finrank_le]
  have wild_le : (1 + Nat.log 2 (finrank ℚ S.lambdaField) : ℝ) ≤ 2 * (1 + log p) := by
    grw [natLog_le_logb, logb, Nat.cast_ofNat, degree_le, ← log_two_gt_d9]
    · norm_num
      linarith
    · exact_mod_cast finrank_pos
  calc log (rootDiscr S.lambdaField)
      ≤ 12 * 10 ^ 40 * (k ^ 2 / 10 ^ 50 / k ^ 2 + 12 * (k / 10 ^ 50) / k) * S.referenceHeight +
          2 * (1 + log p) * log S.badModulus := by
        grw [S.log_rootDiscr_le (mod_cast pos) hk.pow_le, wild_le, hk.finrank_le]
        gcongr
        linarith [hk.one_add_count_le]
    _ = 156 / 10 ^ 10 * S.referenceHeight + 2 * ((1 + log p) * log S.badModulus) := by field
    _ ≤ _ := by linarith [hk.mul_log_badModulus_le]

theorem lt_absLogHeight₁_lambda :
    3 * (logRadical S.lambda + log (rootDiscr S.lambdaField)) + k < absLogHeight₁ S.lambda := by

  have bad_le : log S.badModulus ≤ S.referenceHeight / 1000 :=
    (le_mul_of_one_le_left (by positivity) (by linarith [log_natCast_nonneg p])).trans
      hk.mul_log_badModulus_le
  have height_le : S.referenceHeight ≤
      13 * absLogHeight₁ S.lambda + 300 + k / 10 ^ 50 + log S.badModulus := by
    grw [referenceHeight, ← S.map_legendreJ_lambda, absLogHeight₁_map, absLogHeight₁_legendreJ_le,
      hk.log_pow_le]
  calc _ ≤ S.referenceHeight / 20 := by

        linarith [S.logRadical_le, hk.log_rootDiscr_le_referenceHeight, hk.le_referenceHeight_div,
          S.referenceHeight_nonneg]
    _ < _ := by linarith [hk.le_referenceHeight_div, hk.ten_pow_le]

end IsScale

theorem exists_isScale (large : exp (2 ^ 135) ≤ A) (hp : A ^ 448 * S.conjugates.card ^ 4 ≤ p) :
    ∃ k, S.IsScale k ∧ A * √(finrank ℚ S.lambdaField) ≤ k := by

  have hA : 10 ^ 30 ≤ A := by linarith [add_one_le_exp (2 ^ 135)]
  have degree_le := S.finrank_le
  set d := S.conjugates.card
  have one_le : 1 ≤ d := by grind [finrank_pos (R := ℚ) (M := S.lambdaField)]
  set D := finrank ℚ S.lambdaField
  obtain ⟨x, hx, root⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ^ 448 = p :=
    ⟨_, by positivity, rpow_inv_natCast_pow p.cast_nonneg (by norm_num)⟩
  have root_le : A ^ 112 * d ≤ x ^ 112 :=
    le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (by linarith)
  have A_le : A ≤ x := le_of_pow_le_pow_left₀ (n := 112) (by norm_num) hx <|
    (le_mul_of_one_le_right (by positivity) (mod_cast one_le)).trans root_le
  have d_le : d ≤ x ^ 112 :=
    (le_mul_of_one_le_left d.cast_nonneg (one_le_pow₀ (by linarith))).trans root_le

  have error_le : 2 * (A * √D) ≤ x ^ 56 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (2 * (A * √D)) ^ 2 ≤ 64 * A ^ 2 * d := by
          grw [mul_pow, mul_pow, sq_sqrt D.cast_nonneg, degree_le]
          exact le_of_eq (by push_cast; ring)
      _ ≤ A ^ 110 * A ^ 2 * d := by
          gcongr
          linarith [le_self_pow₀ (a := A) (n := 110) (by linarith) (by simp)]
      _ ≤ (x ^ 56) ^ 2 := by grw [← pow_add, root_le, ← pow_mul]

  let k := ⌊x ^ 56⌋₊
  have le_k : x ^ 56 / 2 < k := Nat.div_two_lt_floor (one_le_pow₀ (by linarith))
  have error_le_k : A * √D ≤ k := by linarith
  refine ⟨k, ⟨?pow, ?degree, ?count⟩, error_le_k⟩
  case pow =>
    rify
    calc (k ^ 8 : ℝ) ≤ (x ^ 56) ^ 8 := by
          gcongr
          exact Nat.floor_le (by positivity)
      _ = (p : ℝ) := by rw [← pow_mul, root]
  case degree =>
    have mul_le : (10 ^ 30) ^ 2 * D ≤ (k : ℝ) ^ 2 := by
      grw [← error_le_k, mul_pow, sq_sqrt D.cast_nonneg, hA]
    linarith [D.cast_nonneg (α := ℝ)]
  case count =>
    calc _ ≤ x ^ 56 / 10 ^ 51 := S.smallIsogenyCount_mul_le (large.trans A_le) root d_le
      _ ≤ k / 10 ^ 50 := by linarith [k.cast_nonneg (α := ℝ)]

end SmallImagePoint

def AbcBound (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    absLogHeight₁ x ≤ 3 * (logRadical x + log (rootDiscr F)) + A * √(finrank ℚ F)

theorem hasLargeImage_of_abcBound {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} [W.IsElliptic] (hW : ¬W.HasComplexMultiplication) (abc : AbcBound A)
    (large : exp (2 ^ 135) ≤ A) (hp : A ^ 448 * finrank ℚ F ^ 4 ≤ p) : HasLargeImage W p := by

  by_contra small
  have hA : 10 ^ 30 ≤ A := by linarith [add_one_le_exp (2 ^ 135)]
  have one_le : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have mul_le : (10 ^ 30 * finrank ℚ F : ℝ) ≤ p := by
    grw [← hp, hA, ← le_self_pow₀ one_le four_ne_zero, ← le_self_pow₀ (by linarith) (by norm_num)]
  obtain ⟨S, card_le⟩ := exists_smallImagePoint (by rify; linarith) (by rify; linarith) hW small
  obtain ⟨k, scale, error_le⟩ := S.exists_isScale large (by grw [card_le, hp])
  refine scale.lt_absLogHeight₁_lambda.not_ge ?_
  grw [abc S.lambdaField S.lambda S.lambda_ne.1 S.lambda_ne.2, error_le]

end Serre
