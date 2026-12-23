import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S26Kronecker
import Conjectures.PaperProblems.SerreTorsionUniform.S47Intersection

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Frobenius.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Matrix Modular NumberField IsDedekindDomain Finset
  Real Module
open scoped MatrixGroups Classical

namespace Serre.SmallImagePoint

variable {p : ℕ} [Fact p.Prime] (S : SmallImagePoint p) {n : ℕ}

section Prime

variable {S} {l d : ℕ} (hl : l.Prime)
include hl

theorem jInvariant_moebiusAct_ne (good : ¬l ∣ S.badModulus) (small : l ≤ p ^ 2) (Q : S.conjugates)
    {B} (hB : B ∈ heckeReps l) : jInvariant (moebiusAct B Q) ≠ jInvariant S.P := fun eq ↦ by

  have link : IsIsogenousInDegree l (jInvariant Q) (jInvariant S.P) := by
    simpa only [det_of_mem_heckeReps hB, eq] using! (isIsogeny_moebiusAct hB Q).isIsogenousInDegree
  obtain ⟨linked, k, eq⟩ := exists_eq_sq_mul_isogenyDegree link
  obtain rfl : k = 1 := Nat.isUnit_iff.1 (hl.squarefree k ⟨_, by rw [eq, sq]⟩)
  obtain rfl : l = S.isogenyDegree Q := by simpa using eq
  exact good (dvd_of_mul_left_dvd (HasSmallIsogeny.dvd_badModulus ⟨linked, small⟩))

variable {O : ValuationSubring ℂ} (l_lt : O.valuation l < 1) (unit : O.valuation S.badModulus = 1)
include l_lt unit

theorem valuation_sum_sub_heckeSum_le {Q : (S.levelField S.badModulus →ₐ[ℚ] ℂ) → S.conjugates}
    {Y : _ → MatMod S.badModulus} (conj : ∀ τ, S.levelConjugate τ = evalAt (Y τ) (Q τ)) (f) :
    O.valuation (∑ τ, S.levelConjugate τ f - ∑ τ, ∑ B ∈ heckeReps l,
      evalAt (reduce _ B * Y τ) (moebiusAct B (Q τ)) f) ≤ O.valuation l := by

  have := Fact.mk hl
  let powers := ∑ τ, S.levelConjugate τ f ^ l
  rw [← sub_add_sub_cancel _ powers]
  refine O.valuation.map_add_le ?fermat ?kronecker
  case fermat =>
    exact valuation_sum_sub_sum_pow_le l_lt
      (fun τ ↦ (S.isIsogenousImage_levelConjugate le_rfl τ).apply_mem unit f)
      (trace_eq_sum_embeddings (K := ℚ) ℂ)
  case kronecker =>
    rw [← sum_sub_distrib]
    refine O.valuation.map_sum_le fun τ _ ↦ ?_
    rw [conj]
    exact valuation_pow_sub_heckeSum_le l_lt unit (S.jInvariant_conjugate_mem _ unit) _ f.2

theorem dividesProd_prime (le : l ≤ d) (small : l ≤ p ^ 2) :
    O.DividesProd l (S.congruentDifferences d O) := by

  choose σ Q Y hY conj using S.exists_isGaloisMatrix_of_embedding (N := S.badModulus)

  let E := S.levelField S.badModulus →ₐ[ℚ] ℂ
  let x : E ⊕ E × heckeReps l → _ :=
    Sum.elim S.levelConjugate fun (τ, B) ↦ evalAt (reduce _ B * Y τ) (moebiusAct B (Q τ))
  let sign : E ⊕ E × heckeReps l → ℂ := Sum.elim 1 (-1)
  have images : ∀ i, S.IsIsogenousImage d (x i)
    | .inl τ => S.isIsogenousImage_levelConjugate (hl.one_le.trans le) τ
    | .inr (τ, B) => ⟨hY τ, isIsogeny_moebiusAct B.2 _, by simpa [det_of_mem_heckeReps B.2]⟩

  have good : ¬l ∣ S.badModulus := (O.valuation.map_natCast_eq_one_iff hl l_lt).1 unit
  have eq_iff : ∀ i, i = .inl (S.levelField _).val ↔ x i = evalAt 1 S.P
    | .inl τ => by simp [x, S.eq_val_iff]
    | .inr (τ, B) => iff_of_false Sum.inr_ne_inl fun eq ↦
        have j_eq : jInvariant (moebiusAct B (Q τ)) = jInvariant S.P := by
          simpa [x] using congr($eq ⟨_, jFunction_mem_arithmeticForms⟩)
        jInvariant_moebiusAct_ne hl good small (Q τ) B.2 j_eq

  have congruence (f) : O.valuation (∑ i, sign i * x i f) ≤ O.valuation l := by
    have sum_eq : ∑ i, sign i * x i f = ∑ τ, S.levelConjugate τ f -
        ∑ τ, ∑ B ∈ heckeReps l, evalAt (reduce _ B * Y τ) (moebiusAct B (Q τ)) f := by
      simp [sign, x, E, Fintype.sum_prod_type, ← sum_attach (heckeReps l), sub_eq_add_neg]
    rw [sum_eq]
    exact valuation_sum_sub_heckeSum_le hl l_lt unit conj f

  simpa [sign] using dividesProd_of_sum_le unit images eq_iff one_ne_zero congruence

end Prime

theorem sq_le_referenceHeight (hn : 100 ≤ n) (hnp : n ^ 4 ≤ p) :
    (n ^ 2 : ℝ) ≤
      10 ^ 43 * S.referenceHeight * (finrank ℚ S.lambdaField + n * S.smallIsogenyCount) := by

  let a : ℝ := finrank ℚ S.lambdaField + n * S.smallIsogenyCount
  let N := primorial (n ^ 2)
  have chebyshev : (n ^ 2 / 10 : ℝ) ≤ log N :=
    calc (n ^ 2 / 10 : ℝ) ≤ Chebyshev.theta (n ^ 2) := Chebyshev.sq_div_ten_le_theta (mod_cast hn)
      _ = log N := by rw [Chebyshev.theta_eq_log_primorial, ← Nat.cast_pow, Nat.floor_natCast]

  have pos : 0 < n := by omega
  have le_p : (1 ^ 2 * n ^ 2) ^ 2 ≤ p := by simpa [← pow_mul]
  have special (Q) (_ : S.HasSmallIsogeny Q) (V) (carries : CarriesLine V) :
      HasCommonMultipleOfHeightLE S.badModulus (S.isogenousDifferences Q V (n ^ 2))
        (10 ^ 40 * S.referenceHeight * n) := by
    simpa using S.hasCommonMultipleOfHeightLE_isogenousDifferences (pow_pos pos 2) one_pos le_p Q
      carries (W := n) pos
      (fun isogeny _ ↦ by simpa using! Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 isogeny.1.ne'))
      fun _ le ↦ by grw [← le, ← hnp, one_pow, one_mul, ← pow_mul, ← pow_add]
  have multiple : HasCommonMultipleOfHeightLE S.badModulus (S.congruentDifferences (n ^ 2))
      (10 ^ 40 * S.referenceHeight * (12 * a)) := by
    convert S.hasCommonMultipleOfHeightLE_congruentDifferences (pow_pos pos 2) one_pos le_p
      (by positivity [S.referenceHeight_nonneg]) special using 1
    push_cast
    ring

  have ord_le (v : HeightOneSpectrum (𝓞 ℚ)) : (v.ord (N : ℚ) : ℝ) ≤ v.ord (v.p : ℚ) := by
    grw [v.ord_natCast, v.ord_p, (squarefree_primorial _).natFactorization_le_one,
      Nat.cast_one, mul_one]
  have intersection : primeAverage (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ v.ord (N : ℚ)) ≤
      10 ^ 40 * S.referenceHeight * (12 * a) + 1 * log S.badModulus := by
    refine multiple.primeAverage_le
      ((HeightOneSpectrum.hasFiniteSupport_ord (R := 𝓞 ℚ) (N : ℚ)).subset
        fun _ => mt fun hz => by simp [hz]) zero_le_one (by simpa only [one_mul])
      fun v O hO unit pos ↦ ?_

    set l := v.p
    have le : l ≤ n ^ 2 := v.prime_p.dvd_primorial_iff.1 <|
      by_contra fun not_dvd ↦ by simp [N, v.ord_natCast_of_not_dvd not_dvd] at pos
    have small : l ≤ p ^ 2 := by grw [le, ← hnp, ← Nat.le_self_pow four_ne_zero n]
    have divides : O.DividesProd l (S.congruentDifferences (n ^ 2) O) :=
      dividesProd_prime v.prime_p hO.valuation_p_lt_one unit le small
    exact ⟨l, ord_le v, by simpa⟩
  have bad_le : log S.badModulus ≤ S.referenceHeight * a :=
    calc log S.badModulus ≤ S.referenceHeight :=
          le_add_of_nonneg_left (by positivity [absLogHeight₁_nonneg (jInvariant S.P)])
      _ ≤ S.referenceHeight * a := le_mul_of_one_le_right S.referenceHeight_nonneg <|
          le_add_of_le_of_nonneg (mod_cast finrank_pos) (by positivity)
  calc (n ^ 2 : ℝ) ≤ 10 * log N := by linarith only [chebyshev]
    _ ≤ 10 * (10 ^ 40 * S.referenceHeight * (12 * a) + log S.badModulus) := by
        grw [← primeAverage_ord_natCast (K := ℚ) N, intersection, one_mul]
    _ ≤ 10 ^ 43 * S.referenceHeight * a := by
        linarith only [bad_le, log_natCast_nonneg S.badModulus]

end Serre.SmallImagePoint
