import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S47Intersection
import Conjectures.PaperProblems.SerreTorsionUniform.S52SmallIsogenyReflection

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/RootDiscriminant.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Modular NumberField IsDedekindDomain.HeightOneSpectrum Real Module
open scoped MatrixGroups

namespace Serre.SmallImagePoint

variable {p : ℕ} [Fact p.Prime] (S : SmallImagePoint p)

open Matrix Finset in

theorem HasSmallIsogeny.hasCommonMultipleOfHeightLE {S : SmallImagePoint p} {Q}
    (hQ : S.HasSmallIsogeny Q) {k : ℕ} (hk : 0 < k) (le_p : k ^ 8 ≤ p)
    (W) (carries : CarriesLine W) :
    HasCommonMultipleOfHeightLE S.badModulus (S.isogenousDifferences Q W 1)
      (12 * (10 ^ 40 * S.referenceHeight / k)) := by

  set c : ℝ := 10 ^ 40 * S.referenceHeight / k
  have c_nonneg : 0 ≤ c := by positivity [S.referenceHeight_nonneg]
  set Z := reduce p (S.isogenyGenerator Q)
  have each {V} (carries : CarriesLine V) (singular : Z ∈ V → Z.det = 0) :
      HasCommonMultipleOfHeightLE S.badModulus (S.isogenousDifferences Q V 1) c := by

    set e := S.isogenyDegree Q
    have pow_le {i} (hi : i ≤ 4) : (k ^ 2) ^ i ≤ p := by grw [hi, ← pow_mul, le_p]
    have sq_le : (k ^ 2) ^ 2 ≤ p := pow_le (by norm_num)
    have of_mem (isogeny : S.IsIsogenous Q) (mem : Z ∈ V) : (k ^ 2) ^ 1 ≤ e :=
      (pow_le (by norm_num)).trans (le_isogenyDegree isogeny (singular mem))
    have of_le (_ : S.IsIsogenous Q) (le : p ≤ e) : (k ^ 2) ^ 3 ≤ e :=
      (pow_le (by norm_num)).trans le
    simpa using S.hasCommonMultipleOfHeightLE_isogenousDifferences (d := 1) (g := k) (W := 1)
      one_pos hk (le_p := by simpa using sq_le) Q carries le_rfl
      (of_mem := by simpa using of_mem) (of_le := by simpa using of_le)
  by_cases! misses : Z ∈ W → Z.det = 0
  · exact (each carries misses).mono (by linarith)

  obtain ⟨T, few, spaces, covers⟩ := exists_subspaces_notMem carries misses.1 misses.2
  have parts (V : T) := each (spaces V V.2).1 (absurd · (spaces V V.2).2)
  refine .mono (.of_cover parts ?cover) ?total
  case cover =>
    rintro O unit _ ⟨R, ⟨X, image, det_le, mem⟩, rfl⟩
    have det_eq : X.det = 1 := le_antisymm det_le image.isIsogeny.1

    have twisted : HasTwistedDual (reduce p X * Z.adjugate) :=
      image.hasTwistedDual unit det_eq hQ rfl misses.2
    obtain ⟨V, hV, mem⟩ := covers _ mem (by simp [det_reduce, det_eq]) twisted
    exact ⟨⟨V, hV⟩, R, ⟨X, image, det_le, mem⟩, rfl⟩
  case total =>

    calc _ = #T * c := by simp
      _ ≤ 12 * c := by grw [few, Nat.cast_ofNat]

open Finset in

theorem exists_different_dvd_prod_sub {O : ValuationSubring ℂ} (unit : O.valuation S.badModulus = 1)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 S.lambdaField)} (hO : O.LiesOver v.valuationRing) :
    ∃ c : S.lambdaField,
      v.ord c = v.differentExponent ℚ ∧ O.DividesProd c (S.congruentDifferences 1 O) := by

  classical
  let K := S.lambdaField
  let L := S.levelField S.badModulus
  let _ : Algebra K L :=
    (IntermediateField.inclusion (S.lambdaField_le S.two_dvd_badModulus)).toAlgebra
  have : IsScalarTower K L ℂ := .of_algebraMap_eq' rfl
  obtain ⟨w, rfl, hw⟩ := hO.exists_under_eq L

  obtain ⟨c, ne, ord_c⟩ := (w.under (𝓞 K)).exists_ord_eq K ((w.under (𝓞 K)).differentExponent ℚ)
  let d := algebraMap K L c
  have ord_le : w.ord d ≤ w.differentExponent ℚ := by
    rw [w.ord_algebraMap, ord_c]
    exact mod_cast w.ramificationIdx_mul_differentExponent_le

  let E : Finset (L →ₐ[ℚ] ℂ) := {τ | O.comap τ = w.valuationRing}
  have trace (f) : O.valuation (∑ τ : E, τ.1 d⁻¹ * S.levelConjugate τ.1 f) ≤ O.valuation 1 := by
    have integral : w.valuation L (S.value f) ≤ 1 :=
      hw.le (f.2.apply_mem 1 (S.jInvariant_mem unit))
    have pole : w.valuation L (d⁻¹ * S.value f) ≤ .exp (w.differentExponent ℚ : ℤ) := by
      grw [map_mul, integral]
      simpa [w.valuation_eq_exp_neg_ord, d, ne] using ord_le
    have mem : ∑ τ ∈ E, τ (d⁻¹ * S.value f) ∈ O := w.sum_embeddings_above_mem pole
    simpa [← E.sum_coe_sort] using mem

  let τ₀ : E := ⟨L.val, (mem_filter_univ _).2 hw⟩
  have images (τ : E) := S.isIsogenousImage_levelConjugate le_rfl τ.1
  have eq_iff (τ : E) : τ = τ₀ ↔ S.levelConjugate τ.1 = evalAt 1 S.P :=
    Subtype.ext_iff.trans S.eq_val_iff
  have divides : O.DividesProd (1 / (c : ℂ)⁻¹) (S.congruentDifferences 1 O) :=
    dividesProd_of_sum_le unit images eq_iff (c := (·.1 d⁻¹)) (by simpa [d] using ne) trace
  exact ⟨c, ord_c, by rwa [one_div, inv_inv] at divides⟩

theorem log_rootDiscr_le {k : ℕ} (hk : 0 < k) (le_p : k ^ 8 ≤ p) :
    log (rootDiscr S.lambdaField) ≤
      12 * 10 ^ 40 * (finrank ℚ S.lambdaField / k ^ 2 + 12 * S.smallIsogenyCount / k) *
        S.referenceHeight +
      (1 + Nat.log 2 (finrank ℚ S.lambdaField)) * log S.badModulus := by

  have multiple : HasCommonMultipleOfHeightLE S.badModulus (S.congruentDifferences 1) _ :=
    S.hasCommonMultipleOfHeightLE_congruentDifferences one_pos (pow_pos hk 2) (by simpa [← pow_mul])
      (by positivity [S.referenceHeight_nonneg]) fun _ hQ ↦ hQ.hasCommonMultipleOfHeightLE hk le_p

  let K := S.lambdaField
  have hensel (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      (v.differentExponent ℚ : ℝ) ≤ (1 + Nat.log 2 (finrank ℚ K)) * v.ord (v.p : K) := by
    grw [differentExponent_le_ramificationIdx_mul,
      Nat.log_anti_left one_lt_two (prime_p _).two_le, v.ord_p]
    exact le_of_eq (by push_cast; ring)

  grw [log_rootDiscr_eq_primeAverage,
    multiple.primeAverage_le
      ((hasFiniteSupport_differentExponent ℚ K).subset fun _ => mt fun hz => by simp [hz])
      (by positivity) hensel fun v O hO unit _ ↦ ?_]
  · exact le_of_eq (by push_cast; ring)
  obtain ⟨c, ord_eq, divides⟩ := S.exists_different_dvd_prod_sub unit hO
  exact ⟨c, mod_cast ord_eq.ge, divides⟩

end Serre.SmallImagePoint
