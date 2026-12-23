import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S12Family
import Conjectures.PaperProblems.SerreTorsionUniform.S13Hecke

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Functions/LineUnit.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Matrix Finset LaurentSeries SetLike
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace Modular

noncomputable def deltaQuotient (X : MatInt) (τ : ℍ) : ℂ :=
  slash 12 X discriminant τ / discriminant τ

noncomputable def heckeCoordinate (X : MatInt) (τ : ℍ) (i : Fin 2) : ℂ :=
  deltaQuotient X τ * jInvariant (moebiusAct X τ) ^ i.1

theorem deltaQuotient_ne_zero {m : ℕ} {Z : MatInt} (hZ : Z ∈ heckeReps m) (τ : ℍ) :
    deltaQuotient Z τ ≠ 0 := by
  have pos := det_pos_of_mem_heckeReps hZ
  simp [deltaQuotient, slash, pos.ne', discriminant_ne_zero, denom_ne_zero_of_det_pos pos τ]

theorem startsWith_deltaQuotient {m : ℕ} [NeZero m] {Z : MatInt} (hZ : Z ∈ heckeReps m)
    {u : QSeriesFunction m} (hu : u = deltaQuotient Z) :
    StartsWith u.series (Z 0 0 ^ 2 - m) (Z 0 0 ^ 12 * stdAddChar (Z 0 0 * Z 0 1 : ZMod m)) := by
  obtain ⟨a, b, d, ha, b_lt, hm, rfl⟩ := mem_heckeReps.1 hZ
  have := NeZero.of_pos ha
  set ζ := stdAddChar (a * b : ZMod m)

  let δ : QSeriesFunction m := (hasQExpansion_discriminant.comp_moebiusAct_upperTriangular (d := d)
    (NeZero.ne (a * a)) (by rw [one_mul, hm]) b).toQSeriesFunction
  have start : StartsWith δ.series (a * a) ζ := by
    simpa [δ, substXPow_coe] using (startsWith_discriminant.rescale (n := 1) ζ).substXPow (a * a)

  obtain rfl : u = (a ^ 12 : ℂ) • (δ * levelOneMonomial m 0 0 (-1)) := by
    apply QSeriesFunction.ext
    intro τ
    simp [hu, δ, deltaQuotient, slash, Nat.ne_zero_of_lt b_lt, field]
  simpa [sq, ← sub_eq_add_neg] using
    (start.mul (startsWith_levelOneMonomial m 0 0 (-1))).smul (a ^ 12)

theorem exists_coe_eq_sum_deltaQuotient (m : ℕ) [NeZero m] (i : Fin 2) :
    ∃ u ∈ arithmeticForms m 0, (∀ Y τ, u Y τ = ∑ Z ∈ heckeReps m with reduce m Z * Y = 0,
      heckeCoordinate Z τ i) ∧
      ∀ Y, (-(1 * m) : ℤ) ≤ (u Y).series.orderTop := by

  let μ := levelOneMonomial m (3 * i) 0 (1 - i)
  have holomorphic : 0 ≤ μ.series.orderTop :=
    (startsWith_levelOneMonomial ..).le_orderTop (by nlinarith [i.2])
  let F (Y : MatMod m) := if Y = 0 then μ else 0
  have form : F ∈ arithmeticForms m 12 := by
    simpa [mul_sub, ← mul_assoc] using! (levelOneMonomial_mem_arithmeticForms (3 * i) 0
      (1 - i)).ite_zero (· = 0) fun _ _ => IsUnit.mul_right_eq_zero
  have F_holomorphic (Y) : 0 ≤ (F Y).series.orderTop := by
    by_cases h : Y = 0 <;> simp [F, h, holomorphic]

  let δ := levelOneMonomial m 0 0 (-1)
  have δ_pole : (-m : ℤ) ≤ δ.series.orderTop :=
    (startsWith_levelOneMonomial m 0 0 (-1)).le_orderTop
  have term (Z W τ) : slash 12 Z (F W) τ * (discriminant τ)⁻¹ =
      if W = 0 then heckeCoordinate Z τ i else 0 := by
    by_cases h : W = 0 <;> simp [F, h, μ, heckeCoordinate, deltaQuotient, slash, jInvariant,
      zpow_sub₀, discriminant_ne_zero, pow_mul, div_pow, field]
  refine ⟨heckeOperator form.mem_forms m * fun _ => δ,
    mul_mem_graded (form.heckeOperator m) (levelOneMonomial_mem_arithmeticForms 0 0 (-1)),
    fun Y τ => ?_,
    fun Y => le_orderTop_mul
      (zero_le_orderTop_heckeOperator form.mem_forms m Y F_holomorphic) δ_pole⟩
  calc _ = (∑ Z ∈ heckeReps m, slash 12 Z (F (reduce m Z * Y)) τ) * (discriminant τ)⁻¹ := by
        simp [δ, heckeOperator_apply]
    _ = _ := by simp only [sum_mul, term, sum_filter]

variable {p : ℕ} [Fact p.Prime] {v : Fin 2 → ZMod p}

variable (v) in

noncomputable def lineUnit : QSeriesFunction p :=
  (exists_coe_eq_sum_deltaQuotient p 0).choose (replicateCol _ v)

theorem lineUnit_apply (τ : ℍ) :
    lineUnit v τ = ∑ Z ∈ heckeReps p with reduce p Z *ᵥ v = 0, deltaQuotient Z τ := by
  obtain ⟨-, value, -⟩ := (exists_coe_eq_sum_deltaQuotient p 0).choose_spec
  rw [lineUnit, value]
  simp [heckeCoordinate, ← replicateCol_mulVec, -mulVec_fin_two]

variable (v) in

theorem lineUnit_mem_arithmeticForms : (fun Y => lineUnit (Y *ᵥ v)) ∈ arithmeticForms p 0 := by

  obtain ⟨mem, -⟩ := (exists_coe_eq_sum_deltaQuotient p 0).choose_spec
  simpa only [lineUnit, replicateCol_mulVec] using! mem.comp_mul_right (replicateCol _ v)

variable (hv : v ≠ 0)
include hv

theorem mulVec_ne_zero (g : SL(2, ZMod p)) : g.1 *ᵥ v ≠ 0 := (smul_ne_zero_iff_ne g).2 hv

theorem exists_lineUnit_eq :
    ∃ Z ∈ heckeReps p, lineUnit v = deltaQuotient Z ∧ Z 0 0 = if v 1 = 0 then p else 1 := by

  obtain ⟨Z, hZ, entry, u, ne, columns⟩ := exists_mem_heckeReps_adjugate_eq_vecMulVec hv
  have kills (A : MatMod p) : A *ᵥ v = 0 ↔ A * reduce p Z.adjugate = 0 := by
    rw [columns, mul_vecMulVec, vecMulVec_eq_zero, or_iff_left ne]
  refine ⟨Z, hZ, funext fun τ => ?_, entry⟩
  simp only [lineUnit_apply, kills, sum_heckeReps_adjugate hZ]

theorem lineUnit_ne_zero (τ : ℍ) : lineUnit v τ ≠ 0 := by
  obtain ⟨Z, hZ, unit_eq, -⟩ := exists_lineUnit_eq hv
  exact unit_eq ▸ deltaQuotient_ne_zero hZ τ

theorem startsWith_lineUnit :
    if v 1 = 0 then StartsWith (lineUnit v).series (p ^ 2 - p) (p ^ 12)
    else ∃ b : ZMod p, StartsWith (lineUnit v).series (1 - p) (stdAddChar b) := by
  obtain ⟨Z, hZ, unit_eq, entry⟩ := exists_lineUnit_eq hv
  have start := startsWith_deltaQuotient hZ unit_eq
  split_ifs at entry ⊢
  · simpa [entry] using start
  · exact ⟨Z 0 1, by simpa [entry] using start⟩

theorem le_orderTop_lineUnit_mul_pow :
    (-(((p - 1) * p ^ 2 : ℕ) * p) : ℤ) ≤ (lineUnit v * jFunction p ^ (p - 1) *
      (lineUnit v ^ p - jFunction p ^ (p - 1)) ^ p ^ 2).series.orderTop := by
  have start := startsWith_lineUnit hv
  set u := lineUnit v
  have one_le : 1 ≤ p := NeZero.one_le
  push_cast [one_le, map_mul, map_pow, map_sub]
  set J := (jFunction p).series ^ (p - 1)
  have hJ : StartsWith J (-((p - 1) * p)) 1 := by
    simpa [one_le] using (startsWith_jFunction p).pow (p - 1)
  split_ifs at start
  ·
    have regular : 0 ≤ (u.series * J).orderTop := (start.mul hJ).le_orderTop (by linarith)
    have difference : (-((p - 1) * p) : ℤ) ≤ (u.series ^ p - J).orderTop :=
      le_orderTop_sub ((start.pow p).le_orderTop (by nlinarith [mul_le_mul_left one_le p])) hJ.le
    exact le_orderTop_mul regular (le_orderTop_pow difference _ le_rfl) (by grind)
  ·

    obtain ⟨b, start⟩ := start
    have pole_le : (-p ^ 2 : ℤ) ≤ (u.series * J).orderTop :=
      (start.mul hJ).le_orderTop (by linarith)
    have monic : StartsWith (u.series ^ p) (-((p - 1) * p)) 1 := by
      simpa [stdAddChar_pow_eq_one, mul_sub, sub_mul] using start.pow p
    have difference : (-((p - 1) * p) + 1 : ℤ) ≤ (u.series ^ p - J).orderTop :=
      monic.le_orderTop_sub hJ
    exact le_orderTop_mul pole_le (le_orderTop_pow difference _ le_rfl) (by grind)

theorem lineUnit_dichotomy_of_jInvariant_notMem {O : ValuationSubring ℂ} {τ : ℍ}
    (pole : jInvariant τ ∉ O) :
    lineUnit v τ * jInvariant τ ^ (p - 1) ∈ O ∨
      O.valuation (lineUnit v τ ^ p) = O.valuation (jInvariant τ ^ (p - 1)) := by

  let u : GradeZero.subring (arithmeticForms p) := ⟨_, lineUnit_mem_arithmeticForms v⟩
  let J : GradeZero.subring (arithmeticForms p) := ⟨_, jFunction_mem_arithmeticForms⟩ ^ (p - 1)
  let M := p ^ 2
  have form : IsArithmeticForm 0 _ := (u * J * (u ^ p - J) ^ M).2
  set y := lineUnit v τ
  set z := jInvariant τ ^ (p - 1)
  have one_lt : 1 < O.valuation (jInvariant τ) := by rwa [← O.valuation_le_one_iff, not_le] at pole
  have bound : O.valuation (y * z) * O.valuation (y ^ p - z) ^ M ≤ O.valuation z ^ M := by
    have value_le := valuation_apply_le_max_jInvariant_pow form.coe_mem_forms
      (form.mem_coeffSubring_valuationSubring O ·)
      (fun g => le_orderTop_lineUnit_mul_pow (mulVec_ne_zero hv g)) 1 τ
    simpa [u, J, y, z, max_eq_right one_lt.le, pow_mul, -mulVec_fin_two] using value_le

  refine or_iff_not_imp_right.2 fun ne => O.mem_of_valuation_le_one _ ?_
  have large : O.valuation z ≤ O.valuation (y ^ p - z) :=
    not_lt.1 (mt O.valuation.map_eq_of_sub_lt ne)
  grw [← large] at bound
  exact (mul_le_iff_le_one_left (by simp [z, pow_pos, zero_lt_one.trans one_lt])).1 bound

end Modular
