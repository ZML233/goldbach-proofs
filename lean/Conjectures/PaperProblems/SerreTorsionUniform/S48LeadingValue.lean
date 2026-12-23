import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S21LocalIntersection
import Conjectures.PaperProblems.SerreTorsionUniform.S42Conjugates
import Conjectures.PaperProblems.SerreTorsionUniform.S45HeckeDivisorBounds

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/LeadingValue.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane Real Modular NumberField
open scoped MatrixGroups LaurentSeries

namespace Serre.SmallImagePoint

variable {p T : ℕ} [Fact p.Prime] {O : ValuationSubring ℂ} (S : SmallImagePoint p)
  (Q : S.conjugates) {ψ : MatMod p} {F : BorcherdsInput T ψ} {f} (hf : F.HasHeckeDivisor Q f)
      {μ : ℕ}
  (vanishes : μ ≤ orderAt (f 1) S.P)
include hf vanishes

omit vanishes in

theorem mem_modularFunctions_of_hasHeckeDivisor (unit : O.valuation S.badModulus = 1) :
    ⇑(f 1) ∈ modularFunctions S.badModulus O := by
  have j_mem : jInvariant Q ∈ O := S.jInvariant_conjugate_mem Q unit
  have inv_mem : (1 / p : ℂ) ∈ O := O.mem_of_valuation_le_one _ <| by
    simp [O.valuation.map_natCast_eq_one_of_dvd S.dvd_badModulus unit]
  have coeff_mem (g) : (f g).series ∈ coeffSubring O.toSubring := by
    simpa using hf.series_smul_mem_coeffSubring (by simpa) inv_mem g
  exact mem_modularFunctions_of_dvd
    ⟨f, regularFunctions.mem_forms f, coeff_mem, rfl⟩ S.dvd_badModulus

theorem pow_mul_taylorCoeff_mem {s : ℂ} (hs : s ∈ O) (hP : s * jInvariant S.P ∈ O)
    (hQ : s * jInvariant Q ∈ O) (hM : s / S.badModulus ∈ O) {C : ℕ}
    (le : 103682 * F.poleOrderBound + 3 * μ ≤ C) : s ^ C * taylorCoeff μ (f 1) S.P ∈ O := by

  by_cases unit : O.valuation S.badModulus = 1
  ·
    exact mul_mem (pow_mem hs _) <| O.mem_of_valuation_le_one _ <| valuation_taylorCoeff_le_one
      (f := ⟨_, S.mem_modularFunctions_of_hasHeckeDivisor Q hf unit⟩) S.two_dvd_badModulus
      (S.valuation_six_mul_badModulus unit) (S.jInvariant_mem unit) S.nonCM vanishes

  have le_m : O.valuation s ≤ O.valuation S.badModulus :=
    (O.valuation_le_iff_div_mem (NeZero.ne _)).2 hM
  have factorial : s ^ μ / μ.factorial ∈ O := by
    grw [← O.valuation_le_iff_div_mem (mod_cast μ.factorial_ne_zero), map_pow, le_m,
      O.valuation.pow_le_map_factorial unit]
  have level : s / p ∈ O := by
    grw [← O.valuation_le_iff_div_mem (NeZero.ne _), le_m,
      O.valuation.map_natCast_le_of_dvd S.dvd_badModulus]
  set N := F.poleOrderBound
  obtain ⟨e, he⟩ : ∃ e : ℕ, 103681 * N = e := exists_eq'
  have expansions (g) : (s ^ e • f g).series ∈ coeffSubring O.toSubring := by
    simpa only [← he] using hf.series_smul_mem_coeffSubring hQ level g
  have derivative : s ^ (N + 2 * μ) * (s ^ e * invariantDeriv^[μ] (f 1) S.P) ∈ O :=
    pow_mul_iterate_invariantDeriv_mem (regularFunctions.mem_forms f) expansions hf.mem hP level
  obtain ⟨k, hk⟩ : ∃ k : ℕ, e + (N + 2 * μ) + μ + k = C := Nat.le.dest (by omega)
  have split : s ^ C * taylorCoeff μ (f 1) S.P =
      s ^ (N + 2 * μ) * (s ^ e * invariantDeriv^[μ] (f 1) S.P) * (s ^ μ / μ.factorial) * s ^ k := by
    rw [← hk, taylorCoeff]
    ring
  exact split ▸ mul_mem (mul_mem derivative factorial) (pow_mem hs k)

theorem norm_map_taylorCoeff_le (σ : ℂ ≃+* ℂ) {l : ℝ} (P_le : log⁺ ‖σ (jInvariant S.P)‖ ≤ l)
    (Q_le : log⁺ ‖σ (jInvariant Q)‖ ≤ l) :
    ‖σ (taylorCoeff μ (f 1) S.P)‖ ≤
      exp (10 ^ 30 * (μ + F.poleOrderBound) * (l + (1 + log p) ^ 5)) := by

  choose f' conj size using hf.exists_isConjugate_norm_le σ
  obtain ⟨P', hj, le_im⟩ := exists_eq_jInvariant_and_le_im (σ (jInvariant S.P))
  obtain ⟨g, hg⟩ : ∃ g, ∀ k, σ (taylorCoeff k (f 1) S.P) = taylorCoeff k (f' g) P' :=
    exists_map_taylorCoeff_eq_of_isConjugate (regularFunctions.mem_forms f) conj hj

  have le_order : μ ≤ orderAt (f' g) P' := by
    simpa [le_orderAt_iff_taylorCoeff_eq_zero (f' g).mdifferentiable (S.nonCM.conj hj), ← hg,
      le_orderAt_iff_taylorCoeff_eq_zero (f 1).mdifferentiable S.nonCM] using vanishes
  have one_le : 1 ≤ (1 + log p) ^ 5 := one_le_pow₀ (by linarith [log_natCast_nonneg p])
  have l_nonneg := posLog_nonneg.trans P_le
  set R := (1 + log p) ^ 5

  calc ‖σ (taylorCoeff μ (f 1) S.P)‖ = ‖taylorCoeff μ (f' g) P'‖ := by rw [hg]
    _ ≤ exp ((μ + F.poleOrderBound) * (l + 58) + F.poleOrderBound * (l + 10 ^ 14 * R)) := by
        grw [norm_taylorCoeff_le (f' g).mdifferentiable le_order le_im (size g), ← hj, P_le, Q_le]
    _ ≤ exp ((μ + F.poleOrderBound) * (l + 58 + (l + 10 ^ 14 * R))) := by
        rw [mul_add _ (l + 58)]
        gcongr
        simp
    _ ≤ _ := by
        rw [mul_comm (10 ^ 30), mul_assoc]
        gcongr
        linarith

theorem isIntegral_taylorCoeff_and_height_le : IsIntegral ℚ (taylorCoeff μ (f 1) S.P) ∧
    absLogHeight₁ (taylorCoeff μ (f 1) S.P) ≤
      10 ^ 31 * (μ + F.poleOrderBound) * S.referenceHeight := by

  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  let y := ![jInvariant S.P, jInvariant Q, (↑S.badModulus)⁻¹]
  have hy : ∀ i, IsAlgebraic ℚ (y i)
    | 0 => S.isAlgebraic
    | 1 => (hσ ▸ S.isAlgebraic.algHom (σ : ℂ →+* ℂ).toRatAlgHom :)
    | 2 => (isAlgebraic_natCast _).inv
  let C := 10 ^ 30 * (μ + F.poleOrderBound)
  set ξ := taylorCoeff μ (f 1) S.P
  obtain ⟨algebraic, height_le⟩ : IsAlgebraic ℚ ξ ∧
      absLogHeight₁ ξ ≤ C * affineAbsLogHeight y + C * (1 + log p) ^ 5 := by
    refine isAlgebraic_and_absLogHeight₁_le hy (by positivity) (fun O s hs clears ↦ ?finite)
      fun ρ l _ le ↦ ?infinite
    case finite =>
      exact S.pow_mul_taylorCoeff_mem Q hf vanishes hs (clears 0) (clears 1) (clears 2)
        (by omega)
    case infinite =>
      grw [S.norm_map_taylorCoeff_le Q hf vanishes ρ (le 0) (le 1), mul_add]
      norm_num [C]

  have y_le : affineAbsLogHeight y ≤ 2 * absLogHeight₁ (jInvariant S.P) + log S.badModulus := by
    simpa [y, Fin.sum_univ_three, ← hσ, absLogHeight₁_natCast, two_mul] using
      affineAbsLogHeight_le_sum y
  have size_le : affineAbsLogHeight y + (1 + log p) ^ 5 ≤ 10 * S.referenceHeight := by
    rw [referenceHeight]
    linarith [show 0 ≤ (1 + log p) ^ 5 by positivity, log_natCast_nonneg S.badModulus,
      absLogHeight₁_nonneg (jInvariant S.P)]
  refine ⟨algebraic.isIntegral, ?_⟩
  grw [height_le, ← mul_add, size_le]
  exact le_of_eq (by push_cast [C]; ring)

end Serre.SmallImagePoint
