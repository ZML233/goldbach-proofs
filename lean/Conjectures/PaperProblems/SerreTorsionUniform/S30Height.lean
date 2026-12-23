import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S20LineUnit
import Conjectures.PaperProblems.SerreTorsionUniform.S27Matrix

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Hecke/Height.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Real Finset LaurentSeries
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace Modular

variable {m : ℕ} {X Z : MatInt} {τ : ℍ}

theorem norm_heckeCoordinate_le (hX : X ∈ heckeReps m) (hτ : 1 / 2 ≤ τ.im) (i : Fin 2) :
    ‖heckeCoordinate X τ i‖ ≤ m ^ 12 * exp (log⁺ ‖jInvariant τ‖ + 76) := by

  have det_pos := det_pos_of_mem_heckeReps hX
  obtain ⟨γ, high⟩ := ModularGroup.exists_one_half_le_im_smul (moebiusAct X τ)
  have invariant : slash 12 γ discriminant = discriminant :=
    slash_coe_eq_iff.2 (discriminant_smul γ)
  set Y := γ * X
  have le_denom : 1 / 2 ≤ ‖rowValue Y 1 τ‖ :=
    le_norm_intCast_mul_add (denom_ne_zero_of_det_pos (by simpa [Y]) τ) (by norm_num) hτ
  set w := γ • moebiusAct X τ
  calc _ = (m / ‖rowValue Y 1 τ‖) ^ 12 * ‖discriminant w * jInvariant w ^ i.1‖ *
        ‖discriminant τ‖⁻¹ := by
        rw [heckeCoordinate, deltaQuotient, ← congrArg (slash 12 X) invariant,
          ← slash_mul _ det_pos, slash, moebiusAct_coe_mul γ det_pos, jInvariant_smul]
        simp [det_of_mem_heckeReps hX, Y, w, field, -ModularGroup.sl_moeb]
    _ ≤ (m * exp 1) ^ 12 * exp 27 * exp (log⁺ ‖jInvariant τ‖ + 37) := by
        grw [← le_denom, norm_discriminant_mul_pow_le high, inv_norm_discriminant_le hτ,
          ← exp_one_gt_two, one_div, div_inv_eq_mul]
    _ = _ := by
        simp only [mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]
        ring_nf

theorem card_heckeReps_le (m : ℕ) : #(heckeReps m) ≤ m ^ 2 := by
  rw [card_eq_sum_ones, sum_heckeReps]
  simpa [Nat.sum_divisorsAntidiagonal' fun _ d => d, ArithmeticFunction.sigma_one_apply]
    using ArithmeticFunction.sigma_le_pow_succ 1 m

noncomputable def modularPolynomialFactor (N : ℕ) [NeZero N] (X : MatInt) (τ : ℍ) :
    QSeriesFunction N :=
  deltaQuotient X τ • (jFunction N - algebraMap ℂ _ (jInvariant (moebiusAct X τ)))

variable {N : ℕ} [NeZero N] (hZ : Z ∈ heckeReps m)
include hZ

theorem mul_heckeCoordinate_mem (i : Fin 2) {O : ValuationSubring ℂ} {s : ℂ} (hs : s ∈ O)
    (hsj : s * jInvariant τ ∈ O) : s * heckeCoordinate Z τ i ∈ O := by

  have := NeZero.of_pos (pos_of_mem_heckeReps hZ)
  obtain ⟨u, hu, u_eq, pole_le⟩ := exists_coe_eq_sum_deltaQuotient m i
  simpa only [u_eq, sum_heckeReps_adjugate hZ, pow_one] using pow_mul_apply_mem_valuationSubring
    hu.mem_forms (hu.mem_coeffSubring_valuationSubring O) pole_le hs hsj (reduce m Z.adjugate)

theorem norm_map_heckeCoordinate_le (i : Fin 2) (σ : ℂ ≃+* ℂ) (τ : ℍ) :
    ‖σ (heckeCoordinate Z τ i)‖ ≤ exp (log⁺ ‖σ (jInvariant τ)‖ + 14 * log m + 76) := by

  have := NeZero.of_pos (pos_of_mem_heckeReps hZ)
  obtain ⟨u, hu, u_eq, -⟩ := exists_coe_eq_sum_deltaQuotient m i
  obtain ⟨τ', hj, le_im⟩ := exists_eq_jInvariant_and_le_im (σ (jInvariant τ))
  obtain ⟨M, hM⟩ := exists_isGaloisMatrix hj m
  calc _ = ‖σ (u (reduce m Z.adjugate) τ)‖ := by rw [u_eq, sum_heckeReps_adjugate hZ]
    _ = ‖u (M * reduce m Z.adjugate) τ'‖ := congrArg norm (hM.map_apply hu _)
    _ ≤ m ^ 2 * (m ^ 12 * exp (log⁺ ‖jInvariant τ'‖ + 76)) := by
        grw [u_eq, norm_sum_le_of_le _ fun X hX =>
            norm_heckeCoordinate_le (mem_filter.1 hX).1 (by linarith) i,
          sum_const, nsmul_eq_mul, card_filter_le, card_heckeReps_le, Nat.cast_pow]
    _ = _ := by
        rw [hj, ← mul_assoc, ← pow_add, ← exp_log (x := m ^ _) (by positivity [NeZero.pos m]),
          ← exp_add, log_pow]
        ring_nf

theorem smul_modularPolynomialFactor_mem {O : ValuationSubring ℂ} {s : ℂ} (hs : s ∈ O)
    (hsj : s * jInvariant τ ∈ O) :
    (s • modularPolynomialFactor N Z τ).series ∈ coeffSubring O.toSubring := by

  have mem (i) : .C (s * heckeCoordinate Z τ i) ∈ coeffSubring O.toSubring :=
    single_mem_coeffSubring 0 (mul_heckeCoordinate_mem hZ i hs hsj)
  have j_mem : (jFunction N).series ∈ coeffSubring O.toSubring :=
    levelOneMonomial_mem_coeffSubring _
  have series_eq : (s • modularPolynomialFactor N Z τ).series =
      .C (s * heckeCoordinate Z τ 0) * (jFunction N).series - .C (s * heckeCoordinate Z τ 1) := by
    simp [modularPolynomialFactor, heckeCoordinate, Algebra.smul_def, mul_sub, mul_assoc,
      -HahnSeries.C_apply]
  exact series_eq ▸ sub_mem (mul_mem (mem 0) j_mem) (mem 1)

theorem norm_map_modularPolynomialFactor_mul_le {σ : ℂ ≃+* ℂ} (τ : ℍ) {z w : ℍ}
    (hj : σ (jInvariant z) = jInvariant w) (hw : 1 / 2 ≤ w.im) :
    ‖σ (modularPolynomialFactor N Z τ z) * discriminant w‖ ≤
      exp (log⁺ ‖σ (jInvariant τ)‖ + 14 * log m + 104) := by
  let term (i i' : Fin 2) := σ (heckeCoordinate Z τ i) * (discriminant w * jInvariant w ^ i'.1)
  have term_le (i i') :
      ‖term i i'‖ ≤ exp (log⁺ ‖σ (jInvariant τ)‖ + 14 * log m + 76) * exp 27 := by
    grw [norm_mul, norm_map_heckeCoordinate_le hZ, norm_discriminant_mul_pow_le hw]
  calc _ = ‖term 0 1 - term 1 0‖ :=
        congrArg _ (by simp [modularPolynomialFactor, heckeCoordinate, term, hj]; ring)
    _ ≤ _ := by
        grw [norm_sub_le, term_le, term_le, ← mul_two, exp_one_gt_two, ← exp_add, ← exp_add]
        exact le_of_eq (by ring_nf)

end Modular
