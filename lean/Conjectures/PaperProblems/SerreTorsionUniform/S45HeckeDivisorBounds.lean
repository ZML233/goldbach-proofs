import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S41Zeros
import Conjectures.PaperProblems.SerreTorsionUniform.S14Igusa
import Conjectures.PaperProblems.SerreTorsionUniform.S53SupMean

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/HeckeDivisorBounds.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Real Modular Finset
open LaurentSeries
open scoped MatrixGroups Manifold

namespace Serre.BorcherdsInput.HasHeckeDivisor

variable {p T : ℕ} [Fact p.Prime] {ψ : MatMod p} {F : BorcherdsInput T ψ} {P : ℍ}
  {f : regularFunctions p} (hf : F.HasHeckeDivisor P f)
include hf

theorem series_smul_mem_coeffSubring {O : ValuationSubring ℂ} {s : ℂ}
    (hsj : s * jInvariant P ∈ O) (hsp : s / p ∈ O) (g : SL(2, ZMod p)) :
    (s ^ (103681 * F.poleOrderBound) • f g).series ∈ coeffSubring O.toSubring := by

  set N := F.poleOrderBound
  have hs : s ∈ O := by simpa [NeZero.ne] using mul_mem hsp (natCast_mem O p)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card SL(2, ZMod p) * N = k + F.normDegree :=
    Nat.exists_eq_add_of_le' hf.normDegree_le
  have norm_eq := calc ∏ g, s ^ N • f g
    _ = s ^ (k + F.normDegree) • F.expectedNorm P := by
        rw [prod_smul, prod_const, card_univ, hf.prod_eq, ← pow_mul', hk]
    _ = s ^ k • ∏ x ∈ F.heckeMatrices,
          (s • modularPolynomialFactor p x.2 P) ^ F.normExponent x.2 := by
        simp only [pow_add, mul_smul, smul_pow, prod_smul, prod_pow_eq_pow_sum, expectedNorm,
          normDegree]
  have norm_mem : (∏ g, s ^ N • f g).series ∈ coeffSubring O.toSubring := by
    rw [norm_eq, QSeriesFunction.series_smul, map_prod]
    exact smul_mem_coeffSubring (pow_mem hs k) <| prod_mem fun x hx ↦
      pow_mem (smul_modularPolynomialFactor_mem (mem_sigma.1 hx).2 hs hsj) _
  have pole_le : s ^ N • f ∈ riemannRochSpace p fun _ ↦ N * p :=
    Submodule.smul_mem _ _ hf.mem
  have igusa : ((p : ℂ) ^ (103680 * N) • s ^ N • f g).series ∈ coeffSubring O.toSubring :=
    regularFunctions.smul_mem_coeffSubring_of_prod_mem (s ^ N • f) F.poleOrderBound_pos
      pole_le norm_mem g

  have split : s ^ (103681 * N) = (s / p) ^ (103680 * N) * (p ^ (103680 * N) * s ^ N) := by
    simp [Nat.succ_mul 103680, pow_add, div_pow, ← mul_assoc, NeZero.ne]
  simpa [split, mul_smul] using smul_mem_coeffSubring (pow_mem hsp (103680 * N)) igusa

theorem norm_map_prod_le {σ : ℂ ≃+* ℂ} {τ z : ℍ} (hj : σ (jInvariant τ) = jInvariant z)
    (hz : 1 / 2 ≤ z.im) :
    ‖σ ((∏ g, f g) τ)‖ * ‖discriminant z‖ ^ (Fintype.card SL(2, ZMod p) * F.poleOrderBound) ≤
      exp (Fintype.card SL(2, ZMod p) *
        (F.poleOrderBound * (log⁺ ‖σ (jInvariant P)‖ + 118 + 140 * log p))) := by

  have p_pos := NeZero.pos p
  set J := log⁺ ‖σ (jInvariant P)‖
  let A := J + 104 + 140 * log p
  have A_nonneg : 0 ≤ A := by linarith [(posLog_nonneg : 0 ≤ J), log_natCast_nonneg p]
  have exponent_le {m : ℕ} (pos : 0 < m) : J + 14 * log m + 104 ≤ A + 14 * (m / p ^ 10) :=
    calc _ = A + 14 * log (m / p ^ 10) := by
          rw [log_div (by positivity) (by positivity), log_pow]
          ring
      _ ≤ _ := by grw [log_le_self (by positivity)]
  calc _ ≤ ‖σ ((∏ g, f g) τ)‖ * ‖discriminant z‖ ^ F.normDegree := by
        grw [pow_le_pow_of_le_one (norm_nonneg _) (norm_discriminant_mem hz).2 hf.normDegree_le]
    _ = ∏ x ∈ F.heckeMatrices,
          ‖σ (modularPolynomialFactor p x.2 P τ) * discriminant z‖ ^ F.normExponent x.2 := by
        simp [hf.prod_eq, expectedNorm, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, normDegree]
    _ ≤ ∏ x ∈ F.heckeMatrices, exp (A + 14 * (x.1 / p ^ 10)) ^ F.normExponent x.2 := by
        gcongr with x hx
        grw [← exponent_le (pos_of_mem_heckeReps (mem_sigma.1 hx).2)]
        exact norm_map_modularPolynomialFactor_mul_le (mem_sigma.1 hx).2 P hj hz
    _ = exp (A * F.normDegree +
          14 / p ^ 10 * (∑ x ∈ F.heckeMatrices, x.1 * F.normExponent x.2 : ℕ)) := by
        simp only [normDegree, Nat.cast_sum, mul_sum, ← sum_add_distrib, exp_sum, ← exp_nat_mul]
        congr! 2
        push_cast
        ring
    _ ≤ _ := by
        grw [hf.normDegree_le, F.sum_mul_normExponent_le]
        refine le_of_eq (congrArg exp ?_)
        push_cast [A]
        field

theorem exists_isConjugate_norm_le (σ : ℂ ≃+* ℂ) (g : SL(2, ZMod p)) :
    ∃ h, (f g).IsConjugate σ h ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖h z * discriminant z ^ F.poleOrderBound‖ ≤
      exp (F.poleOrderBound * (log⁺ ‖σ (jInvariant P)‖ + 10 ^ 14 * (1 + log p) ^ 5)) := by

  obtain ⟨e, f', conj⟩ := regularFunctions.exists_isConjugate f σ
  let φ (g) := f' g * levelOneMonomial p 0 0 F.poleOrderBound
  have form : φ ∈ forms p SL(2, ZMod p) (12 * F.poleOrderBound : ℕ) := by
    simpa using! SetLike.mul_mem_graded (A := forms p _) (regularFunctions.mem_forms f')
      (levelOneMonomial_mem_forms 0 0 F.poleOrderBound)
  have no_pole (g) : 0 ≤ (φ g).series.orderTop := by
    obtain ⟨g, rfl⟩ := e.surjective g
    have pole : (-(F.poleOrderBound * p) : ℤ) ≤ (f' (e g)).series.orderTop :=
      conj g ▸ le_orderTop_map (hf.mem g) _
    simpa [φ] using le_orderTop_mul (n := 0) pole
      (startsWith_levelOneMonomial p 0 0 F.poleOrderBound).le (by grind)
  have norm_conj : (∏ g, f g).IsConjugate σ (∏ g, f' g) := by
    rw [← Equiv.prod_comp e f']
    simpa only [QSeriesFunction.IsConjugate, map_prod] using prod_congr rfl fun g _ => conj g

  let B := F.poleOrderBound * (log⁺ ‖σ (jInvariant P)‖ + 118 + 140 * log p)
  have mean (z : ℍ) (hz : 1 / 2 ≤ z.im) : ∏ g, ‖φ g z‖ ≤ exp B ^ Fintype.card SL(2, ZMod p) := by
    obtain ⟨τ, hτ⟩ : ∃ τ, σ (jInvariant τ) = jInvariant z :=
      σ.surjective.comp jInvariant_surjective _
    have value : σ ((∏ g, f g) τ) = ∏ g, f' g z := by
      simpa using norm_conj.map_apply (prod_apply_smul (regularFunctions.mem_forms f)) hτ
    calc _ = ‖σ ((∏ g, f g) τ)‖ *
            ‖discriminant z‖ ^ (Fintype.card SL(2, ZMod p) * F.poleOrderBound) := by
          simp [φ, ↓value, prod_mul_distrib, pow_mul']
      _ ≤ _ := (hf.norm_map_prod_le hτ hz).trans_eq (exp_nat_mul ..)

  have constants_le :
      118 + 140 * log p + 12 * (10 ^ 12 * (1 + log p) ^ 5) ≤ 10 ^ 14 * (1 + log p) ^ 5 := by
    have le_pow : 1 + log p ≤ (1 + log p) ^ 5 :=
      le_self_pow₀ (by simp [log_natCast_nonneg]) (by simp)
    linarith [log_natCast_nonneg p]
  refine ⟨f' (e g), conj g, fun z hz => ?_⟩
  calc _ = ‖φ (e g) z‖ := by simp [φ]
    _ ≤ exp (B + (12 * F.poleOrderBound : ℕ) * (10 ^ 12 * (1 + log p) ^ 5)) :=
        norm_le_exp_of_prod_norm_le form no_pole (by simp [F.poleOrderBound_pos]) mean _ hz
    _ ≤ _ := by
        grw [← constants_le]
        refine le_of_eq (congrArg exp ?_)
        push_cast [B]
        ring

end Serre.BorcherdsInput.HasHeckeDivisor
