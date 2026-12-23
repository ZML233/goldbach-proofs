import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S37HeckeRelation
import Conjectures.PaperProblems.SerreTorsionUniform.S12Family
import Conjectures.PaperProblems.SerreTorsionUniform.S13Hecke
import Conjectures.PaperProblems.SerreTorsionUniform.S34PolarProduct

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Serre/Abel/Series.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Matrix Modular PowerSeries Finset
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace Serre.BorcherdsInput

variable {p T : ℕ} [Fact p.Prime] {ψ : MatMod p} (F : BorcherdsInput T ψ) (g : SL(2, ZMod p))

def graphMultiplicity (a d : ℕ) (b : ZMod p) : ℕ := F.c (a * d) (g⁻¹.1 * !![(a : ZMod p), b; 0, d])

def cuspOrder : ℕ := ∑ x ∈ F.m₀.underHyperbola, ∑ b, x.2 * F.graphMultiplicity g x.1 x.2 b

theorem graphMultiplicity_eq_zero (a d : ℕ) (b : ZMod p) (large : F.m₀ < a * d) :
    F.graphMultiplicity g a d b = 0 :=
  F.eq_zero large _

theorem exists_regular_principalPart_eq_heckeSum (M : ℕ) :
    ∃ η : regularFunctions p, ∀ g (l : ℕ), (η g).series.coeff (-l) =
      ∑ x ∈ M.divisorsAntidiagonal with x.1 ∣ l,
        x.2 * ∑ b, F.graphMultiplicity g x.2 (l / x.1) b * stdAddChar b ^ x.1 := by

  obtain ⟨f, hf, transform_eq⟩ := F.mem_poleCoeffs

  have inversion (k a d : ℕ) (g : SL(2, ZMod p)) :
      a * ∑ b, F.graphMultiplicity g a d b * stdAddChar b ^ k = heckeCoeff a k f (-d) g := by
    have multiplicity_eq (b) : F.graphMultiplicity g a d b =
        rowTransform !![(a : ZMod p), b; 0, d] fun Y => (f (Y * g.1)).series.coeff
          (-(a * d : ℕ)) := by
      have det_eq : (g⁻¹.1 * !![(a : ZMod p), b; 0, d]).det = (a * d : ℕ) := by simp [det_adjugate]
      simpa only [rowTransform_inv_mul, Rat.cast_natCast] using! (transform_eq _ _ det_eq).symm
    calc _ = a * ((p : ℂ)⁻¹ * ∑ b, (f (!![(k : ZMod p), b; 0, a] * g.1)).series.coeff
            (-(a * d : ℕ)) * stdAddChar (b * -(d : ZMod p))) := by
          simp only [multiplicity_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
            sum_rowTransform_mul]
      _ = _ := by simp [heckeCoeff, div_eq_mul_inv, mul_assoc, -cons_mul]
  refine ⟨⟨_, (hf.heckeOperator M).mem_regularFunctions⟩, fun g l => ?_⟩
  calc _ = ∑ x ∈ M.divisorsAntidiagonal with x.1 ∣ l, heckeCoeff x.2 x.1 f (-(l / x.1 : ℕ)) g := by
        simp +contextual [coeff_heckeOperator, sum_filter, Int.natCast_dvd_natCast,
          Int.neg_ediv_of_dvd]
    _ = _ := by simp only [inversion]

theorem exists_series_binomialProduct_dvd : ∃ S : SL(2, ZMod p) → ℂ⟦X⟧⟦X⟧, S ≠ 0 ∧
    (∀ g, binomialProduct stdAddChar (F.graphMultiplicity g) F.m₀ ∣ S g) ∧
    ∀ k, ∃ t : regularFunctions p,
      ∀ g, (t g).series = .single (-F.cuspOrder g : ℤ) 1 * ↑(coeff k (S g)) := by

  choose η poles using F.exists_regular_principalPart_eq_heckeSum
  let : Algebra ℚ (regularFunctions p) := .compHom _ (algebraMap ℚ ℂ)
  let Θ : (regularFunctions p)⟦X⟧ := ofPowerSums η
  let ev (g) := QSeriesFunction.series.comp <|
    (Pi.evalRingHom (fun _ => QSeriesFunction p) g).comp (regularFunctions p).val.toRingHom

  have multiple (g) : ∃ S, binomialProduct stdAddChar (F.graphMultiplicity g) F.m₀ ∣ S ∧
      ∀ k, ev g (coeff k Θ) = .single (-F.cuspOrder g : ℤ) 1 * ↑(coeff k S) := by
    simp only [← coeff_map (ev g), Θ, map_ofPowerSums]
    exact exists_binomialProduct_dvd_eq_ofPowerSums (F.graphMultiplicity_eq_zero g) stdAddChar
      fun M l _ => poles M g l
  choose S dvd coeff_eq using multiple
  refine ⟨S, fun zero => ?_, dvd, fun k => ⟨coeff k Θ, (coeff_eq · k)⟩⟩

  simpa [zero, Θ, constantCoeff_ofPowerSums] using coeff_eq 1 0

end Serre.BorcherdsInput
