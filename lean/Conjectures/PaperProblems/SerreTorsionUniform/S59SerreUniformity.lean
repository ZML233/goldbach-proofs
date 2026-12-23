import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.PaperProblems.SerreTorsionUniform.S00GaloisAction
import Conjectures.PaperProblems.SerreTorsionUniform.S43Explicit

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField Module Matrix
open scoped Classical AddSubgroup

namespace Theorems

theorem serre_uniformity (F : Type) [Field F] [NumberField F] :
    ∃ B : ℕ, ∀ (E : WeierstrassCurve F) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ p : ℕ, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure F/F), ∀ P, E.galoisAction σ P.1 = φ P := by

  obtain ⟨b, hb⟩ : ∃ b : ℕ, 145 ≤ b := ⟨_, le_rfl⟩
  refine ⟨max (2 ^ 2 ^ b * finrank ℚ F ^ 4) (discr F).natAbs, fun E _ not_cm p prime large ↦ ?_⟩
  obtain ⟨threshold_lt, discr_lt⟩ := max_lt_iff.1 large
  exact (Serre.hasLargeImage not_cm hb prime threshold_lt).exists_galoisAction_eq fun dvd ↦
    discr_lt.not_ge (Int.natAbs_le_of_dvd_ne_zero dvd (discr_ne_zero F))

theorem serre_uniformity_explicit {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (not_cm : ¬E.HasComplexMultiplication) {p : ℕ} (prime : p.Prime)
    (large : 2 ^ 2 ^ 145 * finrank ℚ F ^ 4 < p) :
    ∃ e : (Fin 2 → ZMod p) ≃+ E.GeometricPoint[p],
      ∀ g : GL (Fin 2) (ZMod p), g.1.det = 1 ∨ ¬(p : ℤ) ∣ discr F →
        ∃ σ : Gal(AlgebraicClosure F/F), ∀ v, E.galoisAction σ (e v) = e (g.1 *ᵥ v) :=
  (Serre.hasLargeImage not_cm le_rfl prime large).exists_addEquiv

theorem serre_uniformity_rat (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (not_cm : ¬E.HasComplexMultiplication) {p : ℕ} (prime : p.Prime) (large : 2 ^ 2 ^ 145 < p)
    (φ : AddAut E.GeometricPoint[p]) :
    ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P := by
  have unramified : ¬(p : ℤ) ∣ discr ℚ := discr_rat ▸ mod_cast prime.not_dvd_one
  have image {b : ℕ} (hb : 145 ≤ b) (lt : 2 ^ 2 ^ b < p) : Serre.HasLargeImage E p :=
    Serre.hasLargeImage not_cm hb prime (by simpa)
  exact (image le_rfl large).exists_galoisAction_eq unramified φ

end Theorems
