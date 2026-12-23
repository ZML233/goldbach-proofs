import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Definitions/EllipticCurve/GaloisAction.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open scoped Classical

namespace WeierstrassCurve

variable {F : Type} [Field F]

abbrev GeometricPoint (W : WeierstrassCurve F) : Type :=
  (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def galoisAction (W : WeierstrassCurve F) (σ : Gal(AlgebraicClosure F/F)) :
    W.GeometricPoint →+ W.GeometricPoint :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def HasComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∃ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = σ W.c₄ / 12 ∧ L.g₃ = σ W.c₆ / 216 ∧
    ∃ α : ℂ, (∀ n : ℤ, α ≠ n) ∧ ∀ ω ∈ L.lattice, α * ω ∈ L.lattice

end WeierstrassCurve
