import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaDescentAlgebra.LambdaDescent

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748LinearFactorReconstruction : (∀ {K : Type} [Field K] (ω : K), (3 : K) ≠ 0 → IsPrimitiveRoot ω 3 →
      ∀ u v w : K,
        (1 - ω ^ 2) * (v - ω * u) = (1 - ω) * (w - ω ^ 2 * u) ↔
          ∃! xy : K × K, (xy.1 + xy.2, ω * xy.1 + xy.2, ω ^ 2 * xy.1 + xy.2) = (u, v, w)) := by
  intro K hK ω h3 hω u v w
  let c : OEIS.A060748.CubeRootData K := ⟨ω, h3, hω⟩
  let triple := c.mixedLinearFactors
  constructor
  · intro h
    refine ⟨c.reconstructMixed u v w, c.reconstructMixed_spec h, ?_⟩
    intro xy hxy
    have hs := c.reconstructMixed_spec (u := u) (v := v) (w := w) h
    have heq : triple xy.1 xy.2 =
        triple (c.reconstructMixed u v w).1 (c.reconstructMixed u v w).2 :=
      (show triple xy.1 xy.2 = (u, v, w) from hxy).trans hs.symm
    exact Prod.ext (c.mixedLinearFactors_unique heq).1 (c.mixedLinearFactors_unique heq).2
  · rintro ⟨xy, hxy, _⟩
    have heq : triple xy.1 xy.2 = (u, v, w) := hxy
    have h : c.mixedCompatible (triple xy.1 xy.2).1
        (triple xy.1 xy.2).2.1 (triple xy.1 xy.2).2.2 :=
      c.mixedCompatible_mixedLinearFactors xy.1 xy.2
    rw [heq] at h
    exact h
