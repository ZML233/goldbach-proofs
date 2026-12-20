import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiPiProjectiveSectionReindex.Geometry.ProjectiveSectionReindex

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/PiExponent/Geometry/ProjectiveSectionReindex.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPiProjectiveSectionReindex : (∀ {K R σ τ : Type} [CommRing K] [CommRing R]
    (k : K →+* R) (a : σ → R) (e : τ ≃ σ),
    Function.Surjective (MvPolynomial.eval₂Hom k a) →
    Function.Surjective (MvPolynomial.eval₂Hom k (a ∘ e))) := by
  exact OAI.PiExponentSeshadri.Projective.eval₂_surjective_reindex
