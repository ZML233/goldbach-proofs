import Conjectures.Cuts.Refuted2b46e117c8f7ef20b929a15.Unit04
import Conjectures.Cuts.Refuted2b46e117c8f7ef20b929a15.Grading
import Conjectures.Cuts.Refuted2b46e117c8f7ef20b929a15.Constant

/-
SPDX-License-Identifier: Apache-2.0
The cancellation theorem and its supporting results in Unit01 through Unit04
are adapted from OpenAI, An explicit failure of complex affine-space cancellation.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Algebra/AffineCancellation
The modules were grouped, imports changed, and proofs adapted for version 4.36.0.
The license is included as LICENSE in the repository root.
The frozen statement follows the Formal Conjectures Authors, 2026,
FormalConjectures/Wikipedia/LinearizationConjecture.lean, Apache-2.0.

Transporting the polynomial grading along the cylinder isomorphism would
give five homogeneous generators. At least one has vanishing constant term.
The remaining four would make the base a polynomial algebra by dimension.
-/

open OAI.ComplexCancellation


theorem Conjectures.Cuts.Refuted2b46e117c8f7ef20b929a15 : ¬ (by
  classical
  exact
    ∀ n : ℕ, ∀ (A : ℤ → Submodule ℂ (MvPolynomial (Fin n) ℂ)) [GradedAlgebra A],
     ∃ y : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, SetLike.IsHomogeneousElem A (y i)) ∧ Algebra.adjoin ℂ (Set.range y) = ⊤) := by
  intro h
  obtain ⟨_, hdom, hdim, ⟨e⟩, hne⟩ := OAI.ComplexCancellation.main
  letI : IsDomain A := hdom
  obtain ⟨y, hy, hgen⟩ := GradingCounter.get_generators A e (h 5)
  exact hne (GradingCounter.get_equiv A hdim y hy hgen)
