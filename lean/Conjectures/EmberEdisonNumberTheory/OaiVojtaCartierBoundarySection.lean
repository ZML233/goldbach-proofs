import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geometry_Logarithmic_BoundaryLine
import Conjectures.EmberEdisonNumberTheory.OaiVojtaCartierBoundarySection.Geometry_Logarithmic_Boundary

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Logarithmic/Boundary.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaCartierBoundarySection : (∀ (X : AlgebraicGeometry.Scheme.{0}) (D : Set X) (x : X),
      IsClosed D → (OAI.NumberTheory.Vojta.Geometry.boundaryIdeal D).IsCartier →
      (IsUnit (OAI.NumberTheory.Vojta.Geometry.boundarySection D x) ↔ x ∉ D)) := by
  intro X D x hD hCartier
  exact OAI.NumberTheory.Vojta.Geometry.isUnit_boundarySection hD hCartier
