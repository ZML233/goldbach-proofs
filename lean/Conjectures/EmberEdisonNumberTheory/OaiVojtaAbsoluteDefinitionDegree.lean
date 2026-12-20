import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaFieldOfDefinition.Geometry_AlgebraicPoint_FieldOfDefinition
import Conjectures.EmberEdisonNumberTheory.OaiVojtaFiniteFieldOfDefinition.Geometry_AlgebraicPoint_FiniteDefinitionField

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/AlgebraicPoint/TruncatedBoundOfClosedPoints.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaAbsoluteDefinitionDegree : (∀ {K : Type} [Field K] [NumberField K] {X : AlgebraicGeometry.Scheme.{0}}
      {π : Quiver.Hom X (AlgebraicGeometry.Sp K)} [AlgebraicGeometry.IsSeparated π] [AlgebraicGeometry.LocallyOfFiniteType π]
      (x : OAI.NumberTheory.Vojta.Geometry.AlgPoint π (AlgebraicClosure K)),
      Module.finrank ℚ x.field = Module.finrank K x.field * Module.finrank ℚ K ∧
        ∀ r : ℕ, Module.finrank ℚ x.field ≤ r * Module.finrank ℚ K ↔
          Module.finrank K x.field ≤ r) := by
  intro K _ _ X π _ _ x
  have hdeg : Module.finrank ℚ x.field = Module.finrank K x.field * Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K x.field, mul_comm]
  refine ⟨hdeg, fun r => ?_⟩
  rw [hdeg]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h Module.finrank_pos,
    fun h => Nat.mul_le_mul_right _ h⟩
