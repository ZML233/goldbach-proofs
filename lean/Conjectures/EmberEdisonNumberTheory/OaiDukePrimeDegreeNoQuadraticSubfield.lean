import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDukePrimeDegreeNoQuadraticSubfield.Upstream

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/DukePrimeDegree/Arithmetic/FieldDegree.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDukePrimeDegreeNoQuadraticSubfield : (∀ (K : Type) [Field K] [NumberField K],
      (Module.finrank ℚ K).Prime → 3 ≤ Module.finrank ℚ K →
      ∀ F : IntermediateField ℚ K, Module.finrank ℚ F ≠ 2) := by
  intro K _ _ hp hdegree F
  exact OAI.DukePrimeDegree.no_quadratic_intermediateField hp hdegree F
