import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the OpenAI formalization.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/DukePrimeDegree/Arithmetic/FieldDegree.lean
-/

namespace OAI







 

namespace DukePrimeDegree


 
theorem no_quadratic_intermediateField
    {K : Type*} [Field K] [NumberField K]
    (hprime : (Module.finrank ℚ K).Prime) (hdegree : 3 ≤ Module.finrank ℚ K)
    (F : IntermediateField ℚ K) : Module.finrank ℚ F ≠ 2 := by
  intro hquadratic
  have hdiv : Module.finrank ℚ F ∣ Module.finrank ℚ K :=
    Module.finrank_dvd_finrank_right ℚ F K
  rw [hquadratic] at hdiv
  rcases (Nat.dvd_prime hprime).mp hdiv with h | h
  · norm_num at h
  · omega

end DukePrimeDegree

end OAI
