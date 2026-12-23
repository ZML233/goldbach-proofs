import Mathlib.Analysis.SpecialFunctions.Exp

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/ShaFiniteness/Scale.lean
   Original module: OAI.NumberTheory.ShaFiniteness.Scale -/
/-!
# Positive scales
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

/-- Scale grid. -/
def scale (q : ℚ) : ℝ := Real.exp q

theorem scale_pos (q : ℚ) : 0 < scale q := Real.exp_pos _

theorem scale_add (p q : ℚ) : scale (p + q) = scale p * scale q := by
  rw [scale, Rat.cast_add, Real.exp_add]
  rfl

end OAI.NumberTheory.ShaFiniteness
