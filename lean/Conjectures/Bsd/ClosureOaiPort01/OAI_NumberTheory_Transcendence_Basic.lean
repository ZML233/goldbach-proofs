import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/Transcendence/Basic.lean
   Original module: OAI.NumberTheory.Transcendence.Basic -/
/-! # Common field -/
namespace OAI.NumberTheory.Transcendence

/-- The algebraic numbers, inside ℂ. Use `↥qbar` or just `qbar` as type. -/
noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

-- Bridge for instance synthesis with the default ℚ-algebra instance (diamond
-- with the IntermediateField instance; defeq at default transparency).
instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ

end OAI.NumberTheory.Transcendence
