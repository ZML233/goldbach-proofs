import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Algebra.Rat

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/ShaFiniteness/Green/Amb.lean
   Original module: OAI.NumberTheory.ShaFiniteness.Green.Amb -/
/-!
# Ambient field conventions

We use `ℂ` as a common ambient overfield. Automorphisms of this
ambient are abstract field automorphisms; continuous automorphisms
would not suffice!
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

abbrev Amb := IntermediateField ℚ ℂ
abbrev AutC := ℂ ≃+* ℂ

/-- The algebraic numbers in ℂ. -/
def alg : Amb := algebraicClosure ℚ ℂ

def Fixes (g : AutC) (K : Amb) : Prop := ∀ z ∈ K, g z = z

end OAI.NumberTheory.ShaFiniteness
