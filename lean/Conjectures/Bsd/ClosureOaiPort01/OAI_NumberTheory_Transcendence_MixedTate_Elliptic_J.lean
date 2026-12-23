import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/J.lean
   Original module: OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J -/
/-!
# The modular j function

The normalization used here is the modular invariant with Fourier expansion
`q⁻¹ + 744 + ...`, not `j/1728`. Derivatives use the upper half-plane coordinate:
ordinary `d/dτ`, not divided by `2πi`.

`JTheory` exposes the basic uniformizing properties, for use e.g. in
constructing modular curves.
-/

open UpperHalfPlane ModularForm MatrixGroups

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Klein's modular invariant. -/
def j (τ : ℍ) : ℂ :=
  E₄ τ ^ 3 / ModularForm.discriminant τ

def j' (τ : ℍ) : ℂ := deriv (j ∘ ofComplex) τ
def j'' (τ : ℍ) : ℂ := deriv (j' ∘ ofComplex) τ

open scoped Manifold in
/-- Basic uniformization properties. -/
class JTheory : Prop where
  holomorphic : MDiff j
  eq_iff {τ τ' : ℍ} : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ'
  surjective : Function.Surjective j

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
