import Mathlib.Probability.Distributions.Gaussian.Multivariate

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/Transcendence/TensorRate/Width.lean
   Original module: OAI.NumberTheory.Transcendence.TensorRate.Width -/
/-!
# Normalized Gaussian mean width

Small definition module. Generalizes the existing `OAI.NumberTheory.Transcendence.Tensor.Flat.width`;
cf. also the existing `SpectralBooks.meanWidth` on nonempty configurations in
`OAI/LinearAlgebra/SpectralBooks/Width.lean`.
-/

section

namespace OAI.NumberTheory.Transcendence.TensorRate

open ProbabilityTheory
open scoped RealInnerProductSpace Classical

/-- Gaussian mean width, normalized to return the length on a segment.
Returns zero also on the empty set. -/
noncomputable def W {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (S : Finset E) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian E)
  else 0

end OAI.NumberTheory.Transcendence.TensorRate
