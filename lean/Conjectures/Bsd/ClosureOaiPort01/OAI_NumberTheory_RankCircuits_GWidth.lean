import Mathlib.Probability.Distributions.Gaussian.Multivariate

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/RankCircuits/GWidth.lean
   Original module: OAI.NumberTheory.RankCircuits.GWidth -/
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gwidth (s : Finset E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ g, ⨆ x : s, ⟪(x:E),g⟫ ∂(stdGaussian E)

end OAI.NumberTheory.RankCircuits
