import QuarterResidual
import QuarterGRH

namespace QuarterFifth.Wide
open Filter Switch

def DirichletHypothesis : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem sieve_of_grh (h : DirichletHypothesis) : SieveInput :=
  KcTwoLin.core (Conjectures.Goldbach.GrhProgressionError h)

theorem upper_of_grh (h : DirichletHypothesis) :
    ∀ᶠ N : ℕ in atTop, Even N → ((small N).card : ℝ) ≤ 0.472 * theta N :=
  upper (sieve_of_grh h)

theorem residual_of_grh (h : DirichletHypothesis) {a : ℝ} (ha : a < 1/2) :
    ∀ᶠ N : ℕ in atTop, Even N →
      1.14986 * theta N ≤ ((pairs N).card:ℝ) + (outside N a).card +
        (layerCount N 3).card + (layerCount N 4).card :=
  residual (sieve_of_grh h) ha
end QuarterFifth.Wide
#print axioms QuarterFifth.Wide.upper_of_grh
#print axioms QuarterFifth.Wide.residual_of_grh
