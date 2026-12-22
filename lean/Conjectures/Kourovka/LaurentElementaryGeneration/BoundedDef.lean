import Conjectures.Kourovka.LaurentElementaryGeneration.Common

noncomputable section

namespace LaurentSteps.Reduction

/-- Uniform degree bound on representatives of the multiples of B modulo A. -/
def Bounded (A B : Poly) : Prop :=
  ∃ d : ℕ, ∀ P : Poly, ∃ Q R : Poly, B * P = A * Q + R ∧ R.natDegree ≤ d

end LaurentSteps.Reduction
