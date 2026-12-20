import Conjectures.BrownianBuriedPoints.FiniteArms.Linear

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

theorem wedge_suffices {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hw : Cuts.WedgeEstimate (P.prod P)) : ∃ v : ℕ → ℝ, ok (P.prod P) v :=
  Cuts.many_angles hB (Cuts.linear_chance hB) hw

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
