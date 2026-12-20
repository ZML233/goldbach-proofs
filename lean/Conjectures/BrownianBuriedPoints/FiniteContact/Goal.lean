import Conjectures.BrownianBuriedPoints.FiniteContact.Route

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets, Excursions and Intersection modules.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def LocalChance (μ : Measure Ω) (Q : Set ℂ → Prop) (z : ℂ) :=
  ∃ p : ℝ, 0 < p ∧ ∀ᶠ x in 𝓝 z, p ≤ μ.real (trial Q 1 x)

def band : Set ℂ := {z | 1/2 < ‖z‖ ∧ ‖z‖ < 2}

def Feasible (μ : Measure Ω) (Q : Set ℂ → Prop) := ∀ z ∈ band, LocalChance μ Q z

theorem sufficient {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (hl : Limits (P.prod P))
    (perform : ∀ Q, Plan (P.prod P) Q → Feasible (P.prod P) Q)
    (rescale : ∀ L : Layout (P.prod P), Feasible (P.prod P) (present (L.route 1 2)) →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ L.links.uniform (P.prod P) p) :
    (∀ᶠ f in ae (P.prod P), Good (T f 1)) ∧
      (P.prod P) {f | ¬IsTotallyDisconnected (KSet (T f 1))} = 0 := by
  apply reduction hB hl
  intro h
  obtain ⟨D⟩ := lock_exists hB h
  obtain ⟨L⟩ := layout_exists D
  exact ⟨L.links,rescale L (perform _ L.chain)⟩

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
