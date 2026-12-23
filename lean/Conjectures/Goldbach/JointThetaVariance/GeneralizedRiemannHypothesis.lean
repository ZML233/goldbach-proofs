import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.DirichletLFunctions.ConductorZeros
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.RiemannHypothesis

-- Adapted from lixiang90, AnalyticNumberTheory, Apache-2.0.
-- Revision ee0c5f6412e1e6b564f60fda355415ff90173ee3, GeneralizedRiemannHypothesis.lean.
-- Changed module paths, namespaces, comments and spacing for Goldbach.

namespace LixiangAnalyticNumberTheory.DirichletLFunctions

def GeneralizedRiemannHypothesisProp : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1/2

theorem generalizedRiemannHypothesisProp_iff_primitive :
    GeneralizedRiemannHypothesisProp ↔
      ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
        ∀ {s : ℂ}, χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1/2 := by
  constructor
  · intro h d _ χ _ s hs hl hu
    exact h χ hs hl hu
  · intro h q _ χ s hs hl hu
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have he := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level χ.primitiveCharacter hl hu).1
    rw [χ.changeLevel_primitiveCharacter] at he
    exact h χ.primitiveCharacter χ.primitiveCharacter_isPrimitive (he.mp hs) hl hu

theorem GeneralizedRiemannHypothesisProp.riemannHypothesisProp (h : GeneralizedRiemannHypothesisProp) :
    LixiangAnalyticNumberTheory.RiemannZeta.RiemannHypothesisProp := by
  intro s hs hl hu
  exact h (1 : DirichletCharacter ℂ 1) (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hs) hl hu

end LixiangAnalyticNumberTheory.DirichletLFunctions
