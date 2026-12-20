import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHeightBounds.ProbeHeightBounds
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegerJacobianBound.Geometry_Jacobian_IntegerProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ),
      let j : ℕ := ⌊2 * g.scale.rho * (T : ℝ)⌋₊
      let rate := fun a : Bool ↦ bif a then g.C else g.d - 1 / g.C + 1 / (4 * g.C)
      let q := fun a : Bool ↦ bif a then g.m₀ else (1 : MvPolynomial g.σ ℤ)
      ⌊g.scale.rho * (T : ℝ)⌋₊ ≤ j ∧ 3 * j ≤ T ∧
      ∀ a : Bool, 0 < T →
        ((⌈rate a * g.K * (T : ℝ) + 2 * (j : ℝ) * (q a).totalDegree⌉₊ + j : ℕ) : ℝ) ≤
          g.K ^ 2 * (T : ℝ)) := by
  intro g T
  refine ⟨OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.shallow_le g T, OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.three_depth_le g T, ?_⟩
  intro a hT
  cases a
  · exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.L_bound g T hT false
  · exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.L_bound g T hT true
