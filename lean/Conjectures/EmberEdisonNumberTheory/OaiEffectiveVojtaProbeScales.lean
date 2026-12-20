import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Obstruction_JetAgreement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeScales.ProbeScales

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeScales : (∀ g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement,
       let R := Real.exp (Real.exp g.K)
       let Q : ℕ := 2 ^ Nat.ceil R
       Real.exp (Real.exp (Real.exp (g.C ^ 4))) ≤ g.K ∧
       g.C ^ 100 ≤ g.K ∧ (10 : ℝ) ^ 10 ≤ g.K ∧
       g.K ^ 100 ≤ R ∧ (10 : ℝ) ^ 10 ≤ R ∧ R ^ 100 ≤ (Q : ℝ)) := by
  intro g
  exact ⟨g.K_lo, g.K_big, g.K_large, g.R_big, g.R_large, g.Q_big⟩
