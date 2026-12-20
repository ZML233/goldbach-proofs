import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanDecay
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PaperMain

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of OpenAIJointDickman.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/PaperMain.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity : (by
  classical
  exact
    let density := fun (P : ℕ → Prop) (X : ℝ) =>
      ((((Finset.Icc 2 ⌊X⌋₊).filter P).card : ℝ) / X)
    (∀ (a b : ℝ), 0 < a → a < 1 → 0 < b → b < 1 →
      Filter.Tendsto (density (fun n =>
        (n.maxPrimeFac : ℝ) ≤ (n : ℝ) ^ a ∧ ((n + 1).maxPrimeFac : ℝ) ≤ (n : ℝ) ^ b))
        Filter.atTop (nhds (OAI.Erdos970.NumberTheoryLean.Dickman.rho (1 / a) *
          OAI.Erdos970.NumberTheoryLean.Dickman.rho (1 / b)))) ∧
      Filter.Tendsto (density (fun n => n.maxPrimeFac < (n + 1).maxPrimeFac)) Filter.atTop (nhds (1 / 2)) ∧
      Filter.Tendsto (density (fun n => (n + 1).maxPrimeFac < n.maxPrimeFac)) Filter.atTop (nhds (1 / 2))) := by
  classical
  intro density
  exact ⟨fun a b ha ha1 hb hb1 => OAI.JointDickmanPaper.joint_law a b ha ha1 hb hb1,
    OAI.JointDickmanPaper.increasing_order, OAI.JointDickmanPaper.decreasing_order⟩
