import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHeightBounds.ProbeHeightBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapt the quantitative bound for lifting helper labels.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

theorem small_helper_lift : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (q : ℕ), q.Prime → (¬ (q : ℤ) ∣ g.e) →
    Real.log (q : ℝ) ≤ Real.exp (-399 * g.size) * g.height →
    ∃ z : g.σ → ℤ, g.label z ∧
      (∀ i, (q : ℤ) ^ g.s ∣ z i - g.z₀ i) ∧
      (∀ i, |(z i : ℝ)| ≤ Real.exp (Real.exp (-390 * g.size) * g.height))) := by
  intro g q hq hgood hqsize
  obtain ⟨z, hz, hdvd, hsize⟩ := g.lift q hq hgood
  refine ⟨z, hz, hdvd, fun i => (hsize i).trans (Real.exp_le_exp.mpr ?_)⟩
  change g.R * (log (q : ℝ) + g.H / exp^[30] g.K) ≤ exp (-390 * g.size) * g.height
  have hs : 1 ≤ g.size := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.size_large
  have hden : exp (399 * g.size) ≤ exp^[30] g.K := by
    refine le_trans ?_ g.tower_big
    apply Real.exp_monotone
    linarith only [Real.add_one_le_exp (10 ^ 5 * g.size), hs]
  have hquot : g.H / exp^[30] g.K ≤ exp (-399 * g.size) * g.height := by
    calc
      _ ≤ g.H / exp (399 * g.size) := div_le_div_of_nonneg_left g.H_pos.le (Real.exp_pos _) hden
      _ = exp (-399 * g.size) * g.H := by rw [show -399 * g.size = -(399 * g.size) by ring,
        Real.exp_neg, div_eq_mul_inv, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left g.H_le (Real.exp_pos _).le
  have hR : 0 ≤ g.R := le_trans (by norm_num) g.R_large
  have hexp : 2 * g.R ≤ exp (9 * g.size) := by
    linarith only [Real.add_one_le_exp (9 * g.size), hs, g.R_size]
  calc
    _ ≤ g.R * (2 * (exp (-399 * g.size) * g.height)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hqsize, hquot]) hR
    _ = (2 * g.R) * exp (-399 * g.size) * g.height := by ring
    _ ≤ exp (9 * g.size) * exp (-399 * g.size) * g.height :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le) g.height_pos.le
    _ = _ := by rw [← Real.exp_add, show 9 * g.size + -399 * g.size = -390 * g.size by ring]

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
