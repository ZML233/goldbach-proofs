import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHeightBounds.ProbeHeightBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapt the quantitative helper-prime scale bounds.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

theorem simulation_prime_budget : (∀ g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement,
  10 ≤ Real.exp (-400 * g.size) * g.height ∧
    (g.scale.N : ℝ) + 2 * (g.C * g.H) ≤ Real.exp (Real.exp (-400 * g.size) * g.height)) := by
  intro g
  let s := g.size
  let H := g.height
  let L := exp (-400 * s) * H
  change 10 ≤ L ∧ (g.scale.N : ℝ) + 2 * (g.C * g.H) ≤ exp L
  have hs : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.size_large
  have hL : 99600 * s + 1 ≤ L := by
    calc
      _ ≤ exp (99600 * s) := Real.add_one_le_exp _
      _ = exp (-400 * s) * exp (10 ^ 5 * s) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g.height_big (Real.exp_pos _).le
  have h10 : 10 ≤ L := by linarith only [hL, hs]
  refine ⟨h10, ?_⟩
  have hN : g.scale.N = ⌈exp (1000 * s)⌉₊ := by
    unfold OAI.NumberTheory.ABC.Scale.N s size
    rw [← mul_assoc]
  have hCH : g.C * g.H = H / 4 := by dsimp [H, height]; ring
  have hfactor : 4 ≤ exp (99000 * s) :=
    (by linarith only [hs] : (4 : ℝ) ≤ 99000 * s + 1).trans (Real.add_one_le_exp _)
  have hsmall : exp (1000 * s) + 1 ≤ H / 2 := by
    have he : 1 ≤ exp (1000 * s) := Real.one_le_exp (by linarith only [hs])
    have hh : 4 * exp (1000 * s) ≤ H := by
      calc
        _ ≤ exp (99000 * s) * exp (1000 * s) := mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
        _ = exp (10 ^ 5 * s) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := g.height_big
    linarith only [he, hh]
  have hcount : (g.scale.N : ℝ) ≤ H / 2 := by
    rw [hN]
    exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans hsmall
  have hrec : exp (400 * s) * L = H := by
    change exp (400 * s) * (exp (-400 * s) * H) = H
    rw [← mul_assoc, ← Real.exp_add, show 400 * s + -400 * s = 0 by ring, Real.exp_zero, one_mul]
  have hhalf : L ≤ exp (L / 2) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by linarith only [h10])
    nlinarith only [h, h10, sq_nonneg (L - 10)]
  have hLbig : 400 * s + L / 2 ≤ L := by linarith only [hL, hs]
  have hH : H ≤ exp L := by
    calc
      H = exp (400 * s) * L := hrec.symm
      _ ≤ exp (400 * s) * exp (L / 2) := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
      _ = exp (400 * s + L / 2) := (Real.exp_add ..).symm
      _ ≤ _ := Real.exp_monotone hLbig
  linarith only [hcount, hCH, hH]

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
