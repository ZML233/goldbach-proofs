import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeRowBound.ProbeRowBound

/-
SPDX-License-Identifier: Apache-2.0
Adapt the target estimate and replace the scale tactic with explicit inequalities.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open MvPolynomial
variable (g : JetAgreement) (T : ℕ)

theorem probe_target_bound (hT : 0 < T)
    (a : Bool) {A : ℝ} (hA : ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K) (hAC : A ≤ g.C)
    (b : g.Row T) (c : g.Deep T) :
    |(g.full T g.z₀ a b c : ℝ)| ≤ exp ((A + g.rate a + g.margin) * T * g.H) := by
  have := g.K_pos
  have := g.H_pos
  have hz (i) : |(g.z₀ i : ℝ)| + 1 ≤ exp (g.H / g.K + 2) := by
    rw [Real.exp_add]
    linear_combination g.small i + Real.one_le_exp (div_nonneg g.H_pos.le g.K_pos.le)
      + exp (g.H / g.K) * Real.add_one_le_exp 2
  rw [← Int.norm_eq_abs]
  refine (Finset.single_le_sum (f := fun c ↦ ‖g.full T g.z₀ a b c‖) (by intros; positivity)
    (Finset.mem_univ c)).trans ((g.probe_row_l1_bound T hT (by positivity) hz a hA b).trans
      (Real.exp_le_exp.mpr ?_))
  have he : g.R + 2 * (A + g.rate a + g.margin / 2) * g.K ≤ g.margin / 2 * g.H := by
    have hs1 : (1 : ℝ) ≤ g.size := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.size_large
    have hs0 : (0 : ℝ) ≤ g.size := zero_le_one.trans hs1
    have hC1 : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
    have hCsize : g.C ≤ g.size := g.CK_order.trans g.K_size
    have hmargin : g.margin / 2 ≤ g.C := by
      unfold margin
      have hden : (0 : ℝ) < 4 * g.C := mul_pos (by norm_num) g.C_pos
      have hle : 1 / (4 * g.C) ≤ 1 := (div_le_iff₀ hden).2 (by linarith only [hC1])
      linarith only [hC1, hle]
    have hL : g.R + 2 * (A + g.rate a + g.margin / 2) * g.K ≤ 7 * g.size ^ 2 := by
      calc
        _ ≤ g.size + (2 * (3 * g.C)) * g.K := add_le_add g.R_size
          (mul_le_mul_of_nonneg_right (by linarith only [hAC, g.rate_le a, hmargin]) g.K_pos.le)
        _ ≤ g.size + 6 * g.size * g.size := by
          have h := mul_le_mul hCsize g.K_size g.K_pos.le hs0
          linarith only [h]
        _ ≤ 7 * g.size ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hs1 hs0]
    have hhalf : (0 : ℝ) ≤ 50000 * g.size := mul_nonneg (by norm_num) hs0
    have hsq : 56 * g.size ^ 2 ≤ exp (50000 * g.size) := by
      have h := Real.quadratic_le_exp_of_nonneg hhalf
      nlinarith only [h, hs0, sq_nonneg g.size]
    have hlin : g.size ≤ exp (50000 * g.size) := by
      linarith only [Real.add_one_le_exp (50000 * g.size), hs0]
    have hH : 56 * g.size ^ 3 ≤ g.H := by
      calc
        _ = (56 * g.size ^ 2) * g.size := by ring
        _ ≤ exp (50000 * g.size) * exp (50000 * g.size) :=
          mul_le_mul hsq hlin hs0 (Real.exp_pos _).le
        _ = exp (10 ^ 5 * g.size) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ _ := g.H_big
    have hden : (0 : ℝ) < 8 * g.C := mul_pos (by norm_num) g.C_pos
    have hcharge : (7 * g.size ^ 2) * (8 * g.C) ≤ g.H := by
      have h := mul_le_mul_of_nonneg_left hCsize (show 0 ≤ 56 * g.size ^ 2 by positivity)
      nlinarith only [h, hH]
    calc
      _ ≤ 7 * g.size ^ 2 := hL
      _ ≤ g.H / (8 * g.C) := (le_div_iff₀ hden).2 hcharge
      _ = _ := by
        unfold margin
        field_simp [g.C_pos.ne']
        <;> ring
  linear_combination (T : ℝ) * he +
    (A + g.rate a + g.margin / 2) * (T : ℝ) * div_mul_cancel₀ g.H g.K_pos.ne'

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
