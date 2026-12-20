import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeTargetBound.ProbeTargetBound
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeDivisibility.ProbeDivisibility

/-
SPDX-License-Identifier: Apache-2.0
Combine the archived target bound with Taylor divisibility and explicit scale comparisons.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open MvPolynomial
open Real (exp log)

theorem probe_target_gain : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ), 0 < T →
  ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧
    (∀ (b : g.Row T) (c : g.Deep T), |(g.full T g.z₀ false b c : ℝ)| ≤ Real.exp e) ∧
    (∀ (b : g.Row T) (c : g.Deep T), d ∣ g.full T g.z₀ true b c) ∧
    e + g.scale.zeta * T * g.height ≤ Real.log |(d : ℝ)|) := by
  intro g T hT
  refine ⟨_, eval g.z₀ g.m₀ ^ (T - 3 * g.depth T), pow_ne_zero _ g.nonvanishing,
    g.probe_target_bound T hT false (A := 0) ?_ g.C_pos.le,
    g.probe_target_divisibility T, ?_⟩
  · change ((1 : MvPolynomial g.σ ℤ).totalDegree : ℝ) ≤ 0 * g.K
    simp
  have hH := g.H_pos
  rw [Int.cast_pow, abs_pow, Real.log_pow, g.value, Nat.cast_sub (g.three_depth_le T),
    Nat.cast_mul, Nat.cast_ofNat, rate, zero_add]
  have hcharge : 3 * (g.depth T : ℝ) * g.d * g.H + g.scale.zeta * T * g.height ≤
      2 * g.margin * T * g.H := by
    have hC : (10 : ℝ) ≤ g.C := (by norm_num : (10 : ℝ) ≤ 10 ^ 10).trans g.hC
    have hSlarge : 20 * g.C ^ 2 ≤ g.scale.S := by
      have hC2 : (20 : ℝ) ≤ g.C ^ 2 := (by norm_num : (20 : ℝ) ≤ 10 ^ 2).trans
        (pow_le_pow_left₀ (by norm_num) hC 2)
      calc
        _ ≤ g.C ^ 2 * g.C ^ 2 := mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
        _ = _ := by rw [g.scale_S]; ring
    have hS : 1 ≤ g.scale.S := by
      have hc2 : (100 : ℝ) ≤ g.C ^ 2 :=
        (by norm_num : (100 : ℝ) ≤ 10 ^ 2).trans
          (pow_le_pow_left₀ (by norm_num) hC 2)
      linarith only [hc2, hSlarge]
    have hSp : 0 < g.scale.S := zero_lt_one.trans_le hS
    have hρ : g.scale.rho ≤ g.scale.zeta := by
      unfold OAI.NumberTheory.ABC.Scale.rho OAI.NumberTheory.ABC.Scale.zeta
      apply one_div_le_one_div_of_le hSp
      calc
        _ ≤ g.scale.S * g.scale.S := by simpa using mul_le_mul_of_nonneg_left hS hSp.le
        _ = g.scale.S ^ 2 := by ring
        _ ≤ g.scale.S ^ 2 * g.scale.S := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hS (sq_nonneg g.scale.S)
        _ = _ := by ring
    have hsmall : 10 * g.C * g.scale.zeta ≤ 2 * g.margin := by
      unfold OAI.NumberTheory.ABC.Scale.zeta margin
      calc
        _ = (10 * g.C) / g.scale.S := by ring
        _ ≤ 1 / (2 * g.C) := (div_le_div_iff₀ hSp (mul_pos (by norm_num) g.C_pos)).2
          (by nlinarith only [hSlarge])
        _ = _ := by ring
    have hdepth : (g.depth T : ℝ) * g.d ≤ (2 * g.scale.zeta * T) * g.C :=
      mul_le_mul ((g.depth_le T).trans (by gcongr)) g.hd'
        ((div_nonneg zero_le_one g.C_pos.le).trans g.hd) (by
          unfold OAI.NumberTheory.ABC.Scale.zeta
          positivity)
    have hloss := mul_le_mul_of_nonneg_right hdepth g.H_pos.le
    have hbudget := mul_le_mul_of_nonneg_right hsmall
      (mul_nonneg (Nat.cast_nonneg T) g.H_pos.le)
    unfold height
    linear_combination 3 * hloss + hbudget
  linear_combination hcharge + (T : ℝ) * g.H * g.low_plus

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
