import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeTargetBound.ProbeTargetBound
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeRowBound.ProbeRowBound

/-
SPDX-License-Identifier: Apache-2.0
Adapt the target and helper probe size estimates.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

theorem probe_target_small (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ) (hT : 0 < T)
    (a : Bool) (b : g.Row T) (c : g.Deep T) :
    |(g.full T g.z₀ a b c : ℝ)| ≤ exp (3 * T * g.height) := by
  refine (g.probe_target_bound T hT a (g.q_deg a) le_rfl b c).trans (Real.exp_le_exp.mpr ?_)
  have hC : 1 ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
  have hm : g.margin ≤ g.C := by
    unfold margin
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hC, sq_nonneg (g.C - 1)]
  unfold height
  have hc : g.C + g.rate a + g.margin ≤ 12 * g.C := by linarith only [hm, g.rate_le a, hC]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg T)) g.H_pos.le
  convert h using 1
  ring

theorem probe_helper_tiny (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ) (hT : 0 < T)
    (z : g.σ → ℤ) (hz : ∀ i, |(z i : ℝ)| ≤ exp (exp (-390 * g.size) * g.height))
    (a : Bool) (b : g.Row T) :
    Finset.sum Finset.univ (fun c : g.Deep T => ‖g.full T z a b c‖) ≤
      exp (exp (-300 * g.size) * T * g.height) := by
  let s := g.size
  let r := exp (-390 * s) * g.height
  have hs : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.size_large
  have hr : 1 ≤ r := by
    calc
      1 ≤ exp (-390 * s + 10 ^ 5 * s) := Real.one_le_exp (by linarith only [hs])
      _ = exp (-390 * s) * exp (10 ^ 5 * s) := Real.exp_add ..
      _ ≤ r := mul_le_mul_of_nonneg_left g.height_big (Real.exp_pos _).le
  have hz' (i) : |(z i : ℝ)| + 1 ≤ exp (r + 1) := by
    rw [Real.exp_add]
    have hzi : |(z i : ℝ)| ≤ exp r := hz i
    have he : 1 ≤ exp r := Real.one_le_exp (by linarith only [hr])
    have h2 : (2 : ℝ) ≤ exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    nlinarith only [hzi, he, h2, mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h2)]
  refine (g.probe_row_l1_bound T hT (by linarith only [hr]) hz' a (g.q_deg a) b).trans
    (Real.exp_le_exp.mpr ?_)
  have hC : 1 ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
  have hm : g.margin ≤ g.C := by
    unfold margin
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hC, sq_nonneg (g.C - 1)]
  have hcs : g.C ≤ s := g.CK_order.trans g.K_size
  have hac : g.C + g.rate a + g.margin / 2 ≤ 3 * s := by
    linarith only [hm, g.rate_le a, hcs, hC]
  have hrow : (g.C + g.rate a + g.margin / 2) * g.K ≤ 3 * s ^ 2 := by
    calc
      _ ≤ (3 * s) * s := mul_le_mul hac g.K_size g.K_pos.le (by linarith only [hs])
      _ = _ := by ring
  have hs2r : s ≤ s ^ 2 * r := by
    calc
      s ≤ s ^ 2 := by nlinarith only [hs, sq_nonneg (s - 1)]
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg s) hr
  have htail : r + 1 ≤ 2 * r := by linarith only [hr]
  have hbound : g.R + (g.C + g.rate a + g.margin / 2) * g.K * (r + 1) ≤ 7 * s ^ 2 * r := by
    have htop := mul_le_mul hrow htail (by linarith only [hr]) (by positivity)
    nlinarith only [htop, g.R_size, hs2r]
  have hexp : 7 * s ^ 2 ≤ exp (90 * s) := by
    have h7 : (7 : ℝ) ≤ exp (88 * s) :=
      (by linarith only [hs] : (7 : ℝ) ≤ 88 * s + 1).trans (Real.add_one_le_exp _)
    have hx : s ≤ exp s := by linarith only [Real.add_one_le_exp s]
    calc
      _ ≤ exp (88 * s) * (exp s) ^ 2 :=
        mul_le_mul h7 (pow_le_pow_left₀ (by linarith only [hs]) hx 2) (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact congrArg exp (by norm_num <;> ring)
  have hlast : 7 * s ^ 2 * r ≤ exp (-300 * s) * g.height := by
    calc
      _ ≤ exp (90 * s) * r := mul_le_mul_of_nonneg_right hexp (by linarith only [hr])
      _ = _ := by
        change exp (90 * s) * (exp (-390 * s) * g.height) = _
        rw [← mul_assoc, ← Real.exp_add, show 90 * s + -390 * s = -300 * s by ring]
  change (T : ℝ) * g.R + ((g.C + g.rate a + g.margin / 2) * g.K * T) * (r + 1) ≤
    exp (-300 * s) * T * g.height
  calc
    _ = (g.R + (g.C + g.rate a + g.margin / 2) * g.K * (r + 1)) * T := by ring
    _ ≤ (exp (-300 * s) * g.height) * T :=
      mul_le_mul_of_nonneg_right (hbound.trans hlast) (Nat.cast_nonneg (α := ℝ) T)
    _ = _ := by ring

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
