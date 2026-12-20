import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHeightBounds.ProbeHeightBounds
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegerJacobianBound.Geometry_Jacobian_IntegerProbes

/-
SPDX-License-Identifier: Apache-2.0
Adapt the Taylor probes and prove the asymptotic scale bounds explicitly.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

/-- Loss affordable at several separate stages. -/
def margin : ℝ := 1 / (4 * g.C)

/-- Low degree per `K` in the glued agreement. -/
def low : ℝ := g.d - 1 / g.C

lemma margin_pos : 0 < g.margin := by unfold margin; have := g.C_pos; positivity

lemma low_nn : 0 ≤ g.low := sub_nonneg.mpr g.hd

lemma low_plus : g.low + 4 * g.margin = g.d := by
  unfold low margin
  rw [show 1 / (4 * g.C) = 1 / 4 * (1 / g.C) by rw [one_div_mul_one_div]]
  ring

/-- Residual weight-degree budget per `K`, allowing amplification on the low side
(`false`). -/
def rate : Bool → ℝ
  | false => g.low + g.margin
  | true => g.C

lemma rate_nn (a : Bool) : 0 ≤ g.rate a := by
  cases a
  · exact add_nonneg g.low_nn g.margin_pos.le
  · exact g.C_pos.le

lemma rate_le (a : Bool) : g.rate a ≤ g.C := by
  cases a
  · refine le_trans ?_ g.hd'
    rw [← g.low_plus, rate]
    apply add_le_add le_rfl
    exact le_mul_of_one_le_left g.margin_pos.le (by norm_num)
  · exact le_rfl

/-- There are just two multipliers (`1` and `m₀`). -/
def plan : Plan g.σ Bool where
  q := fun
    | false => 1
    | true => g.m₀
  K a := g.rate a * g.K
  K_nn a := mul_nonneg (g.rate_nn a) g.K_pos.le

lemma rho_pos : 0 < g.scale.rho := by
  unfold OAI.NumberTheory.ABC.Scale.rho; rw [g.scale_S]; have := g.C_pos; positivity

lemma rho_small : g.scale.rho ≤ 1 / 100 := by
  unfold OAI.NumberTheory.ABC.Scale.rho
  have hS : (100 : ℝ) ≤ g.scale.S := (by norm_num : (100 : ℝ) ≤ 10 ^ 10).trans g.scale.hS
  have hS1 : (1 : ℝ) ≤ g.scale.S := (by norm_num : (1 : ℝ) ≤ 100).trans hS
  have hpow := hS.trans (le_self_pow₀ hS1 (by decide : (3 : ℕ) ≠ 0))
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hpow

private lemma rho_mul_sq_le : g.scale.rho * (64 * g.C ^ 2) ≤ 1 := by
  unfold OAI.NumberTheory.ABC.Scale.rho
  rw [g.scale_S, ← pow_mul, show (4 * 3 : ℕ) = 12 by decide,
    div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ (pow_pos g.C_pos _)).2
  rw [one_mul]
  have hC : (64 : ℝ) ≤ g.C := (by norm_num : (64 : ℝ) ≤ 10 ^ 10).trans g.hC
  have hC1 : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 64).trans hC
  calc
    64 * g.C ^ 2 ≤ g.C * g.C ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    _ = g.C ^ 3 := by ring
    _ ≤ g.C ^ 12 := pow_le_pow_right₀ hC1 (by decide)

private lemma thirtytwo_mul_C_le_K : 32 * g.C ≤ g.K := by
  have hC : (32 : ℝ) ≤ g.C := (by norm_num : (32 : ℝ) ≤ 10 ^ 10).trans g.hC
  have hC1 : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 32).trans hC
  calc
    32 * g.C ≤ g.C * g.C := mul_le_mul_of_nonneg_right hC g.C_pos.le
    _ = g.C ^ 2 := by ring
    _ ≤ g.C ^ 100 := pow_le_pow_right₀ hC1 (by decide)
    _ ≤ g.K := g.K_big

lemma q_deg (a : Bool) : ((g.plan.q a).totalDegree : ℝ) ≤ g.C * g.K := by
  cases a
  · change ((1 : MvPolynomial g.σ ℤ).totalDegree : ℝ) ≤ _
    rw [MvPolynomial.totalDegree_one, Nat.cast_zero]
    exact mul_nonneg g.C_pos.le g.K_pos.le
  · exact g.degree

variable (T : ℕ)

/-- Full Taylor depth. -/
def depth : ℕ := J g.scale.rho T

/-- Output Taylor depth. -/
def shallow : ℕ := ⌊g.scale.rho * T⌋₊

abbrev Row := g.plan.Row T (g.depth T)
abbrev Col := Mon g.σ (g.shallow T)
abbrev Deep := Mon g.σ (g.depth T)

/-- Full probes with deeper columns to be used in the simulation. -/
def full (z : g.σ → ℤ) (a : Bool) : Matrix (g.Row T) (g.Deep T) ℤ :=
  g.plan.S T (g.depth T) z a

lemma shallow_le : g.shallow T ≤ g.depth T := by
  apply Nat.floor_mono
  have := g.rho_pos
  gcongr
  exact le_mul_of_one_le_left this.le (by norm_num)

/-- Restricted columns include in deep ones. -/
def inc (c : g.Col T) : g.Deep T := ⟨c.val, c.le.trans (g.shallow_le T)⟩

lemma inc_inj : Function.Injective (g.inc T) :=
  fun _ _ h ↦ Mon.ext (congrArg (fun c : g.Deep T ↦ c.val) h)

lemma depth_le : (g.depth T : ℝ) ≤ 2 * g.scale.rho * T :=
  OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.J_le g.rho_pos.le T

lemma three_depth_le : 3 * g.depth T ≤ T :=
  OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.three_J_le_nat g.rho_pos.le g.rho_small T

/-- Row degree cutoffs. The cost beyond the main rate is bounded by
half the margin. -/
lemma L_le (hT : 0 < T) (a : Bool) :
    (g.plan.L T (g.depth T) a : ℝ) ≤ (g.rate a + g.margin / 2) * g.K * T := by
  let j := g.depth T
  have hcast : (1 : ℝ) ≤ T := by exact_mod_cast hT
  rw [Plan.L, Nat.cast_add]
  have hk : 0 ≤ g.plan.K a := g.plan.K_nn a
  refine le_trans (add_le_add (Nat.ceil_lt_add_one (by positivity)).le le_rfl) ?_
  have htail : 2 * (j : ℝ) * (g.plan.q a).totalDegree + 1 + j ≤ g.margin / 2 * g.K * T := by
    have hden : 0 < 16 * g.C := mul_pos (by norm_num) g.C_pos
    have hdeg : 0 ≤ ((g.plan.q a).totalDegree : ℝ) := Nat.cast_nonneg _
    have hKT : 0 ≤ g.K * (T : ℝ) := mul_nonneg g.K_pos.le (Nat.cast_nonneg T)
    have hrhoT : 0 ≤ 2 * g.scale.rho * (T : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) g.rho_pos.le) (Nat.cast_nonneg T)
    have hterm : 2 * (j : ℝ) * (g.plan.q a).totalDegree ≤ g.K * T / (16 * g.C) := by
      apply (le_div_iff₀ hden).2
      calc
        _ ≤ 2 * (2 * g.scale.rho * T) * (g.C * g.K) * (16 * g.C) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left (g.depth_le T) (by norm_num))
              (g.q_deg a) hdeg (mul_nonneg (by norm_num) hrhoT)) hden.le
        _ = (g.scale.rho * (64 * g.C ^ 2)) * (g.K * T) := by ring
        _ ≤ g.K * T := mul_le_of_le_one_left hKT g.rho_mul_sq_le
    have hdepth : j ≤ T := by have := g.three_depth_le T; dsimp [j]; omega
    have hdepth' : (j : ℝ) ≤ T := by exact_mod_cast hdepth
    have hrest : 1 + (j : ℝ) ≤ g.K * T / (16 * g.C) := by
      apply (le_div_iff₀ hden).2
      calc
        _ ≤ (2 * (T : ℝ)) * (16 * g.C) :=
          mul_le_mul_of_nonneg_right (by linarith only [hcast, hdepth']) hden.le
        _ = (32 * g.C) * T := by ring
        _ ≤ g.K * T := mul_le_mul_of_nonneg_right g.thirtytwo_mul_C_le_K (Nat.cast_nonneg _)
    have hsum : g.K * T / (16 * g.C) + g.K * T / (16 * g.C) =
        g.margin / 2 * g.K * T := by
      unfold margin
      field_simp [g.C_pos.ne']
      <;> ring
    linarith only [hterm, hrest, hsum]
  change g.rate a * g.K * _ + _ + _ + _ ≤ _
  unfold j at htail
  linear_combination htail

lemma L_bound (hT : 0 < T) (a : Bool) :
    (g.plan.L T (g.depth T) a : ℝ) ≤ g.K ^ 2 * T := by
  refine (g.L_le T hT a).trans ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ g.K_pos.le
  have hC : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
  have hm : g.margin / 2 ≤ 1 := by
    unfold margin
    have h : 1 / (4 * g.C) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  linarith only [g.rate_le a, hm, hC, g.thirtytwo_mul_C_le_K]

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
