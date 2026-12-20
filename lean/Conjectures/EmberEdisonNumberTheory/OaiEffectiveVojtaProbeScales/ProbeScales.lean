import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Obstruction_JetAgreement
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice

/-
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean
Apache License 2.0. This adaptation uses explicit Mathlib inequalities.
-/

/-!
# Effective Vojta probe scales

For each `JetAgreement`, retain the scale with master parameter `C ^ 4` and
channel count `Q ^ 2`, where `R = exp (exp K)` and `Q = 2 ^ ⌈R⌉₊`.
Prove the lower bounds for `K`, `R`, and `Q` used to construct the probes.

对每组 `JetAgreement` 数据，令主尺度为 `C ^ 4`，通道数为 `Q ^ 2`，其中
`R = exp (exp K)`，`Q = 2 ^ ⌈R⌉₊`。证明构造探针所需的 `K`、`R` 和 `Q` 的下界。
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

def R : ℝ := exp (exp g.K)

def Q : ℕ := 2 ^ ⌈g.R⌉₊

lemma Q_pos : 0 < g.Q := by
  unfold Q
  positivity

def scale : OAI.NumberTheory.ABC.Scale where
  S := g.C ^ 4
  hS := by
    have hC : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
    exact g.hC.trans (le_self_pow₀ hC (by decide : (4 : ℕ) ≠ 0))
  n := g.Q ^ 2
  hn := Nat.one_le_pow _ _ g.Q_pos

def size : ℝ := g.scale.n * g.scale.B

def height : ℝ := 4 * g.C * g.H

lemma scale_S : g.scale.S = g.C ^ 4 := rfl

lemma scale_n : g.scale.n = g.Q ^ 2 := rfl

/-- Increasing the number of exponentials increases the value of the tower. -/
lemma exp_iterate_le (x : ℝ) {m n : ℕ} (hmn : m ≤ n) : exp^[m] x ≤ exp^[n] x := by
  have he (t : ℝ) : t ≤ exp t :=
    (show t ≤ t + 1 by linarith).trans (Real.add_one_le_exp t)
  exact Function.monotone_iterate_of_id_le (f := exp) he hmn x

private lemma pow100_le_exp_half {x : ℝ} (hx : 10 ^ 10 ≤ x) :
    x ^ (100 : ℕ) ≤ exp (x / 2) := by
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 10 ^ 10).trans hx
  have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 200 by positivity)
  have hprod : 0 ≤ x * (x - 80000) := mul_nonneg hx0 (by linarith only [hx])
  have hbase : x ≤ exp (x / 200) := by
    nlinarith only [hquad, hprod, hx0]
  calc
    x ^ (100 : ℕ) ≤ exp (x / 200) ^ (100 : ℕ) := pow_le_pow_left₀ hx0 hbase _
    _ = exp (x / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1 <;> norm_num <;> ring

private lemma pow100_le_exp {x : ℝ} (hx : 10 ^ 10 ≤ x) : x ^ (100 : ℕ) ≤ exp x :=
  (pow100_le_exp_half hx).trans (Real.exp_monotone (by linarith only [hx]))

lemma K_lo : exp (exp (exp g.scale.S)) ≤ g.K := by
  have hC : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
  have hS : g.scale.S ≤ exp g.C := by
    rw [g.scale_S]
    exact (pow_le_pow_right₀ hC (by decide : (4 : ℕ) ≤ 100)).trans (pow100_le_exp g.hC)
  calc
    _ ≤ exp (exp (exp (exp g.C))) :=
      Real.exp_monotone (Real.exp_monotone (Real.exp_monotone hS))
    _ ≤ g.K := by
      change exp^[4] g.C ≤ g.K
      exact (exp_iterate_le g.C (show 4 ≤ 20 by decide)).trans g.hK

lemma K_big : g.C ^ 100 ≤ g.K := by
  calc
    _ ≤ exp g.C := pow100_le_exp g.hC
    _ ≤ g.K := by
      change exp^[1] g.C ≤ g.K
      exact (exp_iterate_le g.C (show 1 ≤ 20 by decide)).trans g.hK

lemma K_large : 10 ^ 10 ≤ g.K := by
  have hC : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
  exact g.hC.trans ((le_self_pow₀ hC (by decide : (100 : ℕ) ≠ 0)).trans g.K_big)

lemma R_big : g.K ^ 100 ≤ g.R := by
  unfold R
  refine (pow100_le_exp g.K_large).trans (Real.exp_monotone ?_)
  exact (show g.K ≤ g.K + 1 by linarith).trans (Real.add_one_le_exp g.K)

lemma R_large : 10 ^ 10 ≤ g.R := by
  have hK : (1 : ℝ) ≤ g.K := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.K_large
  exact g.K_large.trans ((le_self_pow₀ hK (by decide : (100 : ℕ) ≠ 0)).trans g.R_big)

lemma Q_big : g.R ^ 100 ≤ (g.Q : ℝ) := by
  have hlog : (1 / 2 : ℝ) ≤ log 2 := by
    calc
      _ = 1 - (2 : ℝ)⁻¹ := by norm_num
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hQ : (g.Q : ℝ) = exp (log 2 * (⌈g.R⌉₊ : ℝ)) := by
    unfold Q
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast] using
      Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num) (⌈g.R⌉₊ : ℝ)
  rw [hQ]
  refine (pow100_le_exp_half g.R_large).trans (Real.exp_monotone ?_)
  calc
    g.R / 2 = (1 / 2 : ℝ) * g.R := by ring
    _ ≤ log 2 * g.R := mul_le_mul_of_nonneg_right hlog (by linarith only [g.R_large])
    _ ≤ log 2 * (⌈g.R⌉₊ : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by linarith only [hlog])

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
