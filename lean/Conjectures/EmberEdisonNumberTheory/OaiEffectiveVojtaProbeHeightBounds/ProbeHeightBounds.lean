import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeScales.ProbeScales

/-
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean#L73-L132
Apache License 2.0. This adaptation uses explicit Mathlib inequalities.
-/

/-!
# Effective Vojta probe heights

For each `JetAgreement`, the original probe scales supply at least `exp K`
channels and satisfy `exp (10 ^ 5 * size) ≤ height` and
`exp (exp scale.n) ≤ height`. The bounds also control the ambient dimension and
compare the original height `H` to the probe parameters.

对每组 `JetAgreement` 数据，证明通道数至少为 `exp K`，并证明
`exp (10 ^ 5 * size) ≤ height` 和 `exp (exp scale.n) ≤ height`。
同时给出环境维数的上界及原高度 `H` 与各探针参数的比较。
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

lemma C_pos : 0 < g.C := lt_of_lt_of_le (by norm_num) g.hC

lemma K_pos : 0 < g.K := lt_of_lt_of_le (by norm_num) g.K_large

lemma CK_order : g.C ≤ g.K := by
  have hC : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
  exact (le_self_pow₀ hC (by decide : (100 : ℕ) ≠ 0)).trans g.K_big

lemma KR_order : g.K ≤ g.R := by
  have hK : (1 : ℝ) ≤ g.K := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.K_large
  exact (le_self_pow₀ hK (by decide : (100 : ℕ) ≠ 0)).trans g.R_big

lemma n_big : g.R ^ 100 ≤ (g.scale.n : ℝ) := by
  rw [g.scale_n, Nat.cast_pow]
  have hQ : (1 : ℝ) ≤ (g.Q : ℝ) := by exact_mod_cast (show 1 ≤ g.Q from g.Q_pos)
  exact g.Q_big.trans (le_self_pow₀ hQ (by decide : (2 : ℕ) ≠ 0))

lemma n_lo : exp g.K ≤ (g.scale.n : ℝ) := by
  have hR : exp g.K ≤ g.R := exp_iterate_le g.K (by decide : 1 ≤ 2)
  have hR1 : (1 : ℝ) ≤ g.R := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.R_large
  exact hR.trans ((le_self_pow₀ hR1 (by decide : (100 : ℕ) ≠ 0)).trans g.n_big)

lemma n_le : (g.scale.n : ℝ) ≤ g.size :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) g.scale.one_le_B

lemma size_big : g.R ^ 100 ≤ g.size := g.n_big.trans g.n_le

lemma R_size : g.R ≤ g.size := by
  have hR : (1 : ℝ) ≤ g.R := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.R_large
  exact (le_self_pow₀ hR (by decide : (100 : ℕ) ≠ 0)).trans g.size_big

lemma size_large : 10 ^ 10 ≤ g.size := g.R_large.trans g.R_size

lemma K_size : g.K ≤ g.size := g.KR_order.trans g.R_size

private lemma log_Q_le : log (g.Q : ℝ) ≤ g.R + 1 := by
  have hR : 0 ≤ g.R := (by norm_num : (0 : ℝ) ≤ 10 ^ 10).trans g.R_large
  have hlog : log (2 : ℝ) ≤ 1 := by
    calc
      log (2 : ℝ) ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 1 := by norm_num
  rw [Q, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc
    (⌈g.R⌉₊ : ℝ) * log 2 ≤ (⌈g.R⌉₊ : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ = (⌈g.R⌉₊ : ℝ) := mul_one _
    _ ≤ g.R + 1 := (Nat.ceil_lt_add_one hR).le

private lemma size_le : 10 ^ 5 * g.size ≤ exp (exp g.R) := by
  have hR : 0 ≤ g.R := (by norm_num : (0 : ℝ) ≤ 10 ^ 10).trans g.R_large
  have hClog : log g.C ≤ g.R :=
    (Real.log_le_self g.C_pos.le).trans (g.CK_order.trans g.KR_order)
  have hN : 0 < (g.scale.n : ℝ) := Nat.cast_pos.mpr g.scale.n_pos
  have hB : 0 < g.scale.B := g.scale.B_pos
  have hsize : 0 < g.size := mul_pos hN hB
  have hfactor : (0 : ℝ) < 10 ^ 5 := by norm_num
  apply (Real.log_le_iff_le_exp (mul_pos hfactor hsize)).mp
  rw [Real.log_mul hfactor.ne' hsize.ne']
  unfold size
  rw [Real.log_mul hN.ne' hB.ne', g.scale_n, Nat.cast_pow, g.scale.B_eq, g.scale_S]
  simp only [Real.log_pow, Nat.cast_ofNat]
  have hLogTen : log (10 : ℝ) ≤ 10 := Real.log_le_self (by norm_num)
  calc
    _ ≤ 802 * g.R + 52 := by linarith only [g.log_Q_le, hClog, hLogTen]
    _ ≤ exp g.R := by
      have hprod : 0 ≤ g.R * (g.R - 2000) := mul_nonneg hR (by linarith only [g.R_large])
      have hquad := Real.quadratic_le_exp_of_nonneg hR
      nlinarith only [hprod, hquad, g.R_large]

lemma tower_big : exp (exp (10 ^ 5 * g.size)) ≤ exp^[30] g.K := by
  calc
    _ ≤ exp (exp (exp (exp g.R))) :=
      Real.exp_monotone (Real.exp_monotone g.size_le)
    _ ≤ _ := by
      change exp^[6] g.K ≤ exp^[30] g.K
      exact exp_iterate_le g.K (show 6 ≤ 30 by decide)

lemma H_big : exp (10 ^ 5 * g.size) ≤ g.H := by
  exact (exp_iterate_le (10 ^ 5 * g.size) (show 1 ≤ 2 by decide)).trans
    (g.tower_big.trans g.hH)

private lemma size_le_exponent : g.size ≤ 10 ^ 5 * g.size :=
  le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 10 ^ 10).trans g.size_large) (by norm_num)

private lemma size_le_H : g.size ≤ g.H :=
  g.size_le_exponent.trans ((exp_iterate_le (10 ^ 5 * g.size) (show 0 ≤ 1 by decide)).trans g.H_big)

lemma H_large : 10 ^ 10 ≤ g.H := g.size_large.trans g.size_le_H

lemma H_pos : 0 < g.H := lt_of_lt_of_le (by norm_num) g.H_large

lemma H_le : g.H ≤ g.height := by
  unfold height
  exact le_mul_of_one_le_left g.H_pos.le (by linarith only [g.hC])

lemma height_big : exp (10 ^ 5 * g.size) ≤ g.height := g.H_big.trans g.H_le

lemma H_lo : exp (exp (g.scale.n : ℝ)) ≤ g.height := by
  calc
    _ ≤ exp (exp (10 ^ 5 * g.size)) :=
      Real.exp_monotone (Real.exp_monotone (g.n_le.trans g.size_le_exponent))
    _ ≤ g.H := g.tower_big.trans g.hH
    _ ≤ g.height := g.H_le

lemma height_pos : 0 < g.height := g.H_pos.trans_le g.H_le

lemma K_H : g.K ≤ g.H := g.K_size.trans g.size_le_H

lemma card_le : (Fintype.card g.σ : ℝ) ≤ g.R := g.card

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
