import Mathlib
import Conjectures.Erdos.P436.C00Law

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Levels.Constants
/-! # Normalization for the finite walk of §A.18

At depth J the ratio indexed by j is the ratio from level j to j+1.
The proof uses real scores. The correlation entering a score is the real
part of the harmonic pairing.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

/-- Finite parameter data. The bounds required of them are separated out
so that the walk may be applied with an other choice of step count. -/
structure Params where
  J : ℕ
  N : ℕ
  δ : ℝ
  ξ : ℝ
  ε : ℝ
  K : ℝ

namespace Params

def q (p : Params) : ℝ := p.δ ^ 2
def θ (p : Params) : ℝ := 1 / (4 * (p.J : ℝ))
def g (p : Params) : ℝ := p.θ ^ 2 * p.q ^ 2 / 100
def factor (p : Params) : ℝ := 20 / p.q
def ratio (p : Params) (j : ℕ) : ℝ := p.q * (1 - 2 * p.θ) ^ j

/-- The score divisor at level j. -/
def D (p : Params) : ℕ → ℝ
  | 0 => 1
  | j + 1 => p.ratio j * p.D j

@[simp] theorem D_zero (p : Params) : p.D 0 = 1 := rfl

theorem D_succ (p : Params) (j : ℕ) :
    p.D (j + 1) = p.ratio j * p.D j := by rw [D]

@[simp] theorem D_one (p : Params) : p.D 1 = p.q := by
  rw [D_succ, D_zero, ratio, pow_zero, mul_one, mul_one]

theorem ratio_succ (p : Params) (j : ℕ) :
    p.ratio (j + 1) = (1 - 2 * p.θ) * p.ratio j := by
  rw [ratio, pow_succ, ratio]
  ring

def radius (p : Params) (n : ℕ) : ℝ := 2 + 3 * (n : ℝ) * p.ξ
def cost (p : Params) (n : ℕ) : ℝ := p.factor ^ n
def target (p : Params) (n : ℕ) : ℝ :=
  (1 + p.g) ^ n * (p.δ / (8 * p.q))

@[simp] theorem radius_zero (p : Params) : p.radius 0 = 2 := by simp [radius]
@[simp] theorem cost_zero (p : Params) : p.cost 0 = 1 := by simp [cost]
@[simp] theorem target_zero (p : Params) : p.target 0 = p.δ / (8 * p.q) := by simp [target]

theorem radius_succ (p : Params) (n : ℕ) :
    p.radius (n + 1) = p.radius n + 3 * p.ξ := by
  simp only [radius, Nat.cast_add, Nat.cast_one]
  ring

theorem cost_succ (p : Params) (n : ℕ) :
    p.cost (n + 1) = p.factor * p.cost n := pow_succ' _ _

theorem target_succ (p : Params) (n : ℕ) :
    p.target (n + 1) = (1 + p.g) * p.target n := by
  rw [target, pow_succ', target, mul_assoc]

end Params

/-- Numerical room for N moves, followed by up to J unnormalized lowerings.
The standard schedule below supplies all of these inequalities. -/
structure Regular (p : Params) : Prop where
  depth : 2 ≤ p.J
  delta_pos : 0 < p.δ
  delta_small : p.δ ≤ 1 / 200
  eps_nonneg : 0 ≤ p.ε
  eps_small : p.ε ≤ p.θ * p.q / 100
  xi_nonneg : 0 ≤ p.ξ
  walk_width : 3 * (p.N : ℝ) * p.ξ ≤ 1 / 2
  descent_width : (p.J : ℝ) * p.ξ ≤ 1 / 2
  total_cost : p.cost p.N * (3 : ℝ) ^ p.J ≤ p.K
  amplification : 20 * (2 / p.q) ^ p.J < (1 + p.g) ^ p.N

namespace Regular

variable {p : Params} (h : Regular p)
include h

theorem depth_real : 2 ≤ (p.J : ℝ) := by exact_mod_cast h.depth

theorem theta_pos : 0 < p.θ := by
  have hJ : 0 < (p.J : ℝ) := by linarith [h.depth_real]
  unfold Params.θ
  positivity

theorem theta_le : p.θ ≤ 1 / 8 := by
  have hJ : 0 < (p.J : ℝ) := by linarith [h.depth_real]
  unfold Params.θ
  rw [div_le_iff₀ (by positivity)]
  linarith [h.depth_real]

theorem theta_depth : p.θ * (p.J : ℝ) = 1 / 4 := by
  have hJ : 0 < (p.J : ℝ) := by linarith [h.depth_real]
  unfold Params.θ
  field_simp

theorem q_pos : 0 < p.q := pow_pos h.delta_pos _

theorem q_le : p.q ≤ 1 := by
  unfold Params.q
  exact pow_le_one₀ h.delta_pos.le (by linarith [h.delta_small])

theorem g_pos : 0 < p.g := by
  have := h.theta_pos
  have := h.q_pos
  unfold Params.g
  positivity

theorem g_small : p.g ≤ p.θ / 100 := by
  unfold Params.g
  have ht : p.θ ^ 2 ≤ p.θ := by
    nlinarith [h.theta_pos, h.theta_le]
  have hq : p.q ^ 2 ≤ 1 := pow_le_one₀ h.q_pos.le h.q_le
  linarith [mul_le_mul ht hq (sq_nonneg p.q) h.theta_pos.le]

theorem g_le : p.g ≤ 1 / 2 := by linarith [h.g_small, h.theta_le]

theorem eps_le : p.ε ≤ 1 / 800 := by
  linarith [h.eps_small, mul_le_mul_of_nonneg_left h.q_le h.theta_pos.le, h.theta_le]

theorem eps_depth : (p.J : ℝ) * (2 * p.ε) ≤ 1 := by
  have hJ : 0 ≤ (p.J : ℝ) := by positivity
  calc
    _ ≤ (p.J : ℝ) * (2 * (p.θ * p.q / 100)) := by gcongr; exact h.eps_small
    _ = (p.θ * (p.J : ℝ)) * p.q / 50 := by ring
    _ ≤ 1 := by rw [h.theta_depth]; linarith [h.q_le]

theorem factor_ge : 20 ≤ p.factor := by
  rw [Params.factor, le_div_iff₀ h.q_pos]
  linarith [h.q_le]

theorem ratio_upper (j : ℕ) : p.ratio j ≤ p.q := by
  have h₁ : 0 ≤ 1 - 2 * p.θ := by linarith [h.theta_le]
  have h₂ : 1 - 2 * p.θ ≤ 1 := by linarith [h.theta_pos]
  simpa [Params.ratio] using mul_le_mul_of_nonneg_left (pow_le_one₀ h₁ h₂ (n := j)) h.q_pos.le

theorem ratio_lower {j : ℕ} (hj : j ≤ p.J) : p.q / 2 ≤ p.ratio j := by
  have hj' : (j : ℝ) ≤ (p.J : ℝ) := by exact_mod_cast hj
  have hbern := one_add_mul_le_pow (show -2 ≤ -(2 * p.θ) by linarith [h.theta_le]) j
  rw [← sub_eq_add_neg] at hbern
  have ha : 1 / 2 ≤ (1 - 2 * p.θ) ^ j := by
    linarith [mul_le_mul_of_nonneg_left hj' h.theta_pos.le, h.theta_depth]
  unfold Params.ratio
  linarith [mul_le_mul_of_nonneg_left ha h.q_pos.le]

theorem ratio_pos {j : ℕ} (hj : j ≤ p.J) : 0 < p.ratio j :=
  lt_of_lt_of_le (half_pos h.q_pos) (h.ratio_lower hj)

theorem D_lower {j : ℕ} (hj : j ≤ p.J) : (p.q / 2) ^ j ≤ p.D j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ p.J := Nat.le_of_succ_le hj
    rw [Params.D_succ, pow_succ']
    exact mul_le_mul (h.ratio_lower hj') (ih hj')
      (pow_nonneg (half_pos h.q_pos).le _) (h.ratio_pos hj').le

theorem D_pos {j : ℕ} (hj : j ≤ p.J) : 0 < p.D j :=
  lt_of_lt_of_le (pow_pos (half_pos h.q_pos) _) (h.D_lower hj)

theorem D_global {j : ℕ} (hj : j ≤ p.J) : (p.q / 2) ^ p.J ≤ p.D j := by
  exact (pow_le_pow_of_le_one (half_pos h.q_pos).le (by linarith [h.q_le]) hj).trans
    (h.D_lower hj)

theorem radius_ge (n : ℕ) : 1 ≤ p.radius n := by
  unfold Params.radius
  have := h.xi_nonneg
  linarith [show 0 ≤ 3 * (n : ℝ) * p.ξ by positivity]

theorem radius_le {n : ℕ} (hn : n ≤ p.N) : p.radius n ≤ 5 / 2 := by
  have h' : 3 * (n : ℝ) * p.ξ ≤ 3 * (p.N : ℝ) * p.ξ := by
    have := h.xi_nonneg
    gcongr
  unfold Params.radius
  linarith [h.walk_width]

theorem cost_ge (n : ℕ) : 1 ≤ p.cost n :=
  one_le_pow₀ (by linarith [h.factor_ge] : 1 ≤ p.factor)

theorem cost_descent {n : ℕ} (hn : n ≤ p.N) {j : ℕ} (hj : j ≤ p.J) :
    p.cost n * (3 : ℝ) ^ j ≤ p.K := by
  apply le_trans _ h.total_cost
  have hf : 1 ≤ p.factor := by linarith [h.factor_ge]
  exact mul_le_mul (pow_le_pow_right₀ hf hn)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hj)
    (by positivity) (le_trans zero_le_one (h.cost_ge _))

theorem cost_le {n : ℕ} (hn : n ≤ p.N) : p.cost n ≤ p.K := by
  simpa using h.cost_descent hn (Nat.zero_le p.J)

theorem target_ge (n : ℕ) : 25 ≤ p.target n := by
  have h₁ : 25 ≤ p.δ / (8 * p.q) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) h.q_pos), Params.q]
    nlinarith only [mul_le_mul_of_nonneg_left h.delta_small h.delta_pos.le]
  unfold Params.target
  exact le_trans h₁ (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (by linarith [h.g_pos])))

theorem target_pos (n : ℕ) : 0 < p.target n := by linarith [h.target_ge n]

theorem final_target {j : ℕ} (hj : j ≤ p.J) : 20 < p.target p.N * p.D j := by
  have hq := h.q_pos
  have hmul : (2 / p.q) ^ p.J * (p.q / 2) ^ p.J = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hq.ne', div_self (by norm_num : (2:ℝ) ≠ 0), one_pow]
  have htarget : (1 + p.g) ^ p.N ≤ p.target p.N := by
    have hinit := h.target_ge 0
    rw [Params.target_zero] at hinit
    exact le_mul_of_one_le_right (pow_nonneg (by linarith [h.g_pos]) _) (by linarith)
  calc
    20 = 20 * (2 / p.q) ^ p.J * (p.q / 2) ^ p.J := by rw [mul_assoc, hmul, mul_one]
    _ < p.target p.N * (p.q / 2) ^ p.J :=
      mul_lt_mul_of_pos_right (h.amplification.trans_le htarget) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.D_global hj) (h.target_pos _).le

end Regular
end Chowla.Levels
end
end

-- Chowla.Levels.Scalar
/-! # Scalar estimates for one move

The inputs in RaiseBound are one-sided consequences of the three estimates
in Lemma A.5. The norm bound for lowering is derived from them, including
its error constant.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

/-- Here v is the norm after lowering, c the norm of the raised test,
r the real part of its lowered pairing against the original test,
and b the norm after raising and lowering. -/
structure RaiseBound (ε v c r b : ℝ) : Prop where
  top : c ^ 2 ≤ v ^ 2 + ε ^ 2
  cross : v ^ 2 - ε ^ 2 ≤ r
  back : b ^ 2 ≤ v ^ 2 + ε ^ 2

namespace RaiseBound

variable {ε v c r b a : ℝ}

/-- A direct conversion from the sum-of-errors form of Lemma A.5. -/
theorem of_sum (err : |c ^ 2 - v ^ 2| + |r - v ^ 2| + max 0 (b ^ 2 - v ^ 2) ≤ ε ^ 2) :
    RaiseBound ε v c r b := by
  have hc := abs_nonneg (c ^ 2 - v ^ 2)
  have hr := abs_nonneg (r - v ^ 2)
  have hb : 0 ≤ max 0 (b ^ 2 - v ^ 2) := le_max_left _ _
  constructor
  · linarith [le_abs_self (c ^ 2 - v ^ 2)]
  · linarith [neg_le_abs (r - v ^ 2)]
  · linarith [le_max_right (0:ℝ) (b ^ 2 - v ^ 2)]

theorem raised_le (e : RaiseBound ε v c r b) (hv : 0 ≤ v) (he : 0 ≤ ε) :
    c ≤ v + ε := by
  by_contra! h
  nlinarith only [e.top, mul_nonneg hv he,
    mul_pos (sub_pos.mpr h) (show 0 < c + (v + ε) by linarith)]

/-- Test the square of the difference with the lowered raised word. -/
theorem lowered_le (e : RaiseBound ε v c r b) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hd : 0 ≤ a ^ 2 - 2 * r + b ^ 2) : v ≤ a + 2 * ε := by
  have hv : v ^ 2 ≤ a ^ 2 + 3 * ε ^ 2 := by linarith [e.cross, e.back]
  by_contra! h
  nlinarith only [hv, mul_nonneg ha he, sq_nonneg ε,
    mul_pos (sub_pos.mpr h) (show 0 < v + (a + 2 * ε) by linarith)]

end RaiseBound

namespace Params

/-- The denominator in the move that keeps the level unchanged. -/
def divisor (p : Params) (v : ℝ) : ℝ := 1 - p.θ * (1 - p.θ) * v ^ 2

end Params

namespace Regular

variable {p : Params} (h : Regular p)
include h

theorem down_cost {j : ℕ} (hj : j ≤ p.J) :
    (1 + p.g) / p.ratio j * 3 ≤ p.factor := by
  rw [div_mul_eq_mul_div, Params.factor, div_le_div_iff₀ (h.ratio_pos hj) h.q_pos]
  linarith [h.ratio_lower hj, mul_le_mul_of_nonneg_right h.g_le h.q_pos.le, h.q_pos]

theorem large_of_not_down {j : ℕ} (hj : j ≤ p.J) {v : ℝ} (hv : 0 ≤ v)
    (fail : p.ratio j / (1 + p.g) < v) : p.q / 3 < v := by
  rw [div_lt_iff₀ (by linarith [h.g_pos])] at fail
  linarith [h.ratio_lower hj, mul_le_mul_of_nonneg_right h.g_le hv]

theorem up_cost {v : ℝ} (hlarge : p.q / 3 < v) :
    (1 / (v + p.ε)) * 2 ≤ p.factor := by
  have hpos : 0 < v + p.ε := by linarith [h.eps_nonneg, h.q_pos]
  rw [div_mul_eq_mul_div, Params.factor, div_le_div_iff₀ hpos h.q_pos]
  linarith [h.eps_nonneg, h.q_pos]

theorem divisor_ge {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) :
    1 / 2 ≤ p.divisor v := by
  have hv2 : v ^ 2 ≤ 4 := by nlinarith
  have ht : p.θ * (1 - p.θ) ≤ 1 / 8 := by nlinarith [h.theta_le]
  unfold Params.divisor
  linarith [mul_le_mul ht hv2 (sq_nonneg v) (by norm_num : (0:ℝ) ≤ 1/8)]

theorem divisor_le (v : ℝ) : p.divisor v ≤ 1 := by
  have ht : 0 ≤ 1 - p.θ := by linarith [h.theta_le]
  exact sub_le_self _ (mul_nonneg (mul_nonneg h.theta_pos.le ht) (sq_nonneg v))

theorem stay_cost {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) :
    (1 / p.divisor v) * (1 + 6 * p.θ) ≤ p.factor := by
  have hD := h.divisor_ge hv hv'
  apply le_trans _ h.factor_ge
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < p.divisor v)]
  linarith [h.theta_le]

/-- The margin when the downward step is unavailable. -/
theorem eps_large {v : ℝ} (hlarge : p.q / 3 < v) :
    p.ε ≤ 3 * p.θ * v / 100 := by
  linarith [h.eps_small, mul_lt_mul_of_pos_left hlarge h.theta_pos]

/-- If neither normalized adjacent move works, this is the coefficient
on the correlation of the lowered raised test. -/
theorem adjacent_bound {j : ℕ} {v : ℝ} (hlarge : p.q / 3 < v)
    (fail : p.ratio j / (1 + p.g) < v) :
    (1 + p.g) * p.ratio (j + 1) * (v + p.ε) ≤
      (1 - 3 * p.θ / 2) * v ^ 2 := by
  have hv : 0 < v := by linarith [h.q_pos]
  have he := h.eps_nonneg
  have ht := h.theta_pos
  have hg := h.g_pos
  have hd : 0 ≤ 1 - 2 * p.θ := by linarith [h.theta_le]
  rw [div_lt_iff₀ (by linarith : 0 < 1 + p.g)] at fail
  have hm : (1 + p.g) * (v + p.ε) ≤ (1 + p.θ / 10) * v := by
    linarith [mul_le_mul_of_nonneg_right h.g_le he,
      mul_le_mul_of_nonneg_right h.g_small hv.le, h.eps_large hlarge]
  have hn : (1 + p.g) * (1 + p.θ / 10) ≤ 1 + p.θ / 2 := by
    linarith [mul_le_mul_of_nonneg_right h.g_le ht.le, h.g_small]
  have hb : (1 - 2 * p.θ) * (1 + p.θ / 2) ≤ 1 - 3 * p.θ / 2 := by
    nlinarith [sq_nonneg p.θ]
  rw [Params.ratio_succ]
  calc
    _ ≤ (1 + p.g) * ((1 - 2 * p.θ) * (v * (1 + p.g))) * (v + p.ε) := by
      gcongr
    _ = (1 - 2 * p.θ) * v * (1 + p.g) * ((1 + p.g) * (v + p.ε)) := by ring
    _ ≤ (1 - 2 * p.θ) * v * (1 + p.g) * ((1 + p.θ / 10) * v) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (1 - 2 * p.θ) * ((1 + p.g) * (1 + p.θ / 10)) * v ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hn hd).trans hb) (sq_nonneg _)

/-- The norm after subtracting θ times the correction fits the new denominator. -/
theorem stay_square {a v c r b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hlarge : p.q / 3 < v) (e : RaiseBound p.ε v c r b) :
    a ^ 2 - 2 * p.θ * r + p.θ ^ 2 * b ^ 2 ≤ p.divisor v ^ 2 := by
  have ht := h.theta_pos
  have hv : 0 < v := by linarith [h.q_pos]
  have he : p.ε ≤ p.θ * v := by linarith [h.eps_large hlarge, mul_pos ht hv]
  have hsq : p.ε ^ 2 ≤ p.θ ^ 2 * v ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ h.eps_nonneg he _
  have hcoef : 2 * p.θ + p.θ ^ 2 ≤ 1 := by nlinarith [h.theta_le]
  have herr : (2 * p.θ + p.θ ^ 2) * p.ε ^ 2 ≤ p.θ ^ 2 * v ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hcoef).trans hsq
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha ha'
  have hl := mul_le_mul_of_nonneg_left e.cross ht.le
  have hu := mul_le_mul_of_nonneg_left e.back (sq_nonneg p.θ)
  calc
    _ ≤ 1 - 2 * p.θ * (1 - p.θ) * v ^ 2 := by linarith only [ha2, hl, hu, herr]
    _ ≤ p.divisor v ^ 2 := by
      unfold Params.divisor
      linarith only [sq_nonneg (p.θ * (1 - p.θ) * v ^ 2)]

/-- Normalization of the same-level correction increases the score by 1+g. -/
theorem stay_gain {v : ℝ} (hlarge : p.q / 3 < v) :
    (1 + p.g) * p.divisor v ≤ 1 - p.θ * ((1 - 3 * p.θ / 2) * v ^ 2) := by
  have hv : 0 < v := by linarith [h.q_pos]
  have hv2 : p.q ^ 2 ≤ 9 * v ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 3 * v - p.q by linarith) (show 0 ≤ 3 * v + p.q by
      linarith [h.q_pos])]
  have hg : p.g ≤ p.θ ^ 2 * v ^ 2 / 2 := by
    unfold Params.g
    linarith [mul_le_mul_of_nonneg_left hv2 (sq_nonneg p.θ),
      mul_nonneg (sq_nonneg p.θ) (sq_nonneg v)]
  have h₁ : p.g * p.divisor v ≤ p.g := mul_le_of_le_one_right h.g_pos.le (h.divisor_le _)
  rw [add_mul, one_mul]
  apply le_trans (add_le_add_right h₁ _)
  unfold Params.divisor
  linarith only [hg]

end Regular
end Chowla.Levels
end
end

-- Chowla.Levels.Schedule
/-! # Explicit numerical parameters for §A.18

Use the reciprocal t = 1/δ. Then z = t^100, the walk has exactly ⌈t^5⌉
moves, and both its cost and the subsequent descent fit in exp(t^50).
All estimates are finite, with an explicit sufficient threshold on t.
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

/-- The schedule of §A.18 in terms of t = 1/δ. -/
def schedule (J : ℕ) (t : ℝ) : Params where
  J := J
  N := ⌈t ^ 5⌉₊
  δ := 1 / t
  ξ := (1 / t) ^ 10
  ε := Real.exp (-(t ^ 100 / 4))
  K := Real.exp (t ^ 50)

/-- Explicit size condition sufficient for the walk. -/
structure Large (J : ℕ) (t : ℝ) : Prop where
  depth : 2 ≤ J
  big : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ t

namespace Large

variable {J : ℕ} {t : ℝ} (h : Large J t)
include h

theorem depth_real : 2 ≤ (J : ℝ) := by exact_mod_cast h.depth

theorem depth_one : 1 ≤ (J : ℝ) := by linarith [h.depth_real]

theorem depth_pos : 0 < (J : ℝ) := by linarith [h.depth_real]

theorem depth_bound : 100000 * (J : ℝ) ≤ t := by
  have h₃ : (J : ℝ) ≤ (J : ℝ) ^ 3 := le_self_pow₀ h.depth_one (by decide)
  have h₄ : 1 ≤ 100000 * (J : ℝ) ^ 3 := by linarith [h.depth_one]
  exact le_trans (by linarith : 100000 * (J : ℝ) ≤ 100000 * (J : ℝ) ^ 3)
    ((le_self_pow₀ h₄ (by decide : 2 ≠ (0:ℕ))).trans h.big)

theorem t_bound : 200 ≤ t := by linarith [h.depth_real, h.depth_bound]
theorem t_one : 1 ≤ t := by linarith [h.t_bound]
theorem t_pos : 0 < t := by linarith [h.t_bound]

theorem n_le : ((schedule J t).N : ℝ) ≤ 2 * t ^ 5 := by
  have h₁ : 1 ≤ t ^ 5 := one_le_pow₀ h.t_one
  change (⌈t ^ 5⌉₊ : ℝ) ≤ _
  linarith [(Nat.ceil_lt_add_one (show 0 ≤ t ^ 5 by linarith))]

theorem small_error : (schedule J t).ε ≤ (schedule J t).θ * (schedule J t).q / 100 := by
  have ht := h.t_pos
  have hJ := h.depth_pos
  have h₁ : 1600 * (J : ℝ) * t ^ 2 ≤ t ^ 3 := by
    rw [pow_succ' t 2]
    exact mul_le_mul_of_nonneg_right (by linarith [h.depth_bound]) (sq_nonneg _)
  have h₂ : 400 * (J : ℝ) * t ^ 2 ≤ Real.exp (t ^ 100 / 4) := by
    linarith only [h₁, pow_le_pow_right₀ h.t_one (by decide : 3 ≤ 100),
      Real.add_one_le_exp (t ^ 100 / 4)]
  change Real.exp (-(t ^ 100 / 4)) ≤ 1 / (4 * (J : ℝ)) * (1 / t) ^ 2 / 100
  rw [Real.exp_neg, ← one_div]
  calc
    _ ≤ 1 / (400 * (J : ℝ) * t ^ 2) := one_div_le_one_div_of_le (by positivity) h₂
    _ = _ := by field_simp; ring

theorem width_walk : 3 * ((schedule J t).N : ℝ) * (schedule J t).ξ ≤ 1 / 2 := by
  have ht := h.t_pos
  have ht₅ : 12 ≤ t ^ 5 := by
    linarith [h.t_bound, le_self_pow₀ h.t_one (by decide : 5 ≠ (0:ℕ))]
  change _ * (1 / t) ^ 10 ≤ _
  calc
    _ ≤ 3 * (2 * t ^ 5) * (1 / t) ^ 10 := by gcongr; exact h.n_le
    _ = 6 / t ^ 5 := by field_simp; ring
    _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith

theorem width_descent : (J : ℝ) * (schedule J t).ξ ≤ 1 / 2 := by
  have ht := h.t_pos
  change (J : ℝ) * (1 / t) ^ 10 ≤ _
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith [le_self_pow₀ h.t_one (by decide : 10 ≠ (0:ℕ)), h.depth_bound, h.depth_one]

omit h in
private theorem pow_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) _

theorem factor_eq : (schedule J t).factor = 20 * t ^ 2 := by
  have := h.t_pos
  change 20 / (1 / t) ^ 2 = _
  field_simp

theorem cost_walk :
    (schedule J t).cost (schedule J t).N ≤ Real.exp (t ^ 50 / 2) := by
  have ht := h.t_pos
  rw [Params.cost, h.factor_eq]
  refine le_trans (pow_le_exp_mul (by positivity) _) (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ 2 * t ^ 5 * (20 * t ^ 2) := mul_le_mul_of_nonneg_right h.n_le (by positivity)
    _ = 80 * t ^ 7 / 2 := by ring
    _ ≤ t * t ^ 7 / 2 := by
      have h₁ : 80 ≤ t := by linarith [h.t_bound]
      gcongr
    _ = t ^ 8 / 2 := by ring
    _ ≤ t ^ 50 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ h.t_one (by decide)) (by norm_num)

theorem cost_descent : (3 : ℝ) ^ J ≤ Real.exp (t ^ 50 / 2) := by
  refine le_trans (pow_le_exp_mul (by norm_num) J) (Real.exp_le_exp.mpr ?_)
  linarith [le_self_pow₀ h.t_one (by decide : 50 ≠ (0:ℕ)), h.depth_bound, h.depth_one]

theorem total_cost : (schedule J t).cost (schedule J t).N * (3 : ℝ) ^ J ≤
    (schedule J t).K := by
  calc
    _ ≤ Real.exp (t ^ 50 / 2) * Real.exp (t ^ 50 / 2) :=
      mul_le_mul h.cost_walk h.cost_descent (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_halves]; rfl

theorem gain_eq : (schedule J t).g = 1 / (1600 * (J : ℝ) ^ 2 * t ^ 4) := by
  have := h.t_pos
  have := h.depth_pos
  change (1 / (4 * (J : ℝ))) ^ 2 * ((1 / t) ^ 2) ^ 2 / 100 = _
  field_simp
  ring

theorem gain_pos : 0 < (schedule J t).g := by
  have := h.t_pos
  have := h.depth_pos
  rw [h.gain_eq]
  positivity

theorem gain_le : (schedule J t).g ≤ 1 := by
  rw [h.gain_eq]
  have h₁ : 1 ≤ (J : ℝ) ^ 2 := one_le_pow₀ h.depth_one
  have h₂ : 1 ≤ t ^ 4 := one_le_pow₀ h.t_one
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (show 1 ≤ 1600 * (J : ℝ) ^ 2 * t ^ 4 by
      simpa only [one_mul] using mul_le_mul
        (show 1 ≤ 1600 * (J : ℝ) ^ 2 by linarith) h₂ zero_le_one
        (by positivity)) |>.trans (le_of_eq (one_div_one))

omit h in
private theorem exp_half_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have ha := Real.add_one_le_exp (-(x / 2))
  rw [Real.exp_neg] at ha
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + x by linarith)
  have hc : 1 ≤ (1 + x) * (Real.exp (x / 2))⁻¹ := by nlinarith
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at hc
  exact hc

/-- The exponential growth in the reciprocal of δ. -/
theorem power_lower :
    Real.exp (t / (3200 * (J : ℝ) ^ 2)) ≤ (1 + (schedule J t).g) ^ (schedule J t).N := by
  have ht := h.t_pos
  have hJ := h.depth_pos
  let p := schedule J t
  have hn : t ^ 5 ≤ (p.N : ℝ) := Nat.le_ceil _
  have hg : 0 < p.g := h.gain_pos
  calc
    _ = Real.exp (t ^ 5 * (p.g / 2)) := by
      congr 1
      dsimp only [p]
      rw [h.gain_eq]
      field_simp
      ring
    _ ≤ Real.exp ((p.N : ℝ) * (p.g / 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by positivity))
    _ ≤ (1 + p.g) ^ p.N := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_half_le hg.le h.gain_le) _

theorem exponent_gap :
    20 + (J : ℝ) * (2 + 4 * Real.sqrt t) < t / (3200 * (J : ℝ) ^ 2) := by
  have hJ := h.depth_pos
  have hs : 100000 * (J : ℝ) ^ 3 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le h.big
  have h₃ := le_self_pow₀ h.depth_one (by decide : 3 ≠ (0:ℕ))
  have hs₁ : 1 ≤ Real.sqrt t := by linarith [h.depth_one]
  have hj₁ : (J : ℝ) ≤ (J : ℝ) * Real.sqrt t :=
    le_mul_of_one_le_right hJ.le hs₁
  have hs₂ : 83200 * (J : ℝ) ^ 3 < Real.sqrt t := by linarith
  calc
    _ ≤ 26 * (J : ℝ) * Real.sqrt t := by linarith [h.depth_one]
    _ < _ := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [mul_lt_mul_of_pos_right hs₂ (show 0 < Real.sqrt t by linarith),
        Real.sq_sqrt h.t_pos.le]

theorem power_upper :
    20 * (2 / (schedule J t).q) ^ J < Real.exp (t / (3200 * (J : ℝ) ^ 2)) := by
  have ht := h.t_pos
  have hs : Real.sqrt t ≤ Real.exp (Real.sqrt t) := by
    linarith [Real.add_one_le_exp (Real.sqrt t)]
  have hs₄ : t ^ 2 ≤ Real.exp (4 * Real.sqrt t) := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 4
    rw [← Real.exp_nat_mul, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt ht.le] at hh
    norm_num at hh
    exact hh
  have hrat : 2 / (schedule J t).q ≤ Real.exp (2 + 4 * Real.sqrt t) := by
    rw [Real.exp_add]
    have hq : 2 / (schedule J t).q = 2 * t ^ 2 := by
      change 2 / (1 / t) ^ 2 = _
      field_simp
    rw [hq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 2]) hs₄ (sq_nonneg _) (Real.exp_pos _).le
  have hqpos : 0 ≤ 2 / (schedule J t).q := by
    change 0 ≤ 2 / (1 / t) ^ 2
    positivity
  calc
    _ ≤ Real.exp 20 * Real.exp (2 + 4 * Real.sqrt t) ^ J :=
      mul_le_mul (by linarith [Real.add_one_le_exp 20]) (pow_le_pow_left₀ hqpos hrat J)
        (pow_nonneg hqpos _) (Real.exp_pos _).le
    _ = Real.exp (20 + (J : ℝ) * (2 + 4 * Real.sqrt t)) := by
      rw [Real.exp_add 20, Real.exp_nat_mul]
    _ < _ := Real.exp_lt_exp.mpr h.exponent_gap

theorem amplification :
    20 * (2 / (schedule J t).q) ^ J < (1 + (schedule J t).g) ^ (schedule J t).N :=
  h.power_upper.trans_le h.power_lower

theorem regular : Regular (schedule J t) where
  depth := h.depth
  delta_pos := one_div_pos.mpr h.t_pos
  delta_small := one_div_le_one_div_of_le (by norm_num) h.t_bound
  eps_nonneg := (Real.exp_pos _).le
  eps_small := h.small_error
  xi_nonneg := pow_nonneg (one_div_pos.mpr h.t_pos).le _
  walk_width := h.width_walk
  descent_width := h.width_descent
  total_cost := h.total_cost
  amplification := h.amplification

end Large
end Chowla.Levels
end
end

-- Chowla.Levels.Scheme
/-! # Abstract harmonic tests for the finite walk

A test can be a complex-valued sequence. Only its real pairings and
squared-norm identity are needed. No Hilbert structure on the ambient
type of all functions is required. In particular the identities that
involve sums have hypotheses of admissibility (hence finite support in
the sequence application).
-/

noncomputable section
noncomputable section

namespace Chowla.Levels

/-- The predicate test j r k A records support radius r and upper cost k
at level j. Level zero can ignore cost. The predicate itself places no
upper limit on the two budgets. Budget limits enter only the estimates. -/
structure Scheme (T : Type*) where
  test : ℕ → ℝ → ℝ → T → Prop
  U : T → T
  size : T → ℝ
  cross : T → T → ℝ
  pair : ℕ → T → ℝ

namespace Scheme

variable {T : Type*} (M : Scheme T)

/-- The normalized real pairing, in the convention of §A.18. -/
def score (p : Params) (j : ℕ) (a : T) : ℝ := M.pair j a / p.D j

/-- A state after n moves. Store the score inequality after clearing the denominator. -/
structure State (p : Params) (n j : ℕ) (a : T) : Prop where
  level : j ≤ p.J
  legal : M.test j (p.radius n) (p.cost n) a
  unit : M.size a ≤ 1
  value : p.target n * p.D j ≤ M.pair j a

theorem State.score_ge {M : Scheme T} {p : Params} {n j : ℕ} {a : T}
    (s : M.State p n j a) (h : Regular p) : p.target n ≤ M.score p j a :=
  (le_div_iff₀ (h.D_pos s.level)).2 s.value

variable [SMul ℝ T] [Sub T]

/-- Structural facts about admissible tests. The center of support and
block length are encoded in the level. The scalar in these rules is real. -/
structure Rules (ξ : ℝ) : Prop where
  nonneg (a : T) : 0 ≤ M.size a
  weaken {j : ℕ} {r r' k k' : ℝ} {a : T} :
    M.test j r k a → r ≤ r' → k ≤ k' → M.test j r' k' a
  scale {j : ℕ} {r k t : ℝ} {a : T} :
    M.test j r k a → 0 ≤ t → M.test j r (t * k) (t • a)
  sub {j : ℕ} {r k l : ℝ} {a b : T} :
    M.test j r k a → M.test j r l b → M.test j r (k + l) (a - b)
  size_scale {j : ℕ} {r k t : ℝ} {a : T} :
    M.test j r k a → 0 ≤ t → M.size (t • a) = t * M.size a
  size_sub {j : ℕ} {r r' k l : ℝ} {a b : T} (t : ℝ) :
    M.test j r k a → M.test j r' l b →
    M.size (a - t • b) ^ 2 =
      M.size a ^ 2 - 2 * t * M.cross a b + t ^ 2 * M.size b ^ 2
  pair_scale {j : ℕ} {r k : ℝ} {a : T} (t : ℝ) :
    M.test j r k a → M.pair j (t • a) = t * M.pair j a
  pair_sub {j : ℕ} {r r' k l : ℝ} {a b : T} (t : ℝ) :
    M.test j r k a → M.test j r' l b →
    M.pair j (a - t • b) = M.pair j a - t * M.pair j b
  lower {j : ℕ} {r k : ℝ} {a : T} :
    M.test (j + 1) r k a → M.test j (r + ξ) (3 * k) (M.U a)
  recurrence {j : ℕ} {r k : ℝ} {a : T} :
    M.test (j + 1) r k a → M.pair (j + 1) a = M.pair j (M.U a)

/-- Local analytic inputs. The raising estimate is the one-sided form
of Lemma A.5. The terminal estimate uses only normalized tests at J.
The estimate at level zero has to hold for non-unit inputs too. -/
structure Inputs (p : Params) : Prop extends M.Rules p.ξ where
  raise {j : ℕ} {r k : ℝ} {a : T} :
    1 ≤ j → j < p.J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test j r k a →
    ∃ c : T, M.test (j + 1) (r + 2 * p.ξ) (2 * k) c ∧
      RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c))
  low {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test 0 r k a → M.pair 0 a ≤ 10 * M.size a
  terminal {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test p.J r k a → M.size a ≤ 1 →
    M.pair p.J a ≤ 10 * (p.q / 2) ^ p.J

namespace Inputs

variable {M : Scheme T} {p : Params} (H : M.Inputs p)
include H

theorem contraction {j : ℕ} {r k : ℝ} {a c : T} (he : 0 ≤ p.ε)
    (ha : M.test j r k a) (hc : M.test (j+1) (r + 2*p.ξ) (2*k) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c))) :
    M.size (M.U a) ≤ M.size a + 2 * p.ε := by
  apply e.lowered_le (H.nonneg _) he
  have hs := sq_nonneg (M.size (a - (1:ℝ) • M.U c))
  rw [H.size_sub 1 ha (H.lower hc)] at hs
  simpa only [mul_one, one_pow, one_mul] using hs

/-- Iterating just the unnormalized lowering. The total budget and radius
are hypotheses so the estimate at the next lower level needs no slack. -/
theorem descent (h : Regular p) {j : ℕ} (hj : j < p.J) {r k : ℝ} {a : T}
    (hr : 1 ≤ r) (hr' : r + (j : ℝ) * p.ξ ≤ 3)
    (hk : 1 ≤ k) (hk' : k * 3 ^ j ≤ p.K) (ha : M.test j r k a) :
    M.pair j a ≤ 10 * (M.size a + (j : ℝ) * (2 * p.ε)) := by
  induction j generalizing r k a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hr' hk' ⊢
    exact H.low hr hr' hk hk' ha
  | succ j ih =>
    have hξ := h.xi_nonneg
    have hr₃ : r ≤ 3 := by
      linarith [show 0 ≤ ((j + 1 : ℕ) : ℝ) * p.ξ by positivity]
    have hk₃ : k ≤ p.K :=
      (le_mul_of_one_le_right (by linarith : 0 ≤ k)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hk'
    obtain ⟨c, hc, e⟩ := H.raise (Nat.succ_pos _) hj hr hr₃ hk hk₃ ha
    have hv := H.contraction h.eps_nonneg ha hc e
    have hrstep : r + p.ξ + (j : ℝ) * p.ξ ≤ 3 := by
      rw [Nat.cast_succ] at hr'
      linarith
    have hkstep : 3 * k * 3 ^ j ≤ p.K := by
      rw [pow_succ] at hk'
      linarith
    have hstep := ih (Nat.lt_of_succ_lt hj) (by linarith : 1 ≤ r + p.ξ)
      hrstep (by linarith : 1 ≤ 3 * k) hkstep (H.lower ha)
    rw [H.recurrence ha, Nat.cast_succ]
    linarith only [hv, hstep]

/-- The bound (E:all) over the whole interior, derived from the base. -/
theorem interior_bound (h : Regular p) {j : ℕ} {r k : ℝ} {a : T}
    (hj : j < p.J) (hr : 1 ≤ r) (hr' : r ≤ 5 / 2)
    (hk : 1 ≤ k) (hk' : k * 3 ^ j ≤ p.K)
    (ha : M.test j r k a) (hu : M.size a ≤ 1) : M.pair j a ≤ 20 := by
  have hj' : (j : ℝ) ≤ p.J := by exact_mod_cast hj.le
  have hr₃ : r + (j : ℝ) * p.ξ ≤ 3 := by
    linarith [h.descent_width, mul_le_mul_of_nonneg_right hj' h.xi_nonneg]
  have hd := H.descent h hj hr hr₃ hk hk' ha
  have he : 0 ≤ 2 * p.ε := by linarith [h.eps_nonneg]
  linarith only [hd, hu, h.eps_depth, mul_le_mul_of_nonneg_right hj' he]

/-- Endpoints cannot accommodate even the initial score. -/
theorem interior (h : Regular p) {n j : ℕ} {a : T} (hn : n ≤ p.N)
    (s : M.State p n j a) : 1 ≤ j ∧ j < p.J := by
  have hr := h.radius_ge n
  have hr' : p.radius n ≤ 3 := by linarith [h.radius_le hn]
  have hk := h.cost_ge n
  have hk' := h.cost_le hn
  constructor
  · by_contra! hj
    have : j = 0 := by omega
    subst j
    have hlo := H.low hr hr' hk hk' s.legal
    have hval := s.value
    rw [Params.D_zero, mul_one] at hval
    linarith [s.unit, h.target_ge n]
  · refine lt_of_le_of_ne s.level ?_
    intro heq
    subst j
    have hhi := H.terminal hr hr' hk hk' s.legal s.unit
    have hscale := h.D_lower (le_refl p.J)
    have hpos := h.D_pos (le_refl p.J)
    linarith only [hhi, s.value, hscale, hpos,
      mul_le_mul_of_nonneg_right (h.target_ge n) hpos.le]

end Inputs
end Scheme
end Chowla.Levels
end
end

-- Chowla.Levels.Waves
noncomputable section
noncomputable section

namespace Chowla.Levels

abbrev Word := ℕ → ℂ

def cut (l u : ℕ) (a : Word) : Word :=
  fun n => if l < n ∧ n ≤ u then a n else 0

def dilate (p : ℕ) (a : Word) : Word := fun n => a (p*n)

structure Waves where
  atoms : Set Word
  zero : (0 : Word) ∈ atoms
  rotate {a : Word} (z : ℂ) : ‖z‖ = 1 → a ∈ atoms → z • a ∈ atoms
  neg {a : Word} : a ∈ atoms → -a ∈ atoms
  restrict {a : Word} (l u : ℕ) : a ∈ atoms → cut l u a ∈ atoms
  dilate_mem {a : Word} {p : ℕ} : 0 < p → a ∈ atoms → dilate p a ∈ atoms
  bound {a : Word} : a ∈ atoms → ∀ n, ‖a n‖ ≤ 1

theorem cut_add (l u : ℕ) (a b : Word) :
    cut l u (a+b) = cut l u a + cut l u b := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_rotate (l u : ℕ) (z : ℂ) (a : Word) : cut l u (z • a) = z • cut l u a := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_neg (l u : ℕ) (a : Word) : cut l u (-a) = -cut l u a := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_smul (l u : ℕ) (t : ℝ) (a : Word) : cut l u (t • a) = t • cut l u a := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_split {l m u : ℕ} (hl : l ≤ m) (hu : m ≤ u) (a : Word) :
    cut l u a = cut l m a + cut m u a := by
  funext n
  simp only [cut, Pi.add_apply]
  split_ifs <;> first | omega | simp_all

theorem continuous_cut (l u : ℕ) : Continuous (cut l u) := by
  apply continuous_pi
  intro n
  by_cases h : l < n ∧ n ≤ u
  · simpa only [cut, ite_eq_left h] using (continuous_apply n : Continuous fun a : Word => a n)
  · simp only [cut, ite_eq_right h]
    exact continuous_const

namespace Waves

variable {W : Waves} {a b : Word} {k l t : ℝ}

def hull (W : Waves) : Set Word := closedConvexHull ℝ W.atoms

theorem mem_hull (ha : a ∈ W.atoms) : a ∈ W.hull := subset_closedConvexHull ha

theorem hull_zero (W : Waves) : (0 : Word) ∈ W.hull := mem_hull W.zero

theorem hull_map (T : Word → Word) (hc : Continuous T)
    (hlin : ∀ (s t : ℝ) (x y : Word), T (s • x + t • y) = s • T x + t • T y)
    (hmem : ∀ x ∈ W.atoms, T x ∈ W.atoms) (ha : a ∈ W.hull) :
    T a ∈ W.hull := by
  have hsub : W.atoms ⊆ T ⁻¹' W.hull := fun x hx => mem_hull (hmem x hx)
  have hconv : Convex ℝ (T ⁻¹' W.hull) := by
    intro x hx y hy s t hs ht hst
    change T _ ∈ W.hull
    rw [hlin]
    exact convex_closedConvexHull hx hy hs ht hst
  exact closedConvexHull_min hsub hconv (isClosed_closedConvexHull.preimage hc) ha

theorem hull_rotate (ha : a ∈ W.hull) {z : ℂ} (hz : ‖z‖ = 1) : z • a ∈ W.hull :=
  hull_map (fun a => z • a) (continuous_id.const_smul z)
    (by intros; rw [smul_add, smul_comm z, smul_comm z]) (fun _ => W.rotate z hz) ha

theorem hull_neg (ha : a ∈ W.hull) : -a ∈ W.hull :=
  hull_map (fun a => -a) continuous_neg
    (by intros; simp [smul_neg, add_comm]) (fun _ => W.neg) ha

theorem hull_cut (ha : a ∈ W.hull) (l u : ℕ) : cut l u a ∈ W.hull :=
  hull_map (cut l u) (continuous_cut l u)
    (by intros; rw [cut_add, cut_smul, cut_smul]) (fun _ => W.restrict l u) ha

theorem hull_dilate (ha : a ∈ W.hull) {p : ℕ} (hp : 0 < p) : dilate p a ∈ W.hull :=
  hull_map (dilate p) (continuous_pi fun n => continuous_apply (p*n))
    (by intros; rfl) (fun _ => W.dilate_mem hp) ha

theorem hull_bound (ha : a ∈ W.hull) (n : ℕ) : ‖a n‖ ≤ 1 := by
  let C : Set Word := {x | ‖x n‖ ≤ 1}
  have hs : W.atoms ⊆ C := fun _ hw => W.bound hw n
  have hc : IsClosed C := isClosed_le (continuous_apply n).norm continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change ‖x n‖ ≤ 1 at hx
    change ‖y n‖ ≤ 1 at hy
    change ‖u • x n + v • y n‖ ≤ 1
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]
  exact closedConvexHull_min hs hv hc ha

def Scaled (W : Waves) (k : ℝ) (a : Word) : Prop := ∃ x ∈ W.hull, a = k • x

namespace Scaled

theorem zero (W : Waves) (k : ℝ) : W.Scaled k 0 := ⟨0, W.hull_zero, (smul_zero k).symm⟩

theorem atom (ha : a ∈ W.atoms) : W.Scaled 1 a := ⟨a, mem_hull ha, (one_smul ℝ _).symm⟩

theorem rotate (h : W.Scaled k a) {z : ℂ} (hz : ‖z‖ = 1) : W.Scaled k (z • a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨z • x, hull_rotate hx hz, smul_comm _ _ _⟩

theorem neg (h : W.Scaled k a) : W.Scaled k (-a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨-x, hull_neg hx, (smul_neg _ _).symm⟩

theorem restrict (h : W.Scaled k a) (l u : ℕ) : W.Scaled k (cut l u a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨cut l u x, hull_cut hx _ _, cut_smul ..⟩

theorem dilate_mem (h : W.Scaled k a) {p : ℕ} (hp : 0 < p) : W.Scaled k (dilate p a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨dilate p x, hull_dilate hx hp, rfl⟩

theorem scale (h : W.Scaled k a) (t : ℝ) : W.Scaled (t*k) (t • a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x, hx, smul_smul ..⟩

theorem add (ha : W.Scaled k a) (hb : W.Scaled l b) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    W.Scaled (k+l) (a+b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  by_cases hz : k + l = 0
  · have hk₀ : k = 0 := by linarith
    have hl₀ : l = 0 := by linarith
    rw [hk₀,hl₀,zero_smul,zero_smul,add_zero,add_zero]
    exact zero _ _
  have hp : 0 < k+l := lt_of_le_of_ne (add_nonneg hk hl) (Ne.symm hz)
  have hmix : k / (k+l) + l / (k+l) = 1 := by rw [← add_div, div_self hz]
  refine ⟨(k / (k+l)) • x + (l / (k+l)) • y,
    convex_closedConvexHull hx hy (div_nonneg hk hp.le) (div_nonneg hl hp.le) hmix, ?_⟩
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hz, mul_div_cancel₀ _ hz]

theorem mono (ha : W.Scaled k a) (hk : 0 ≤ k) (hle : k ≤ l) : W.Scaled l a := by
  simpa only [add_zero, add_sub_cancel] using
    ha.add (zero W (l-k)) hk (sub_nonneg.mpr hle)

theorem bound (ha : W.Scaled k a) (hk : 0 ≤ k) (n : ℕ) : ‖a n‖ ≤ k := by
  obtain ⟨x,hx,rfl⟩ := ha
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_of_le_one_right hk (hull_bound hx n)

end Scaled
end Waves
end Chowla.Levels
end
end

-- Chowla.Swap.Division
/-! # Counting divisibility slices of positive prefixes -/

noncomputable section

open Finset
namespace Chowla.Swap

/-- Sum on a divisibility slice after division by the divisor. -/
lemma sum_dvd_div (N d : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range N, if d ∣ i + 1 then f ((i + 1) / d) else 0) =
      ∑ i ∈ range (N / d), f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    by_cases hd : d ∣ N + 1
    · rw [ite_eq_left hd, Nat.succ_div_of_dvd hd, sum_range_succ]
    · rw [ite_eq_right hd, Nat.succ_div_of_not_dvd hd, add_zero]

/-- The exact count on an initial segment, with the natural quotient on the right. -/
lemma sum_dvd (N d : ℕ) :
    (∑ i ∈ range N, if d ∣ i + 1 then (1 : ℝ) else 0) = ((N / d : ℕ) : ℝ) := by
  simpa using sum_dvd_div N d (fun _ => 1)

/-- A pair of distinct prime labels singles out multiples of their product. -/
lemma sum_dvd_pair (N : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (∑ i ∈ range N, (if p ∣ i + 1 then (1 : ℝ) else 0) *
      (if q ∣ i + 1 then (1 : ℝ) else 0)) = ((N / (p * q) : ℕ) : ℝ) := by
  rw [← sum_dvd]
  refine sum_congr rfl fun i _ => ?_
  have hd : p * q ∣ i + 1 ↔ p ∣ i + 1 ∧ q ∣ i + 1 :=
    ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
      fun h => ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hpi : p ∣ i + 1 <;> by_cases hqi : q ∣ i + 1 <;> simp [hd, hpi, hqi]

end Chowla.Swap
end

-- Chowla.Swap.Moments
/-! # Prime divisor counts in the ordinary law

The finite count of multiples gives the pair covariance. Centering
the divisor count leaves only the diagonal in its second moment.
-/

noncomputable section

noncomputable section
open Filter Finset Chowla.Law
open scoped Topology

namespace Chowla.Swap

/-- Rounding error in the count of multiples. -/
lemma abs_sum_dvd_sub (N : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ i ∈ range N, if d ∣ i + 1 then (1 : ℝ) else 0) - (N : ℝ) / d| ≤ 1 := by
  rw [sum_dvd]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hup : ((N / d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hlo : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * d := by
    rw [add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hd
  exact abs_le.mpr ⟨by linarith [(div_lt_iff₀ hd').mpr hlo],
    by linarith [(le_div_iff₀ hd').mpr hup]⟩

/-- The asymptotic density of multiples on an initial segment of length bX. -/
lemma tendsto_dvd (b : ℕ) {d : ℕ} (hd : 0 < d) :
    Tendsto (raw b (fun _ n => if d ∣ n then (1 : ℝ) else 0))
      atTop (𝓝 ((b : ℝ) * (d : ℝ)⁻¹)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun X => norm_nonneg _)) ?_
    tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hx : (b : ℝ) * (d : ℝ)⁻¹ = (((b * X : ℕ) : ℝ) / d) / X := by
    rw [Nat.cast_mul, div_right_comm, mul_div_cancel_right₀ _ hX'.ne', div_eq_mul_inv]
  rw [Real.norm_eq_abs, raw, hx, ← sub_div, abs_div, Nat.abs_cast, ← one_div]
  exact div_le_div_of_nonneg_right (abs_sum_dvd_sub (b * X) hd) hX'.le

variable (u : Cut) (b : ℕ)

lemma bdd_dvd (d : ℕ) : Bdd fun _ n => if d ∣ n then (1 : ℝ) else 0 := by
  refine ⟨1, fun _ n => ?_⟩
  by_cases h : d ∣ n <;> simp [h]

lemma I_dvd {d : ℕ} (hd : 0 < d) :
    I u b (fun _ n => if d ∣ n then (1 : ℝ) else 0) = b * (d : ℝ)⁻¹ :=
  tendsto_nhds_unique (tendsto_I u b (bdd_dvd d)) ((tendsto_dvd b hd).mono_left u.large)

lemma I_dvd_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    I u b (fun _ n => (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then 1 else 0)) =
    (b : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ +
      if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) else 0 := by
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : (if p ∣ n then (1 : ℝ) else 0) * (if p ∣ n then 1 else 0) =
        if p ∣ n then (1 : ℝ) else 0 := by split <;> simp
    simp only [he, I_dvd u b hp.pos, ↓reduceIte]
    ring
  · have he : raw b (fun _ n => (if p ∣ n then (1 : ℝ) else 0) *
        (if q ∣ n then 1 else 0)) = raw b (fun _ n => if p * q ∣ n then (1 : ℝ) else 0) := by
      funext X
      simp only [raw, sum_dvd_pair (b * X) hp hq h, sum_dvd]
    rw [ite_eq_right h, add_zero, I, he, ← I, I_dvd u b (Nat.mul_pos hp.pos hq.pos),
      Nat.cast_mul, mul_inv, mul_assoc]

/-- Covariance vanishes for distinct prime labels. -/
lemma I_dvd_cov {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    I u b (fun _ n => ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
      ((if q ∣ n then 1 else 0) - (q : ℝ)⁻¹)) =
      if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) else 0 := by
  have he (x y a c : ℝ) : (x - a) * (y - c) = x*y - x*c - a*y + a*c := by ring
  have xp := bdd_dvd p
  have xq := bdd_dvd q
  have ap := bdd_const ((p : ℝ)⁻¹)
  have aq := bdd_const ((q : ℝ)⁻¹)
  simp only [he]
  rw [I_add u b (((xp.mul xq).sub (xp.mul aq)).sub (ap.mul xq)) (ap.mul aq),
    I_sub u b ((xp.mul xq).sub (xp.mul aq)) (ap.mul xq),
    I_sub u b (xp.mul xq) (xp.mul aq), I_dvd_pair u b hp hq,
    I_mul_const u b xp, I_const_mul u b _ xq, I_dvd u b hp.pos, I_dvd u b hq.pos,
    I_const]
  ring

lemma bdd_dvd_count (a : Finset ℕ) :
    Bdd fun _ n => ∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0 :=
  bdd_sum a (fun p _ n => if p ∣ n then (1 : ℝ) else 0) (fun p _ => bdd_dvd p)

/-- Exact variance of a finite count of distinct prime divisors. -/
theorem I_prime_variance (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => ((∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹))^2) =
      ∑ p ∈ a, (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) := by
  let F : ℕ → Obs := fun p _ n => (if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹
  have hf (p : ℕ) : Bdd (F p) := (bdd_dvd p).sub (bdd_const _)
  have hfg (p q : ℕ) : Bdd (fun X n => F p X n * F q X n) := (hf p).mul (hf q)
  simp only [← sum_sub_distrib, sq, sum_mul_sum]
  rw [I_sum u b a (fun p X n => ∑ q ∈ a, F p X n * F q X n)
    (fun p _ => bdd_sum a (fun q X n => F p X n * F q X n) (fun q _ => hfg p q))]
  refine sum_congr rfl fun p hp => ?_
  rw [I_sum u b a (fun q X n => F p X n * F q X n) (fun q _ => hfg p q)]
  calc
    _ = ∑ q ∈ a, if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) else 0 :=
      sum_congr rfl fun q hq => I_dvd_cov u b (ha p hp) (ha q hq)
    _ = _ := by simp [hp, sq]

theorem I_prime_variance_le (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => ((∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹))^2) ≤ (b : ℝ) * (∑ p ∈ a, (p : ℝ)⁻¹) := by
  rw [I_prime_variance u b a ha, mul_sum]
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg b)

end Chowla.Swap
end
end

-- Chowla.Law.Actions
/-! # Translations, divisibility slices and time restrictions of the ordinary law

Translation loses two bounded end sums. The other identities already hold
on each finite grid, including for observations without a uniform bound.
-/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

private theorem raw_shift_error (b : ℕ) {f : Obs} (hf : Bdd f) (a : ℕ) :
    Tendsto (fun X => raw b (fun Y n => f Y (n+a)) X - raw b f X) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf
  refine squeeze_zero_norm (fun X => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat ((a : ℝ) * C + a * C))
  let F (i : ℕ) := f X (i+1)
  have bound (k : ℕ) : |∑ i ∈ range a, F (k+i)| ≤ (a : ℝ) * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_range, nsmul_eq_mul] using
      sum_le_card_nsmul (range a) (fun i => |F (k+i)|) C (fun i _ => hC X _)
  have h := sum_range_add F a (b*X)
  rw [Nat.add_comm a (b*X), sum_range_add F (b*X) a] at h
  have hshift : (∑ i ∈ range (b*X), f X (i+1+a)) = ∑ i ∈ range (b*X), F (a+i) :=
    sum_congr rfl fun i _ => congrArg (f X) (by omega : i+1+a = a+i+1)
  have hend : (∑ i ∈ range (b*X), F (a+i)) - (∑ i ∈ range (b*X), F i) =
      (∑ i ∈ range a, F (b*X+i)) - (∑ i ∈ range a, F (0+i)) := by
    simp only [zero_add]
    linarith only [h]
  rw [Real.norm_eq_abs, raw, raw, ← sub_div, hshift, hend, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (bound (b*X)) (bound 0))) (Nat.cast_nonneg _)

/-- Every fixed forward shift preserves the integral of a bounded observation. -/
theorem I_shift (u : Cut) (b : ℕ) {f : Obs} (hf : Bdd f) (a : ℕ) :
    I u b (fun X n => f X (n+a)) = I u b f := by
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique
    ((tendsto_I u b (hf.comp (fun n => n+a))).sub (tendsto_I u b hf))
    ((raw_shift_error b hf a).mono_left u.large)

/-- Division by d identifies its divisibility slice with the shorter grid. -/
theorem I_slice (u : Cut) (b : ℕ) (f : Obs) {d : ℕ} (hd : 0 < d) :
    I u (d*b) (fun X n => if d ∣ n then f X (n/d) else 0) = I u b f := by
  have he : raw (d*b) (fun X n => if d ∣ n then f X (n/d) else 0) = raw b f := by
    funext X
    rw [raw, raw, Swap.sum_dvd_div, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]
  unfold I
  rw [he]

/-- Dilation pulls an observation back from a divisibility slice. -/
theorem I_dilate (u : Cut) (b : ℕ) (f : Obs) {d : ℕ} (hd : 0 < d) :
    I u (d*b) (fun X n => if d ∣ n then f X n else 0) =
      I u b (fun X n => f X (d*n)) := by
  rw [← I_slice u b (fun X n => f X (d*n)) hd]
  apply I_congr
  intro X n _ _
  by_cases hn : d ∣ n
  · rw [ite_eq_left hn, ite_eq_left hn, Nat.mul_div_cancel' hn]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- Restricting the time coordinate to (0,a] shortens the integral. -/
theorem I_restrict (u : Cut) {a b : ℕ} (hab : a ≤ b) (f : Obs) :
    I u b (fun X n => if n ≤ a*X then f X n else 0) = I u a f := by
  have he : raw b (fun X n => if n ≤ a*X then f X n else 0) = raw a f := by
    funext X
    have ht : (range (b*X)).filter (fun i => i+1 ≤ a*X) = range (a*X) := by
      ext i
      rw [mem_filter, mem_range, mem_range]
      have := Nat.mul_le_mul_right X hab
      omega
    rw [raw, raw, ← sum_filter, ht]
  unfold I
  rw [he]

end Chowla.Law
end
end

-- Chowla.Divisors.Basic
/-! # Divisor counts in the initial word construction

The counts are defined on all integers, allowing negative exterior shifts.
The interval estimates apply at every start, including starts near zero.
-/

noncomputable section

noncomputable section
open Finset Chowla.Law

namespace Chowla.Divisors

def mass (A : Finset ℕ) : ℝ := ∑ d ∈ A, (d : ℝ)⁻¹

def w (A : Finset ℕ) (z : ℤ) : ℝ :=
  ∑ d ∈ A, if (d : ℤ) ∣ z then 1 else 0

def wPlus (A : Finset ℕ) (D : ℕ) (z : ℤ) : ℝ :=
  ∑ d ∈ A, if ((d / D : ℕ) : ℤ) ∣ z then 1 else 0

def W (A : Finset ℕ) (U V : ℝ) (z : ℤ) : ℝ :=
  if U ≤ w A z ∧ w A z ≤ V then w A z / mass A else 0

lemma mass_nonneg (A : Finset ℕ) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => by positivity

lemma w_nonneg (A : Finset ℕ) (z : ℤ) : 0 ≤ w A z :=
  sum_nonneg fun _ _ => by split <;> simp

lemma wPlus_nonneg (A : Finset ℕ) (D : ℕ) (z : ℤ) : 0 ≤ wPlus A D z :=
  sum_nonneg fun _ _ => by split <;> simp

lemma w_le_wPlus (A : Finset ℕ) (D : ℕ) (z : ℤ) (hd : ∀ d ∈ A, D ∣ d) : w A z ≤ wPlus A D z := by
  apply sum_le_sum
  intro d hda
  have h : ((d / D : ℕ) : ℤ) ∣ d := by exact_mod_cast Nat.div_dvd_of_dvd (hd d hda)
  split
  · rename_i hz
    rw [ite_eq_left (dvd_trans h hz)]
  · split <;> simp

lemma W_nonneg (A : Finset ℕ) (U V : ℝ) (z : ℤ) : 0 ≤ W A U V z := by
  unfold W
  split
  · exact div_nonneg (w_nonneg _ _) (mass_nonneg _)
  · exact le_rfl

lemma W_le (A : Finset ℕ) (U V : ℝ) (z : ℤ) : W A U V z ≤ w A z / mass A := by
  unfold W
  split
  · exact le_rfl
  · exact div_nonneg (w_nonneg _ _) (mass_nonneg _)

lemma W_le_cap (A : Finset ℕ) (U : ℝ) {V : ℝ} (hV : 0 ≤ V) (z : ℤ) :
    W A U V z ≤ V / mass A := by
  unfold W
  split
  · rename_i h
    exact div_le_div_of_nonneg_right h.2 (mass_nonneg _)
  · exact div_nonneg hV (mass_nonneg _)

lemma w_le_card (A : Finset ℕ) (z : ℤ) : w A z ≤ A.card := by
  simpa [w, wPlus] using sum_le_card_nsmul A (fun d => if (d : ℤ) ∣ z then (1 : ℝ) else 0)
    1 (fun d _ => by split <;> simp)

lemma wPlus_le_card (A : Finset ℕ) (D : ℕ) (z : ℤ) : wPlus A D z ≤ A.card := by
  simpa [w, wPlus] using sum_le_card_nsmul A
    (fun d => if ((d / D : ℕ) : ℤ) ∣ z then (1 : ℝ) else 0)
    1 (fun d _ => by split <;> simp)

lemma w_nat (A : Finset ℕ) (n : ℕ) :
    w A n = ∑ d ∈ A, if d ∣ n then (1 : ℝ) else 0 := by
  simp only [w, Int.natCast_dvd_natCast]

lemma bdd_w (A : Finset ℕ) (z : ℕ → ℤ) : Bdd fun _ n => w A (z n) :=
  ⟨A.card, fun _ _ => by rw [abs_of_nonneg (w_nonneg _ _)]; exact w_le_card _ _⟩

lemma bdd_wPlus (A : Finset ℕ) (D : ℕ) (z : ℕ → ℤ) : Bdd fun _ n => wPlus A D (z n) :=
  ⟨A.card, fun _ _ => by rw [abs_of_nonneg (wPlus_nonneg _ _ _)]; exact wPlus_le_card _ _ _⟩

lemma I_w (u : Cut) (b : ℕ) (A : Finset ℕ) (ha : ∀ d ∈ A, 0 < d) :
    I u b (fun _ n => w A n) = b * mass A := by
  simp only [w_nat]
  rw [I_sum u b A (fun d _ n => if d ∣ n then (1 : ℝ) else 0)
    (fun d _ => Swap.bdd_dvd d), mass, mul_sum]
  exact sum_congr rfl fun d hd => Swap.I_dvd u b (ha d hd)

end Chowla.Divisors
end
end

-- Chowla.Law.Residual
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable {u : Cut} {a b : ℕ} {f g : Obs} {δ ε t : ℝ}

theorem Fit.resid_le (hf : Fit u b f δ) (hg : Exterior {0} g) (t : ℝ) :
    2*t*resid u b f g ≤ t^2 * I u b (fun X n => (g X n)^2) + δ := by
  have h := hf.near _ (hf.ext.add (hg.map fun x => t*x))
  rw [loss_variation u b hf.ext.bdd hg.bdd] at h
  linarith

theorem Fit.abs_resid_le (hf : Fit u b f δ) (hg : Exterior {0} g)
    {C : ℝ} (hC : ∀ X n, |g X n| ≤ C) (ht : 0 < t) :
    |resid u b f g| ≤ (t^2 * (b * C^2) + δ) / (2*t) := by
  have h := I_mono u b hg.bdd.sq (bdd_const (C^2)) (fun X n => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC X n) _)
  rw [I_const] at h
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  rw [le_div_iff₀ (by positivity : 0 < 2*t), mul_comm, ← abs_of_pos (by positivity : 0 < 2*t),
    ← abs_mul, abs_le]
  have hn := hf.resid_le hg (-t)
  rw [neg_sq] at hn
  constructor <;> linarith only [hn, hm, hf.resid_le hg t]

theorem Fit.test (hf : Fit u b f δ) (a : ℕ) (hg : Exterior {↑a} g)
    {C : ℝ} (hC : ∀ X n, |g X n| ≤ C) (ht : 0 < t) :
    |I u b (fun X n => (u.y X (n+a) - f X (n+a)) * g X n)| ≤
    (t^2 * (b * C^2) + δ) / (2*t) := by
  let w : Obs := fun X n => if a ≤ n then g X (n-a) else 0
  have hw : Exterior {0} w := by simpa [w] using hg.shiftSub a
  have hwC : ∀ X n, |w X n| ≤ C := by
    intro X n
    dsimp [w]
    split
    · exact hC _ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hC X n)
  have h := hf.abs_resid_le hw hwC ht
  unfold resid at h
  rw [← I_shift _ _ ((u.bdd_y.sub hf.ext.bdd).mul hw.bdd) a] at h
  simpa [w] using h

theorem Fit.unit_test (hf : Fit u b f (t^2)) (a : ℕ) (hg : Exterior {↑a} g)
    (hC : UnitBound g) (ht : 0 < t) :
    |I u b (fun X n => (u.y X (n+a) - f X (n+a)) * g X n)| ≤
    t * (b + 1) / 2 := by
  apply (hf.test a hg (C := 1) hC ht).trans
  exact le_of_eq (by field_simp)

end Chowla.Law
end
end

-- Chowla.Law.Rounding
noncomputable section
open Finset
namespace Chowla.Law

def lowerRound (δ x : ℝ) : ℝ :=
  (if x < 0 then (-1:ℝ) else 1) * (⌊|x|/δ⌋₊ * δ)

theorem lowerRound_neg (δ x : ℝ) : lowerRound δ (-x) = -lowerRound δ x := by
  unfold lowerRound
  rcases lt_trichotomy x 0 with h|h|h
  · simp [h,show ¬ -x < 0 by linarith]
  · simp [h]
  · simp [h, show ¬ x < 0 by linarith]

theorem lowerRound_bound {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |lowerRound δ x| ≤ |x| ∧ |x - lowerRound δ x| ≤ δ := by
  have h₁ := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity : 0 ≤ |x|/δ))
  have h₂ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|x|/δ))
  have h₃ : 0 ≤ (⌊|x|/δ⌋₊:ℝ)*δ := by positivity
  unfold lowerRound
  split
  next h =>
    rw [neg_one_mul, abs_neg, abs_of_nonneg h₃, sub_neg_eq_add,abs_le]
    rw [abs_of_neg h] at *
    exact ⟨h₁, by constructor <;> linarith⟩
  next h =>
    rw [one_mul,abs_of_nonneg h₃,abs_le]
    rw [abs_of_nonneg (le_of_not_gt h)] at *
    exact ⟨h₁, by constructor <;> linarith⟩

theorem Cut.rounded (u : Cut) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Obs, Query q ∧ UnitBound q ∧ ∀ X n, |u.y X n - q X n| ≤ δ := by
  let q : Obs := fun X n => lowerRound δ (u.y X n)
  refine ⟨q,⟨?_,?_⟩, fun X n => (lowerRound_bound hδ _).1.trans (u.unit X n),
    fun _ _ => (lowerRound_bound hδ _).2⟩
  · let I := range (⌊1/δ⌋₊+1)
    let S : Finset ℝ := {-1,1}
    refine ((S ×ˢ I).finite_toSet.image
      (fun v : ℝ × ℕ => v.1 * (v.2 * δ))).subset ?_
    rintro _ ⟨⟨X,n⟩,rfl⟩
    refine ⟨(if u.y X n < 0 then (-1:ℝ) else 1,⌊|u.y X n|/δ⌋₊),?_,rfl⟩
    refine mem_product.mpr ⟨by split <;> simp [S],mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (u.unit _ _) hδ.le)
  · intro d hd
    filter_upwards [u.scale d hd] with X hX n
    dsimp only [q]
    rw [hX n]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_L_eq hd) with h|h
    · rw [h, one_mul, one_mul]
    · rw [h, neg_one_mul, neg_one_mul,lowerRound_neg]

theorem prod_approx {s : Finset ℕ} {x y : ℕ → ℝ} {δ : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (he : ∀ i, |x i-y i| ≤ δ) :
    |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| ≤ s.card * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hs : |∏ j ∈ s, y j| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hy j)
    refine (abs_sub_le _ (x i * ∏ j ∈ s, y j) _).trans ?_
    rw [← mul_sub, ← sub_mul, abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hx _)).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) hs).trans (he _))

end Chowla.Law
end

-- Chowla.Law.Covariance
noncomputable section
noncomputable section
namespace Chowla.Law

variable {u : Cut} {a d b B : ℕ} {f g : Obs} {δ : ℝ}

private theorem loss_sub_eq (u : Cut) (b : ℕ) (hf : Bdd f) (hg : Bdd g) :
    loss u b f - loss u b g =
      I u b (fun X n => (u.y X n - f X n)^2 - (u.y X n - g X n)^2) :=
  (I_sub u b (u.bdd_y.sub hf).sq (u.bdd_y.sub hg).sq).symm

theorem Fit.restrict (hf : Fit u b f δ) (hab : a ≤ b) : Fit u a f δ := by
  refine ⟨hf.ext, hf.bound, ?_⟩
  intro g hg
  let k : Obs := fun X n => f X n + if n ≤ a*X then g X n - f X n else 0
  have hk : Exterior {0} k := hf.ext.add ((hg.sub hf.ext).restrict a)
  have e : loss u b f - loss u b k = loss u a f - loss u a g := by
    rw [loss_sub_eq u b hf.bound.bdd hk.bdd, loss_sub_eq u a hf.bound.bdd hg.bdd,
      ← I_restrict u hab]
    apply I_congr
    intro X n _ _
    by_cases hn : n ≤ a*X <;> simp [k, hn]
  linarith only [e, hf.near k hk]

private theorem sq_move_L (hd : 0 < d) (x y : ℝ) :
    (L d * x - y)^2 = (x - L d * y)^2 := by
  have h : L d * (L d * x - y) = x - L d * y := by
    rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul]
  rw [← h, mul_pow, L_sq hd, one_mul]

theorem Fit.dilate (hf : Fit u (d*b) f δ) (hd : 0 < d) :
    Fit u b (fun X n => L d * f X (d*n)) δ := by
  let F : Obs := fun X n => L d * f X (d*n)
  have hF : Exterior {0} F := (Exterior.const (L d)).mul (hf.ext.dilate hd)
  refine ⟨hF, ?_, ?_⟩
  · intro X n
    rw [abs_mul, abs_L_eq hd, one_mul]
    exact hf.bound X _
  intro g hg
  let k : Obs := fun X n => f X n +
    ((if d ∣ n then L d * g X (n/d) else 0) - (if d ∣ n then f X n else 0))
  have hk : Exterior {0} k :=
    hf.ext.add ((((Exterior.const (L d)).mul hg).divide hd).sub (hf.ext.restrictDvd hd))
  let D : Obs := fun X n => (u.y X n - f X n)^2 - (u.y X n - k X n)^2
  have e : loss u (d*b) f - loss u (d*b) k = loss u b F - loss u b g := by
    rw [loss_sub_eq u (d*b) hf.bound.bdd hk.bdd, loss_sub_eq u b hF.bdd hg.bdd]
    calc
      I u (d*b) D = I u (d*b) (fun X n => if d ∣ n then D X n else 0) := by
        apply I_congr
        intro X n _ _
        by_cases hn : d ∣ n <;> simp [hn, D, k]
      _ = I u b (fun X n => D X (d*n)) := I_dilate u b D hd
      _ = _ := by
        apply I_eventually
        filter_upwards [u.scale d hd] with X hX n
        have hk' : k X (d*n) = L d * g X n := by
          simp [k, Nat.mul_div_cancel_left _ hd]
        dsimp only [D, F]
        rw [hk', hX n, sq_move_L hd, ← mul_sub, mul_pow, L_sq hd, one_mul]
  change loss u b F ≤ loss u b g + δ
  linarith only [e, hf.near k hk]

theorem Fit.covariance (hf : Fit u B f δ) (hd : 0 < d) (hdb : d*b ≤ B) :
    sqerr u b (fun X n => f X (d*n)) (fun X n => L d * f X n) ≤ 4*δ := by
  have hb : b ≤ B := (Nat.le_mul_of_pos_left b hd).trans hdb
  calc
    _ = sqerr u b (fun X n => L d * f X (d*n)) f :=
      I_congr u b fun X n _ _ => (sq_move_L hd (f X (d*n)) (f X n)).symm
    _ ≤ 2 * (δ + δ) := ((hf.restrict hdb).dilate hd).sqerr_le (hf.restrict hb)
    _ = 4 * δ := by linarith

end Chowla.Law
end
end

-- Chowla.Divisors.Caps
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

lemma sum_shift_dvd_le (z : ℤ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ range n, if (d : ℤ) ∣ z+i then (1 : ℝ) else 0) ≤
      n * (d : ℝ)⁻¹ + 1 := by
  let a := ((z - 1) % (d : ℤ)).toNat
  have h0 : 0 ≤ (z-1) % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : (z-1) % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  have ha : a < d := by unfold a; omega
  have he (i : ℕ) : (d : ℤ) ∣ z+i ↔ d ∣ a+i+1 := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_add, Int.natCast_add, Int.natCast_one,
      show (a:ℤ) = (z-1) % (d:ℤ) from Int.toNat_of_nonneg h0, add_assoc]
    conv_lhs => rw [show z+(i:ℤ) = z-1+(i+1) by omega]
    rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    conv_lhs => rw [Int.add_emod]
    conv_rhs => rw [Int.add_emod, Int.emod_emod]
  let f (j : ℕ) := if d ∣ j+1 then (1 : ℝ) else 0
  have h : (∑ i ∈ range n, f (a+i)) ≤ ∑ i ∈ range (a+n), f i := by
    rw [sum_range_add]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by unfold f; split <;> simp)
  simp only [he]
  refine h.trans ?_
  dsimp only [f]
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [Swap.sum_dvd, ← div_eq_mul_inv, ← div_self hp.ne', ← add_div, le_div_iff₀ hp]
  exact_mod_cast (Nat.div_mul_le_self (a+n) d).trans (show a+n ≤ n+d by omega)

lemma sum_w_le (A : Finset ℕ) (z : ℤ) (n : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) :
    (∑ i ∈ range n, w A (z+i)) ≤ (n+2*(Q:ℝ))*mass A := by
  unfold w mass
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d hd => (sum_shift_dvd_le z n (hQ.trans_le (ha d hd).1)).trans ?_
  have h : (0:ℝ) < d := by exact_mod_cast hQ.trans_le (ha d hd).1
  rw [add_mul]
  apply add_le_add le_rfl
  rw [← div_eq_mul_inv, one_le_div h]
  exact_mod_cast (ha d hd).2.le

lemma sum_wPlus_le (A : Finset ℕ) (D : ℕ) (z : ℤ) (n : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hD : 0 < D) (hd : ∀ d ∈ A, D ∣ d) :
    (∑ i ∈ range n, wPlus A D (z+i)) ≤ ((D:ℝ)*n+2*Q)*mass A := by
  unfold wPlus mass
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d hda => ?_
  have hdn : 0 < d := hQ.trans_le (ha d hda).1
  have h : (0:ℝ) < d := by exact_mod_cast hdn
  have he : 0 < d / D := Nat.div_pos (Nat.le_of_dvd hdn (hd d hda)) hD
  refine (sum_shift_dvd_le z n he).trans ?_
  rw [Nat.cast_div (hd d hda) (by positivity : (D : ℝ) ≠ 0), inv_div, add_mul,
    show (n:ℝ)*(D/d:ℝ) = D*n*(d:ℝ)⁻¹ by ring]
  apply add_le_add le_rfl
  rw [← div_eq_mul_inv, one_le_div h]
  exact_mod_cast (ha d hda).2.le

lemma sum_W_le (A : Finset ℕ) (U V : ℝ) (z : ℤ) (n : ℕ) {Q : ℕ} (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hm : 0 < mass A) :
    (∑ i ∈ range n, W A U V (z+i)) ≤ n+2*(Q:ℝ) := by
  refine (sum_le_sum (s := range n) (fun i _ => W_le A U V (z+i))).trans ?_
  rw [← sum_div, div_le_iff₀ hm]
  exact sum_w_le _ _ _ hQ ha

end Chowla.Divisors
end
end

-- Chowla.Divisors.Period
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {A : Finset ℕ} {Q : ℕ}

lemma w_modEq (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    {x y : ℕ} (h : x ≡ y [MOD (2*Q).factorial]) : w A x = w A y := by
  rw [w_nat,w_nat]
  refine sum_congr rfl fun d hd => ?_
  simp only [h.dvd_iff (Nat.dvd_factorial (hQ.trans_le (hA d hd).1) (hA d hd).2.le)]

lemma W_modEq (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (U V : ℝ)
    {x y : ℕ} (h : x ≡ y [MOD (2*Q).factorial]) : W A U V x = W A U V y := by
  simp only [W,w_modEq hQ hA h]

lemma w_coprime (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    {d : ℕ} (hd : d.Coprime (2*Q).factorial) (x : ℕ) :
    w A (↑(d*x)) = w A x := by
  rw [w_nat,w_nat]
  refine sum_congr rfl fun a ha => ?_
  have h := (hd.of_dvd_right
    (Nat.dvd_factorial (hQ.trans_le (hA a ha).1) (hA a ha).2.le)).symm
  have he : a ∣ d*x ↔ a ∣ x :=
    ⟨fun hax => h.dvd_of_dvd_mul_left hax, fun hax => dvd_mul_of_dvd_right hax _⟩
  simp only [he]

lemma W_coprime (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (U V : ℝ)
    {d : ℕ} (hd : d.Coprime (2*Q).factorial) (x : ℕ) :
    W A U V (↑(d*x)) = W A U V x := by
  simp only [W,w_coprime hQ hA hd]

lemma I_period_mul (u : Cut) (b : ℕ) {M : ℕ} (f : ℕ → ℝ)
    (hf : Bdd (fun _ n => f n)) (hper : ∀ x, f (x+M) = f x) :
    (M:ℝ) * I u b (fun _ n => f n) = b * ∑ i ∈ range M, f i := by
  have h (n : ℕ) : ∑ i ∈ range M, f (n+i) = ∑ i ∈ range M, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := sum_range_succ' (fun i => f (n+i)) M
      rw [sum_range_succ, hper,Nat.add_zero] at e
      rw [← ih]
      simp only [Nat.succ_add, Nat.add_succ] at e ⊢
      exact (add_right_cancel e).symm
  let F (i : ℕ) : Obs := fun _ n => f (n+i)
  have hb (i : ℕ) : Bdd (F i) := by
    obtain ⟨C,hC⟩ := hf
    exact ⟨C,fun X n => hC X _⟩
  calc
    _ = ∑ i ∈ range M, I u b (F i) := by
      simp only [F, I_shift u b hf, sum_const, card_range, nsmul_eq_mul]
    _ = I u b (fun _ n => ∑ i ∈ range M, f (n+i)) :=
      (I_sum u b _ F (fun i _ => hb i)).symm
    _ = _ := by simp only [h,I_const]

lemma I_period_scale (u : Cut) (b k : ℕ) {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (hf : Bdd (fun _ n => f n)) (hper : ∀ x, f (x+M) = f x) :
    I u (k*b) (fun _ n => f n) = k * I u b (fun _ n => f n) := by
  apply mul_left_cancel₀ (by positivity : (M:ℝ) ≠ 0)
  rw [I_period_mul u _ _ hf hper, mul_left_comm (M:ℝ), I_period_mul u _ _ hf hper,
    Nat.cast_mul, mul_assoc]

end Chowla.Divisors
end
end
