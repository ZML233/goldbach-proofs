import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A077Raising
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A079Ladder

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Minimax.Room
/-! # Fitting the inverse theorem inside the permitted triple-logarithmic scale -/

noncomputable section
noncomputable section
open Filter Real

namespace ArrayChowla.Minimax
open Ladder (triple triple_tendsto)

variable {C H B : ℕ} {a c : ℝ}

/-- Exponential size of the required base interval is automatic in this range. -/
theorem triple_room : ∀ᶠ H : ℕ in atTop, 1 ≤ triple H ∧ exp (triple H) ≤ H := by
  have hlog : Tendsto (fun H : ℕ => log H) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [triple_tendsto.eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hlog).eventually_gt_atTop 0] with H ht hh h
  refine ⟨ht,?_⟩
  rw [triple, exp_log (show 0 < log (log H) from h)]
  exact (log_le_self (zero_le_one.trans hh)).trans (log_le_self (Nat.cast_nonneg H))

theorem base_square : ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
    (H:ℝ)^(1/20:ℝ) ≤ log B → H^2 ≤ B := by
  filter_upwards [eventually_gt_atTop 0,
    Ladder.log_smaller 2 (by norm_num) (by norm_num : (0:ℝ) < 1/20)] with H hh h
  intro B hb hlo
  have he : (H:ℝ)^2 ≤ (B:ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, Nat.cast_ofNat]
    exact h.trans hlo
  exact_mod_cast he

/-- An arbitrary fixed power of the original accuracy parameter fits with
an explicit reduction of the triple-logarithm exponent. -/
theorem power_room (hc : 0 < c) (hca : c * (2*C) ≤ a) :
    ∀ᶠ H : ℕ in atTop, (triple H ^ c + C)^C ≤ triple H ^ a := by
  have ht : Tendsto (fun H : ℕ => triple H ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp triple_tendsto
  filter_upwards [triple_tendsto.eventually_ge_atTop 1,ht.eventually_ge_atTop C,
    ht.eventually_ge_atTop 2] with H hH h₁ h₂
  have h₃ : 0 ≤ triple H := zero_le_one.trans hH
  have hu : triple H ^ c + C ≤ (triple H ^ c)^2 := by
    have hn : 0 ≤ triple H ^ c := by positivity
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hn]
  refine (pow_le_pow_left₀ (by positivity) hu C).trans ?_
  rw [← pow_mul, ← Real.rpow_mul_natCast h₃]
  push_cast
  exact rpow_le_rpow_of_exponent_le hH hca

theorem inverse_room (hC : 2 ≤ C) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t →
      ∀ᶠ H : ℕ in atTop, let q := (triple H ^ c + C)^C; q ≤ triple H ^ a₀ ∧ q ≤ triple H ^ a₁ ∧ exp q ≤ H := by
  let a := min 1 (min a₀ a₁)
  have ha : 0 < a := lt_min zero_lt_one (lt_min ha₀ ha₁)
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨a / (2*C),by positivity,?_⟩
  intro c hpos hu
  have hac : c * (2*C) ≤ a := (le_div_iff₀ (by positivity)).mp hu
  filter_upwards [power_room hpos hac,triple_room] with H hq hh
  have hm {x : ℝ} (hx : a ≤ x) := hq.trans (rpow_le_rpow_of_exponent_le hh.1 hx)
  have ht := hm (show a ≤ 1 from min_le_left _ _)
  rw [rpow_one] at ht
  exact ⟨hm ((min_le_right _ _).trans (min_le_left _ _)),
    hm ((min_le_right _ _).trans (min_le_right _ _)),(exp_le_exp.mpr ht).trans hh.2⟩

end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Scales
/-! # Choosing the reference length for the comparison theorem

At fixed accuracy the smaller prime regime uses an auxiliary length
formed from the prime scale alone. At variable accuracy the actual
base length supports the whole enlargement of the product geometry.
-/

noncomputable section
noncomputable section
open Filter Real
namespace ArrayChowla.Minimax
open Ladder (triple triple_tendsto)

variable {H P B C d : ℕ} {q K : ℝ}

def auxLength (P : ℕ) := ⌈(log P)^5⌉₊

lemma rpow_from_pow {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) :
    (x^n)^(1/(n:ℝ)) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    one_div, mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by positivity),Real.rpow_one]

theorem aux_room (K : ℝ) :
    ∀ᶠ P : ℕ in atTop, K ≤ auxLength P ∧ (auxLength P)^2 ≤ P ∧
      log P ≤ (auxLength P:ℝ)^(1/5:ℝ) ∧ (auxLength P:ℝ)^(1/20:ℝ) ≤ log P := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (isLittleO_log_rpow_rpow_atTop (40:ℝ)
    (by norm_num : (0:ℝ) < 1)).def zero_lt_one
  filter_upwards [ht.eventually_ge_atTop 2, ht.eventually_ge_atTop K,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb] with P hl hK hP
  change 2 ≤ log P at hl
  change K ≤ log P at hK
  have h : 1 ≤ log P := by linarith only [hl]
  have hp : 0 ≤ log P := zero_le_one.trans h
  have hh : log P ^ 5 ≤ auxLength P := Nat.le_ceil _
  have hu : (auxLength P:ℝ) ≤ log P ^ 20 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ log P ^ 5)).le.trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ h (by decide : 6 ≤ 20))
    rw [pow_succ (log P) 5]
    linarith only [mul_le_mul_of_nonneg_left hl (pow_nonneg hp 5),one_le_pow₀ (n:=5) h]
  refine ⟨hK.trans ((le_self_pow₀ h (by decide : 5 ≠ 0)).trans hh), ?_, ?_, ?_⟩
  · have h₀ : log P ^ 40 ≤ (P:ℝ) := by
      change ‖log P ^ (40:ℝ)‖ ≤ (1:ℝ) * ‖(P:ℝ) ^ (1:ℝ)‖ at hP
      have hpw : log P ^ (40:ℝ) = log P ^ (40:ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (log P) 40
      rw [Real.rpow_one, hpw, one_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)] at hP
      exact hP
    have hh' := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
    rw [← pow_mul] at hh'
    exact_mod_cast hh'.trans h₀
  · have hh' := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/5)
    have he : (log P ^ 5) ^ (1/5:ℝ) = log P := by
      simpa only [Nat.cast_ofNat] using rpow_from_pow hp (by decide : 5 ≠ 0)
    exact he.ge.trans hh'
  · refine (Real.rpow_le_rpow (by positivity) hu (by norm_num : (0:ℝ) ≤ 1/20)).trans_eq ?_
    simpa only [Nat.cast_ofNat] using rpow_from_pow hp (by decide : 20 ≠ 0)

/-- The small-prime scale condition is implied by the first logarithm. -/
theorem small_room (K : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ P : ℕ, log H ^ 1 ≤ (P:ℝ) → (↑(2*P):ℝ) ≤ (H:ℝ)^(1/100:ℝ) →
      ∃ H₀ : ℕ, H₀^2 ≤ P ∧ H₀ ≤ H ∧
        log P ≤ (H₀:ℝ)^(1/5:ℝ) ∧ (H₀:ℝ)^(1/20:ℝ) ≤ log P ∧ K ≤ H₀ := by
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.1 (aux_room K)
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop P₀] with H hH h
  intro P hp hsize
  rw [pow_one] at hp
  obtain ⟨hK,h₂,h₃,h₄⟩ := hP₀ P (Nat.cast_le.mp (h.trans hp))
  have h₁ : (P:ℝ) ≤ H :=
    ((Nat.cast_le.mpr (show P ≤ 2*P by omega)).trans hsize).trans
      (by
        simpa using rpow_le_rpow_of_exponent_le
          (show 1 ≤ (H:ℝ) by exact_mod_cast hH) (by norm_num : (1/100:ℝ) ≤ 1))
  have ph : P ≤ H := by exact_mod_cast h₁
  exact ⟨_,h₂,(show auxLength P ≤ auxLength P ^ 2 by nlinarith).trans (h₂.trans ph),h₃,h₄,hK⟩

/-- The two exponential losses at an admissible polynomial input. -/
theorem exp_room (C : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ r : ℝ, r ≤ triple H → exp ((exp r+C)^C) ≤ H := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (tendsto_exp_div_pow_atTop 2).comp triple_tendsto
  filter_upwards [eventually_gt_atTop 0,ht.eventually_gt_atTop 1,
    triple_tendsto.eventually_ge_atTop C,triple_room,hu.eventually_ge_atTop 2]
    with H hH hh hC hw h
  intro r hr
  have hlog : 0 < log H := zero_lt_one.trans (show 1 < log H from hh)
  have hlog' : 0 < log (log H) := log_pos hh
  let t := triple H
  have h₀ : 1 ≤ t := hw.1
  have ht₀ : 0 < t := zero_lt_one.trans_le h₀
  have hct : C * (t+C) ≤ exp t := by
    have h₂ : 2 * t ^ 2 ≤ exp t := (le_div_iff₀ (sq_pos_of_pos ht₀)).mp h
    refine le_trans ?_ h₂
    change (C:ℝ) ≤ t at hC
    have h₁ := mul_le_mul hC (show t+C ≤ t+t by linarith only [hC]) (by positivity) ht₀.le
    linarith only [h₁]
  have he : exp r + C ≤ exp (t+C) := by
    have hd := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr ht₀.le) (Nat.cast_nonneg C)
    rw [exp_add]
    have hrt : exp r ≤ exp t := exp_le_exp.mpr hr
    linarith only [hrt,hd,mul_le_mul_of_nonneg_left (add_one_le_exp C) (exp_pos t).le]
  apply (exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) he C)).trans
  rw [← exp_nat_mul]
  have hl : exp (exp t) = log H := by
    unfold t triple
    rw [exp_log hlog', exp_log hlog]
  exact (exp_le_exp.mpr ((exp_le_exp.mpr hct).trans_eq hl)).trans_eq
    (exp_log (by positivity))

/-- A single decreased exponent works for all current levels and all
permitted test precisions. -/
theorem tower_room (hd : 2 ≤ d) (C : ℕ) (hK : 0 ≤ K) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ H : ℕ in atTop, ∀ q : ℝ, 2 ≤ q → q ≤ triple H ^ a →
      exp ((exp ((K + 3*q + d)^d) + C)^C) ≤ H := by
  let a := (1:ℝ)/(↑(2*d):ℝ)
  have ha : 0 < a := by
    unfold a
    have : 0 < d := by omega
    positivity
  have ht : Tendsto (fun H : ℕ => triple H ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp triple_tendsto
  refine ⟨a,ha,?_⟩
  filter_upwards [triple_room,exp_room C,ht.eventually_ge_atTop (K+d),
    ht.eventually_ge_atTop 4] with H h₀ h₁ h₂ h₃
  intro q hq hu
  apply h₁
  have hp : 0 ≤ q := by linarith
  have hq' : K + 3*q + d ≤ (triple H ^ a)^2 := by
    have hn : 0 ≤ triple H ^ a := hp.trans hu
    linarith only [h₂,h₃,hu,mul_le_mul_of_nonneg_right h₃ hn]
  refine (pow_le_pow_left₀ (by positivity) hq' d).trans_eq ?_
  rw [← pow_mul, ← Real.rpow_mul_natCast (zero_le_one.trans h₀.1)]
  unfold a
  rw [div_mul_cancel₀ _ (by exact_mod_cast (by omega : 2*d ≠ 0)), rpow_one]

end ArrayChowla.Minimax
end
end
