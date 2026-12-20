import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes

/-
SPDX-License-Identifier: Apache-2.0
Adapt the probe dimension bounds and the monomial counting comparison.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

private lemma ascFactorial_bound {a b k : ℕ} (hk : 0 < k)
    (h : a ≤ k * b) (n : ℕ) :
    a.ascFactorial n ≤ k ^ n * b.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, pow_succ', Nat.ascFactorial_succ, mul_mul_mul_comm k]
    refine Nat.mul_le_mul ?_ ih
    rw [mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ hk)

/-- Compare dimensions by a ratio of (degree + 1), via termwise
comparison in the binomial coefficient formulas. -/
lemma compare_card (σ : Type*) [Fintype σ] {a b k : ℕ}
    (hk : 0 < k) (h : a + 1 ≤ k * (b + 1)) :
    Fintype.card (Mon σ a) ≤ k ^ Fintype.card σ * Fintype.card (Mon σ b) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card σ).factorial_pos
  rw [Mon.card, Mon.card,
    ← Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact ascFactorial_bound hk h _

private lemma aspect_degree (T : ℕ) (hT : 0 < T) (a : Bool) :
    g.plan.L T (g.depth T) a + 1 ≤ ⌈g.R⌉₊ * (g.shallow T + 1) := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hl : g.K ^ 2 * T + 1 ≤ g.R * (g.scale.rho * T) := by
    have hC : 0 < g.C := g.C_pos
    have hK : 2 ≤ g.K := (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans g.K_large
    have hc : g.C ^ 12 ≤ g.K ^ 12 := pow_le_pow_left₀ hC.le g.CK_order 12
    have hbudget : (g.K ^ 2 + 1) * g.C ^ 12 ≤ g.R := by
      have hk2 : 1 ≤ g.K ^ 2 := one_le_pow₀ (by linarith only [hK])
      have h2 : g.K ^ 2 + 1 ≤ g.K ^ 3 := by
        rw [pow_succ]
        nlinarith only [hk2, mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg g.K)]
      calc
        _ ≤ g.K ^ 3 * g.K ^ 12 := mul_le_mul h2 hc (by positivity) (by positivity)
        _ = g.K ^ 15 := by ring
        _ ≤ g.K ^ 100 := pow_le_pow_right₀ (by linarith only [hK]) (by decide)
        _ ≤ g.R := g.R_big
    have hscale : g.K ^ 2 + 1 ≤ g.R * g.scale.rho := by
      unfold OAI.NumberTheory.ABC.Scale.rho
      rw [g.scale_S, ← pow_mul]
      rw [mul_one_div]
      exact (le_div_iff₀ (by positivity)).mpr hbudget
    calc
      _ ≤ (g.K ^ 2 + 1) * (T : ℝ) := by nlinarith only [ht]
      _ ≤ (g.R * g.scale.rho) * (T : ℝ) := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := mul_assoc ..
  exact ((add_le_add (g.L_bound T hT a) le_rfl).trans hl).trans
    (mul_le_mul (Nat.le_ceil _) (Nat.lt_floor_add_one _).le
      (mul_nonneg g.rho_pos.le (by positivity)) (by positivity))

lemma row_nonempty (T : ℕ) : Nonempty (g.Row T) :=
  ⟨⟨false, Classical.ofNonempty⟩⟩

/-- Polynomial dimension growth and suitable aspect. -/
theorem dimensions :
    ∃ growth : ℕ, ∀ᶠ T : ℕ in atTop,
      Fintype.card (g.Row T) ≤ T ^ growth ∧
      Fintype.card (g.Col T) ≤ T ^ growth ∧
      log (Fintype.card (g.Row T)) ≤ (g.scale.n : ℝ) + log (Fintype.card (g.Col T)) := by
  let B := Fintype.card Bool * ⌈g.R⌉₊ ^ Fintype.card g.σ
  have hR : 2 ≤ g.R := (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans g.R_large
  have hRp : 0 < g.R := by linarith only [hR]
  have hr : 0 < ⌈g.R⌉₊ := Nat.ceil_pos.mpr hRp
  have hb : 0 < B := by unfold B; positivity
  have hlog : log B ≤ g.scale.n := by
    unfold B
    rw [Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hc : (⌈g.R⌉₊ : ℝ) ≤ 2 * g.R := by
      linarith only [Nat.ceil_lt_add_one hRp.le, hR]
    have hlc : Real.log (⌈g.R⌉₊ : ℝ) ≤ 2 * g.R := (Real.log_le_self (by positivity)).trans hc
    have hl2 : Real.log 2 ≤ g.R := (Real.log_le_self (by norm_num)).trans hR
    have hsum : g.R + g.R * (2 * g.R) ≤ g.R ^ 4 := by
      have hsq : 4 ≤ g.R ^ 2 := by nlinarith only [hR, sq_nonneg (g.R - 2)]
      nlinarith only [hsq, hR, mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg g.R),
        mul_nonneg (sub_nonneg.mpr hR) hRp.le]
    calc
      _ ≤ g.R + g.R * (2 * g.R) := add_le_add hl2
        (mul_le_mul (g.card_le) hlc (Real.log_nonneg (by exact_mod_cast hr)) hRp.le)
      _ ≤ g.R ^ 4 := hsum
      _ ≤ g.R ^ 100 := pow_le_pow_right₀ (by linarith only [hR]) (by decide)
      _ ≤ _ := g.n_big
  refine ⟨Fintype.card g.σ + 1, ?_⟩
  filter_upwards [eventually_ge_atTop B] with T hT
  have ht := hb.trans_le hT
  have ratio : Fintype.card (g.Row T) ≤ B * Fintype.card (g.Col T) := by
    unfold B
    rw [Fintype.card_sigma, mul_assoc, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ =>
      compare_card g.σ hr (g.aspect_degree T ht a)
  have col : Fintype.card (g.Col T) ≤ T ^ Fintype.card g.σ := by
    have := g.three_depth_le T
    have := g.shallow_le T
    exact (Mon.card_le ..).trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ']
  refine ⟨ratio.trans (Nat.mul_le_mul hT col), col.trans (Nat.le_mul_of_pos_left _ ht), ?_⟩
  have := g.row_nonempty T
  refine (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr ratio)).trans ?_
  rw [Nat.cast_mul, Real.log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne')]
  exact add_le_add hlog le_rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
