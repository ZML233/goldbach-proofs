import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeTaylorTranslation.TaylorTranslation
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHelperBounds.ProbeHelperBounds

/-
SPDX-License-Identifier: Apache-2.0
Adapt helper simulation to the archived Taylor translation and row norm bounds.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeCongruences.lean
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

theorem simulate_at_helper : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T q : ℕ) (z : g.σ → ℤ), 0 < T → q.Prime →
  (∀ t, (q : ℤ) ^ g.s ∣ z t - g.z₀ t) →
  Real.log (q : ℝ) ≤ Real.exp (-399 * g.size) * g.height →
  (∀ t, |(z t : ℝ)| ≤ Real.exp (Real.exp (-390 * g.size) * g.height)) →
  let b : ℕ := ⌊Real.exp (-10 * g.size) * T⌋₊
  ∃ M : Matrix (g.Deep T) (g.Col T) ℤ,
    (∀ a r c, |((g.full T z a * M) r c : ℝ)| ≤ Real.exp (Real.exp (-160 * g.size) * T * g.height)) ∧
    (∀ a r c, Int.ModEq ((q : ℤ) ^ b) ((g.full T z a * M) r c) (g.full T g.z₀ a r (g.inc T c)))) := by
  intro g T q z hT hq hcongr hlog hz b
  have hs : 1 ≤ g.size := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.size_large
  have hb : (b : ℝ) ≤ exp (-10 * g.size) * T := Nat.floor_le (by positivity)
  have hρ : exp (-10 * g.size) ≤ g.scale.rho := by
    unfold OAI.NumberTheory.ABC.Scale.rho
    rw [g.scale_S, ← pow_mul, show -10 * g.size = -(10 * g.size) by ring, Real.exp_neg, one_div]
    apply inv_anti₀ (by have := g.C_pos; positivity)
    have hC : 1 ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
    calc
      _ ≤ g.C ^ 100 := pow_le_pow_right₀ hC (by decide)
      _ ≤ g.K := g.K_big
      _ ≤ g.size := g.K_size
      _ ≤ exp (10 * g.size) := by linarith only [hs, Real.add_one_le_exp (10 * g.size)]
  have hroom : g.shallow T + b ≤ g.depth T := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    have ha : (g.shallow T : ℝ) ≤ g.scale.rho * T :=
      Nat.floor_le (mul_nonneg g.rho_pos.le (Nat.cast_nonneg T))
    have hb' := hb.trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg T))
    linarith only [ha, hb']
  have ha (t) : (q : ℤ) ∣ (g.z₀ - z) t := by
    rw [Pi.sub_apply, dvd_sub_comm]
    exact (dvd_pow_self _ (NeZero.ne g.s)).trans (hcongr t)
  obtain ⟨M, hM, hp⟩ := Probe.shift_matrix hroom (Nat.cast_pos.mpr hq.pos) ha
  refine ⟨M, ?_, ?_⟩
  · intro a r c
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
    have hentry (j) : ‖M j c‖ ≤ exp (b * log (q : ℝ)) := by
      rw [Int.norm_eq_abs, Real.exp_nat_mul, Real.exp_log hqp]
      exact_mod_cast hM j c
    rw [← Int.norm_eq_abs, Matrix.mul_apply]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun j _ =>
      (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hentry j) (norm_nonneg _))).trans ?_)
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (g.probe_helper_tiny T hT z hz a r)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hqlog : 0 ≤ log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_le)
    have hm : (b : ℝ) * log (q : ℝ) ≤ exp (-300 * g.size) * T * g.height := by
      calc
        _ ≤ (exp (-10 * g.size) * T) * (exp (-399 * g.size) * g.height) :=
          mul_le_mul hb hlog hqlog (by positivity)
        _ = exp (-409 * g.size) * T * g.height := by
          rw [mul_mul_mul_comm, ← Real.exp_add, show -10 * g.size + -399 * g.size = -409 * g.size by ring]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.exp_monotone (by linarith only [hs]))
            (Nat.cast_nonneg T)) g.height_pos.le
    have hfactor : 2 * exp (-300 * g.size) ≤ exp (-160 * g.size) := by
      have htwo : (2 : ℝ) ≤ exp (140 * g.size) := by
        linarith only [hs, Real.add_one_le_exp (140 * g.size)]
      calc
        _ ≤ exp (140 * g.size) * exp (-300 * g.size) :=
          mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, show 140 * g.size + -300 * g.size = -160 * g.size by ring]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg T)) g.height_pos.le
    linarith only [hm, h]
  · intro a r c
    by_cases h : r.1 = a
    · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_left h]
      refine (hp _ _).trans ?_
      rw [MvPolynomial.translate_translate, sub_add_cancel]
      rfl
    · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_right h, zero_mul,
        Finset.sum_const_zero]
      rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
