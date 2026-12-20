import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaCertifiedProbes.CertifiedProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationLabels

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaLabelsToObstruction : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) [DecidableEq g.σ],
    ∃ P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters, P.σ = g.scale ∧ P.s = g.s ∧
      P.K = g.K ∧ P.H = g.height ∧ Nonempty (OAI.NumberTheory.EffectiveVojta.Obstruction.Inputs P)) := by
  intro g _
  obtain ⟨star, prime, z, hinj, hstar, hz⟩ := Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationLabels g
  have haxis : g.R ≤ (g.Q : ℝ) := by
    have hR : 1 ≤ g.R := (show (1 : ℝ) ≤ 10 ^ 10 by norm_num).trans g.R_large
    have hRpow : g.R ≤ g.R ^ (100 : ℕ) := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ hR (show (1 : ℕ) ≤ 100 by decide))
    exact hRpow.trans g.Q_big
  let P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters := {
    σ := g.scale
    s := g.s
    s_lo := g.hs
    s_hi := by
      rw [g.scale_S]
      have hC : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
      exact g.hs'.trans (by simpa only [pow_one] using
        (pow_le_pow_right₀ hC (show 1 ≤ 4 by decide)))
    K := g.K
    K_lo := g.K_lo
    n_lo := g.n_lo
    H := g.height
    H_lo := g.H_lo
    star := star
    prime := prime
    prime_prime := fun i _ => (hz i).1
    prime_distinct := fun _ _ _ _ => hinj.ne
    prime_lo := fun i _ => (hz i).2.2.1
    prime_hi := fun i _ => (hz i).2.2.2.1
  }
  refine ⟨P, rfl, rfl, rfl, rfl, ⟨{ 
    Axis := g.σ
    Q := g.Q
    two_le_Q := ?_
    power_two := ⟨_, rfl⟩
    card_le_Q := ?_
    n_mult := dvd_refl _
    z := z
    small := ?_
    tiny := fun i hi => (hz i).2.2.2.2.2 hi
    sim := ?_
  }⟩⟩
  · have h : (2 : ℝ) ≤ (g.Q : ℝ) :=
      ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans g.R_large).trans haxis
    exact_mod_cast h
  · have h := g.card_le.trans haxis
    exact_mod_cast h
  · intro t
    change |(z star t : ℝ)| ≤ Real.exp (2 * g.height / g.K)
    rw [hstar]
    refine (g.small t).trans ?_
    have hx : (1 : ℝ) ≤ g.H / g.K :=
      (le_div_iff₀ g.K_pos).2 (by simpa only [one_mul] using g.K_H)
    have he : (2 : ℝ) ≤ Real.exp (g.H / g.K) := by
      linarith only [hx, Real.add_one_le_exp (g.H / g.K)]
    calc
      _ ≤ Real.exp (g.H / g.K) * Real.exp (g.H / g.K) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = Real.exp (2 * g.H / g.K) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g.H_le (by norm_num)) g.K_pos.le)
  · intro i _ t
    change (prime i : ℤ) ^ g.s ∣ z i t - z star t
    rw [hstar]
    exact (hz i).2.2.2.2.1 t
