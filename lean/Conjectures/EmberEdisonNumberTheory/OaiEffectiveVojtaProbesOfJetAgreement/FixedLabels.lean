import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationLabels
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaCertifiedProbes.CertifiedProbes

/-
SPDX-License-Identifier: Apache-2.0
Adapt the fixed labels and the corresponding obstruction inputs.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
open Real (exp log)
variable (g : JetAgreement)

set_option maxHeartbeats 1800000 in
structure LabelData (I A : Type) (s : ℕ) (size height : ℝ)
    (valid : (A → ℤ) → Prop) (target : A → ℤ) where
  star : I
  prime : I → ℕ
  prime_prime : ∀ i, (prime i).Prime
  prime_inj : Function.Injective prime
  prime_lo : ∀ i, exp (-400 * size) * height ≤ log (prime i)
  prime_hi : ∀ i, log (prime i) ≤ exp (-399 * size) * height
  z : I → A → ℤ
  label : ∀ i, valid (z i)
  at_star : z star = target
  sim : ∀ i t, (prime i : ℤ) ^ s ∣ z i t - target t
  tiny : ∀ i, i ≠ star → ∀ t, |(z i t : ℝ)| ≤ exp (exp (-390 * size) * height)

abbrev Labels (g : JetAgreement) :=
  LabelData (Fin g.scale.N) g.σ g.s g.size g.height g.label g.z₀


set_option maxHeartbeats 1800000 in
theorem fixedLabels : Nonempty g.Labels := by
  obtain ⟨star, prime, z, hinj, hstar, hz⟩ := Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationLabels g
  exact ⟨⟨star, prime, (fun i => (hz i).1), hinj, (fun i => (hz i).2.2.1),
    (fun i => (hz i).2.2.2.1), z, (fun i => (hz i).2.1), hstar,
    (fun i => (hz i).2.2.2.2.1), (fun i => (hz i).2.2.2.2.2)⟩⟩

namespace Labels
variable {g : JetAgreement} (v : g.Labels)

set_option maxHeartbeats 1800000 in
def params : ProbeParameters where
  σ := g.scale
  s := g.s
  s_lo := g.hs
  s_hi := by
    rw [g.scale_S]
    have hC : (1 : ℝ) ≤ g.C := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.hC
    have hCpow : g.C ≤ g.C ^ (4 : ℕ) := by
      simpa only [pow_one] using
        (pow_le_pow_right₀ hC (show (1 : ℕ) ≤ 4 by decide))
    exact g.hs'.trans hCpow
  K := g.K
  K_lo := g.K_lo
  n_lo := g.n_lo
  H := g.height
  H_lo := g.H_lo
  star := v.star
  prime := v.prime
  prime_prime := fun i _ => v.prime_prime i
  prime_distinct := fun _ _ _ _ => v.prime_inj.ne
  prime_lo := fun i _ => v.prime_lo i
  prime_hi := fun i _ => v.prime_hi i

private theorem axis_le (g : JetAgreement) : g.R ≤ (g.Q : ℝ) := by
  have hR : 1 ≤ g.R := (show (1 : ℝ) ≤ 10 ^ 10 by norm_num).trans g.R_large
  have hpow : g.R ≤ g.R ^ (100 : ℕ) := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hR (show (1 : ℕ) ≤ 100 by decide))
  exact hpow.trans g.Q_big

set_option maxHeartbeats 1800000 in
def inputs [DecidableEq g.σ] : Inputs v.params where
  Axis := g.σ
  Q := g.Q
  two_le_Q := by
    have h : (2 : ℝ) ≤ (g.Q : ℝ) :=
      ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans g.R_large).trans (axis_le g)
    exact_mod_cast h
  power_two := ⟨_, rfl⟩
  card_le_Q := by
    have h := g.card_le.trans (axis_le g)
    exact_mod_cast h
  n_mult := dvd_refl _
  z := v.z
  small := by
    intro t
    change |(v.z v.star t : ℝ)| ≤ exp (2 * g.height / g.K)
    rw [v.at_star]
    refine (g.small t).trans ?_
    have hx : (1 : ℝ) ≤ g.H / g.K :=
      (le_div_iff₀ g.K_pos).2 (by simpa only [one_mul] using g.K_H)
    have he : (2 : ℝ) ≤ exp (g.H / g.K) := by
      linarith only [hx, Real.add_one_le_exp (g.H / g.K)]
    calc
      _ ≤ exp (g.H / g.K) * exp (g.H / g.K) :=
        mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = exp (2 * g.H / g.K) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g.H_le (by norm_num)) g.K_pos.le)
  tiny := v.tiny
  sim := by
    intro i _ t
    change _ ∣ _ - v.z v.star t
    rw [v.at_star]
    exact v.sim i t

end Labels
end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
