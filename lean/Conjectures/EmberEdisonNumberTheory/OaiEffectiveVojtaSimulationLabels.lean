import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHeightBounds.ProbeHeightBounds
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationBudget.SimulationBudget
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationHelperLift.HelperLift
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationPrimes.SimulationPrimes

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationLabels : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement),
    ∃ (star : Fin g.scale.N) (prime : Fin g.scale.N → ℕ) (z : Fin g.scale.N → g.σ → ℤ),
      Function.Injective prime ∧ z star = g.z₀ ∧
      ∀ i, (prime i).Prime ∧ g.label (z i) ∧
        Real.exp (-400 * g.size) * g.height ≤ Real.log (prime i : ℝ) ∧
        Real.log (prime i : ℝ) ≤ Real.exp (-399 * g.size) * g.height ∧
        (∀ t, (prime i : ℤ) ^ g.s ∣ z i t - g.z₀ t) ∧
        (i ≠ star → ∀ t, |(z i t : ℝ)| ≤ Real.exp (Real.exp (-390 * g.size) * g.height))) := by
  classical
  intro g
  let star : Fin g.scale.N := ⟨0, by unfold OAI.NumberTheory.ABC.Scale.N; positivity⟩
  obtain ⟨hL, hcount⟩ := g.simulation_prime_budget
  obtain ⟨f, inj, hf⟩ := OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.helper_primes hL g.e_ne g.e_le hcount
  have hi (i : Fin g.scale.N) : Real.log (f i : ℝ) ≤ Real.exp (-399 * g.size) * g.height := by
    refine (hf i).2.2.2.trans ?_
    have hs : 6 ≤ g.size := (by norm_num : (6 : ℝ) ≤ 10 ^ 10).trans g.size_large
    have hexp : (6 : ℝ) ≤ Real.exp g.size := by
      linarith only [hs, Real.add_one_le_exp g.size]
    calc
      _ = 6 * Real.exp (-400 * g.size) * g.height := by ring
      _ ≤ Real.exp g.size * Real.exp (-400 * g.size) * g.height :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le) g.height_pos.le
      _ = _ := by
        rw [← Real.exp_add, show g.size + -400 * g.size = -399 * g.size by ring]
  choose z hz hdvd htiny using fun i : Fin g.scale.N =>
    g.small_helper_lift (f i) (hf i).1 (hf i).2.1 (hi i)
  let zs := fun i => if i = star then g.z₀ else z i
  refine ⟨star, f, zs, inj, by simp [zs], ?_⟩
  intro i
  refine ⟨(hf i).1, ?_, (hf i).2.2.1, hi i, ?_, ?_⟩
  · by_cases h : i = star
    · simpa only [zs, if_pos h] using g.good
    · simpa only [zs, if_neg h] using hz i
  · intro t
    by_cases h : i = star
    · simp only [zs, if_pos h, sub_self, dvd_zero]
    · simpa only [zs, if_neg h] using hdvd i t
  · intro hi t
    simpa only [zs, if_neg hi] using htiny i t
