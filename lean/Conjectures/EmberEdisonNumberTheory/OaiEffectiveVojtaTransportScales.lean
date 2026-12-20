import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaObstructionProbeParameters.ProbeParameters

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean
-/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTransportScales : (∀ P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters,
    10 ^ 6 ≤ P.s ∧ (P.s : ℝ) ≤ P.σ.S ∧
    P.σ.S ^ 300 ≤ P.X ∧ Real.exp (10000 * P.X) ≤ P.H) := by
  intro P
  let S := P.σ.S
  let n : ℝ := P.σ.n
  have hS : (20000 : ℝ) ≤ S := (by norm_num : (20000 : ℝ) ≤ 10 ^ 10).trans P.σ.hS
  have hS₀ : 0 ≤ S := by linarith only [hS]
  have hS₁ : 1 ≤ S := by linarith only [hS]
  have h_exp_ge (x : ℝ) : x ≤ Real.exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
  have hSexp : 300 * S ≤ Real.exp S := by
    have hterm := Real.pow_div_factorial_le_exp S hS₀ 2
    norm_num [Nat.factorial] at hterm
    have hmul := mul_nonneg hS₀ (show 0 ≤ S - 600 by linarith only [hS])
    linarith only [hterm, hmul]
  have hSn : S ^ 300 ≤ n := by
    calc
      S ^ 300 ≤ Real.exp S ^ 300 := pow_le_pow_left₀ hS₀ (h_exp_ge S) _
      _ = Real.exp (300 * S) := (by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul S 300).symm)
      _ ≤ Real.exp (Real.exp S) := Real.exp_le_exp.mpr hSexp
      _ ≤ Real.exp (Real.exp (Real.exp S)) := h_exp_ge _
      _ ≤ P.K := P.K_lo
      _ ≤ Real.exp P.K := h_exp_ge _
      _ ≤ n := P.n_lo
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hB₁ : 1 ≤ S ^ 200 := one_le_pow₀ hS₁
  have hB₂ : 20000 * S ^ 200 ≤ n := by
    have h100 : (20000 : ℝ) ≤ S ^ 100 := hS.trans (le_self_pow₀ hS₁ (by decide))
    calc
      20000 * S ^ 200 ≤ S ^ 100 * S ^ 200 := mul_le_mul_of_nonneg_right h100 (by positivity)
      _ = S ^ 300 := (pow_add S 100 200).symm
      _ ≤ n := hSn
  refine ⟨P.s_lo, P.s_hi, ?_, ?_⟩
  · rw [OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X, P.σ.B_eq]
    exact hSn.trans (le_mul_of_one_le_right hn hB₁)
  · rw [OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X, P.σ.B_eq]
    have hheight : 10000 * (n * S ^ 200) ≤ Real.exp n := by
      have hterm := Real.pow_div_factorial_le_exp n hn 2
      norm_num [Nat.factorial] at hterm
      have hmul := mul_le_mul_of_nonneg_left hB₂ hn
      linarith only [hterm, hmul]
    exact (Real.exp_le_exp.mpr hheight).trans P.H_lo
