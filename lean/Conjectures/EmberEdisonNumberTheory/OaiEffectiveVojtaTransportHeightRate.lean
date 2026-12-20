import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaObstructionProbeParameters.ProbeParameters
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTransportScales

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTransportHeightRate : (∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (q T : ℕ),
    P.σ.gamma * (P.σ.n : ℝ) * q ≤ (T : ℝ) →
    let rate := fun i : Fin P.σ.N =>
      P.σ.zeta * (if i = P.star then (T : ℝ) * P.H
        else Real.exp (-210 * P.X) * ((T : ℝ) * P.H)) / (8 * (P.σ.n : ℝ))
    Real.exp (-P.σ.S) * P.H * q ≤ rate P.star ∧
      ∀ i, Real.exp (-220 * P.X) * P.H * q ≤ rate i) := by
  intro P q T hT rate
  let S := P.σ.S
  let X := P.X
  let n : ℝ := P.σ.n
  have hS : (960 : ℝ) ≤ S := (by norm_num : (960 : ℝ) ≤ 10 ^ 10).trans P.σ.hS
  have hSpos : 0 < S := by linarith only [hS]
  have hSone : 1 ≤ S := by linarith only [hS]
  have hSpow : S ≤ S ^ 300 := le_self_pow₀ hSone (by decide)
  have hsX : S ≤ X := hSpow.trans (Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTransportScales P).2.2.1
  have hX : 0 ≤ X := hSpos.le.trans hsX
  have hH : 0 < P.H := (Real.exp_pos _).trans_le (Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTransportScales P).2.2.2
  have hn : 0 < n := (Real.exp_pos P.K).trans_le P.n_lo
  have h8n : 0 < 8 * n := by positivity
  have hz : 0 ≤ P.σ.zeta := by
    change 0 ≤ 1 / S
    positivity
  have hExp : 8 * S ^ 4 ≤ Real.exp S := by
    have hterm := Real.pow_div_factorial_le_exp S hSpos.le 5
    norm_num [Nat.factorial] at hterm
    have hm := mul_nonneg (show 0 ≤ S ^ 4 by positivity)
      (show 0 ≤ S - 960 by linarith only [hS])
    nlinarith only [hm, hterm]
  have hfactor : Real.exp (-S) ≤ P.σ.zeta * P.σ.gamma / 8 := by
    rw [Real.exp_neg]
    change (Real.exp S)⁻¹ ≤ (1 / S) * (1 / S ^ 3) / 8
    have heq : (1 / S) * (1 / S ^ 3) / 8 = 1 / (8 * S ^ 4) := by
      field_simp [hSpos.ne']
      <;> ring
    rw [heq, ← one_div]
    exact (div_le_div_iff_of_pos_left zero_lt_one (Real.exp_pos S)
      (by positivity : 0 < 8 * S ^ 4)).2 hExp
  have htarget :
      Real.exp (-S) * P.H * q ≤ P.σ.zeta * ((T : ℝ) * P.H) / (8 * n) := by
    calc
      Real.exp (-S) * P.H * q ≤ (P.σ.zeta * P.σ.gamma / 8) * P.H * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hH.le) (Nat.cast_nonneg q)
      _ = P.σ.zeta * ((P.σ.gamma * n * q) * P.H) / (8 * n) := by
        field_simp [hn.ne']
        <;> ring
      _ ≤ P.σ.zeta * ((T : ℝ) * P.H) / (8 * n) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hH.le) hz) h8n.le
  have hstar : Real.exp (-S) * P.H * q ≤ rate P.star := by
    dsimp only [rate]
    rw [if_pos (rfl : P.star = P.star)]
    exact htarget
  refine ⟨hstar, ?_⟩
  · intro i
    by_cases hi : i = P.star
    · rw [hi]
      calc
        Real.exp (-220 * X) * P.H * q ≤ Real.exp (-S) * P.H * q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hsX,hX])) hH.le)
            (Nat.cast_nonneg q)
        _ ≤ rate P.star := hstar
    · simp only [rate, if_neg hi]
      calc
        Real.exp (-220 * X) * P.H * q ≤ (Real.exp (-210 * X) * Real.exp (-S)) * P.H * q := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hsX,hX])) hH.le)
            (Nat.cast_nonneg q)
        _ = Real.exp (-210 * X) * (Real.exp (-S) * P.H * q) := by ring
        _ ≤ Real.exp (-210 * X) * (P.σ.zeta * ((T : ℝ) * P.H) / (8 * n)) :=
          mul_le_mul_of_nonneg_left htarget (Real.exp_pos _).le
        _ = P.σ.zeta * (Real.exp (-210 * X) * ((T : ℝ) * P.H)) / (8 * n) := by ring
