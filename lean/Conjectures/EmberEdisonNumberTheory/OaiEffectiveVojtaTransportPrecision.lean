import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaObstructionProbeParameters.ProbeParameters
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTransportScales

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTransportPrecision : (∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (q T : ℕ),
    Real.exp (P.H ^ 2) ≤ (q : ℝ) →
    P.σ.gamma * (P.σ.n : ℝ) * q ≤ (T : ℝ) →
    (T : ℝ) ≤ 2 * P.σ.gamma * (P.σ.n : ℝ) * q →
    0 < P.prec T ∧ (P.prec T : ℝ) ≤ Real.exp (-9 * P.X) * q) := by
  intro P q T hq hlo hhi
  let S := P.σ.S
  let n : ℝ := P.σ.n
  let X := P.X
  let G := P.σ.gamma
  change G * n * (q : ℝ) ≤ (T : ℝ) at hlo
  change (T : ℝ) ≤ 2 * G * n * (q : ℝ) at hhi
  have hS : (1 : ℝ) ≤ S := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans P.σ.hS
  have hS3 : 1 ≤ S ^ 3 := one_le_pow₀ hS
  have hG : G = 1 / S ^ 3 := rfl
  have hGpos : 0 < G := by rw [hG]; positivity
  have hGle : G ≤ 1 := by
    rw [hG]
    exact (div_le_one (by positivity : 0 < S ^ 3)).2 hS3
  have hXscale : S ^ 300 ≤ X := (Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTransportScales P).2.2.1
  have hX3 : S ^ 3 ≤ X :=
    (pow_le_pow_right₀ hS (by decide : 3 ≤ 300)).trans hXscale
  have hX : 1 ≤ X := hS3.trans hX3
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn₁ : 1 ≤ n := by
    have hK : 0 ≤ P.K := (Real.exp_nonneg _).trans P.K_lo
    exact (Real.one_le_exp hK).trans P.n_lo
  have hnX : n ≤ X := by
    change n ≤ n * P.σ.B
    rw [P.σ.B_eq]
    exact le_mul_of_one_le_right hn (one_le_pow₀ hS)
  have hle_exp (x : ℝ) : x ≤ Real.exp x := by
    linarith only [Real.add_one_le_exp x]
  have hH := (hle_exp (10000 * X)).trans (Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTransportScales P).2.2.2
  have hH2 : 11 * X ≤ P.H ^ 2 := by
    have hHone : 1 ≤ P.H := by linarith only [hH, hX]
    calc
      11 * X ≤ P.H := by linarith only [hH, hX]
      _ ≤ P.H ^ 2 := le_self_pow₀ hHone (by decide)
  have hq' : Real.exp (11 * X) ≤ (q : ℝ) := (Real.exp_le_exp.mpr hH2).trans hq
  have hGmul : 1 ≤ G * Real.exp X := by
    have : G * S ^ 3 = 1 := by
      rw [hG]
      field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hS)]
    rw [← this]
    exact mul_le_mul_of_nonneg_left (hX3.trans (hle_exp X)) hGpos.le
  have hlower : 1 ≤ Real.exp (-10 * X) * (T : ℝ) := by
    calc
      1 ≤ G * Real.exp X := hGmul
      _ = Real.exp (-10 * X) * (G * Real.exp (11 * X)) := by
        have heq : Real.exp (-10 * X) * Real.exp (11 * X) = Real.exp X := by
          rw [← Real.exp_add, show -10 * X + 11 * X = X by ring]
        rw [← heq]
        ring
      _ ≤ Real.exp (-10 * X) * (G * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq' hGpos.le) (Real.exp_pos _).le
      _ ≤ Real.exp (-10 * X) * (G * n * (q : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg q)
        exact le_mul_of_one_le_right hGpos.le hn₁
      _ ≤ Real.exp (-10 * X) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le
  have htwoX : 2 * X ≤ Real.exp X := by
    have hexpprod : Real.exp X = Real.exp (X / 2) * Real.exp (X / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h := Real.add_one_le_exp (X / 2)
    have hpos : 0 ≤ 1 + X / 2 := by linarith only [hX]
    have hsquare := mul_le_mul (by linarith only [h] : 1 + X / 2 ≤ Real.exp (X / 2))
      (by linarith only [h] : 1 + X / 2 ≤ Real.exp (X / 2)) hpos (Real.exp_pos _).le
    nlinarith only [hexpprod, hsquare, sq_nonneg (X / 2 - 1)]
  have hrate : 2 * G * n ≤ Real.exp X := by
    calc
      2 * G * n ≤ 2 * 1 * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGle (by norm_num)) hn
      _ ≤ 2 * X := by linarith only [hnX]
      _ ≤ Real.exp X := htwoX
  refine ⟨?_, ?_⟩
  · by_contra h
    have hzero : P.prec T = 0 := Nat.eq_zero_of_not_pos h
    have hfloor := P.precision_gt_sub_one T
    rw [hzero, Nat.cast_zero, zero_add] at hfloor
    exact (not_lt_of_ge hlower) hfloor
  · calc
      (P.prec T : ℝ) ≤ Real.exp (-10 * X) * (T : ℝ) := P.precision_le T
      _ ≤ Real.exp (-10 * X) * (2 * G * n * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le
      _ ≤ Real.exp (-10 * X) * (Real.exp X * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg q))
          (Real.exp_pos _).le
      _ = Real.exp (-9 * X) * (q : ℝ) := by
        rw [← mul_assoc, ← Real.exp_add, show -10 * X + X = -9 * X by ring]
