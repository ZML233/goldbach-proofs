import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure03
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure04
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final09
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.AnalyticCore
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.SignedMain01
import Mathlib.Tactic

/-
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
Released under the MIT License (builds on the Proposition 2.6 reflection,
Kloosterman, and Heath-Brown engine adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.AsymmetricRough
open OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open Conjectures.Goldbach.DswProp26Analytic

set_option maxHeartbeats 4000000 in
section

namespace Conjectures.Goldbach.DswProp26SignedMain

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ## Section 3: Complete Heath–Brown Centered Bound in the Four-Margin Regime -/

/-- **Complete Unconditional Heath–Brown Four-Margin Centered Bound**:
Given `ε₀ > 0` and integer margin parameter `K_hb`, there exists `C > 0` such that whenever `R', c'', H, Δ`
satisfy the four reflection margins with `Δ ≥ 100` and `c'' < K_hb * L`
(`L := Int.toNat (max ((c'' : ℤ) - R') (2 * H + R' - c'')) + Δ / 12`), the centered Möbius congruence sum
saves exponentially: `≤ C * (c'' + 1)^(2 K_hb) * q^(R' + c'' - H + ε₀ * (R' + c'') - Δ / 96)`! -/
theorem heath_brown_centered_bound {ε₀ : ℝ} (hε₀ : 0 < ε₀) (K_hb : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R' c'' H Δ : ℕ}, 0 < H → 100 ≤ Δ →
        3 * H + Δ ≤ R' → 4 * H + Δ ≤ c'' →
        3 * R' + 6 * H + Δ ≤ 4 * c'' → 2 * c'' + Δ ≤ 3 * R' →
        let L := Int.toNat (max ((c'' : ℤ) - R') (2 * (H : ℤ) + R' - c'')) + Δ / 12
        c'' < K_hb * L →
        ∀ {ψ : AddChar F ℂ}, ψ ≠ 1 →
        ∀ {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ} {T₁ h : F[X]},
          (∀ Q ∈ Q_set, Squarefree Q.val) →
          (∀ Q ∈ Q_set, IsCoprime T₁ Q.val) →
          (∀ Q ∈ Q_set, IsCoprime h Q.val) →
          (∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1) →
          ‖∑ Q ∈ Q_set, μ_wt Q *
              ∑ C'' : M F c'', (OddTwin.moebius F C''.val : ℂ) *
                ((∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * C''.val - h then (1 : ℂ) else 0) -
                  ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime C''.val Q.val then 1 else 0))‖ ≤
            C * ((c'' : ℝ) + 1) ^ (2 * K_hb) *
              (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
              (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ)) := by
  let ε₁ : ℝ := ε₀ / (8 * (K_hb : ℝ) + 8)
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨Cdiv0, hCdiv0, hdiv0⟩ := card_monicDivisors_le_rpow (F := F) hε₁_pos
  let Cdiv : ℝ := max 1 Cdiv0
  have hCdiv : 1 ≤ Cdiv := le_max_left _ _
  have hdiv : ∀ f : F[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (f.natDegree : ℝ)) :=
    fun f hf => (hdiv0 f hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Cw, hCw, hweak⟩ := lemma25_weak_reflection_bound (F := F) hε₁_pos
  obtain ⟨Cs, hCs, hstrong⟩ := lemma25_strong_reflection_bound_unconditional (F := F) hε₁_pos
  let Crefl : ℝ := max (2 * Cw) Cs
  have hCrefl : 0 < Crefl := lt_of_lt_of_le hCs (le_max_right _ _)
  let C_tup : ℝ := max (Cdiv ^ 2) (Cdiv ^ (4 * K_hb) * Crefl ^ (1 / 4 : ℝ))
  have hCtup_pos : 0 < C_tup := lt_of_lt_of_le (by positivity : (0 : ℝ) < Cdiv ^ 2) (le_max_left _ _)
  refine ⟨(2 : ℝ) ^ K_hb * C_tup, by positivity, ?_⟩
  intro R' c'' H Δ hH hΔ100 hM1 hM2 hM3 hM4 L hK_hb ψ hψ Q_set μ_wt T₁ h hQsq hQT hQh hμ
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := hq_pos.ne'
  have hHR : H ≤ R' := by omega
  have hL_ge_H : H + Δ / 12 ≤ L := by dsimp only [L]; omega
  have hL_pos : 0 < L := by omega
  have h3L : 3 * L ≤ c'' := by dsimp only [L]; omega
  let z : ℕ := L - 1
  have hz1 : z + 1 = L := by omega
  have hc_lt : c'' < K_hb * (z + 1) := by rwa [hz1]
  -- Apply `heath_brown_bilinear_split` to each `Q ∈ Q_set`.
  let WQ (Q : M F R') (f : F[X]) : ℂ :=
    (∑ J' : M F (R' - H), if Q.val ∣ T₁ * J'.val * f - h then (1 : ℂ) else 0) -
      ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime f Q.val then 1 else 0)
  have hhb :
      (∑ Q ∈ Q_set, μ_wt Q * ∑ C'' : M F c'', (OddTwin.moebius F C''.val : ℂ) * WQ Q C''.val) =
        ∑ j ∈ Finset.Icc 1 K_hb, (-1 : ℂ) ^ (j - 1) * (K_hb.choose j : ℂ) *
          ∑ Q ∈ Q_set, μ_wt Q *
            ∑ a ∈ range (c'' + 1), ∑ A : M F a, ∑ B : M F (c'' - a),
              dirPow (moebiusTrunc (F := F) (R := ℂ) z) j A.val *
                dirPow (monicInd (F := F) (R := ℂ)) (j - 1) B.val * WQ Q (A.val * B.val) := by
    have h1 : ∀ Q ∈ Q_set,
        (∑ C'' : M F c'', (OddTwin.moebius F C''.val : ℂ) * WQ Q C''.val) =
          ∑ j ∈ Finset.Icc 1 K_hb, (-1 : ℂ) ^ (j - 1) * (K_hb.choose j : ℂ) *
            ∑ a ∈ range (c'' + 1), ∑ A : M F a, ∑ B : M F (c'' - a),
              dirPow (moebiusTrunc (F := F) (R := ℂ) z) j A.val *
                dirPow (monicInd (F := F) (R := ℂ)) (j - 1) B.val * WQ Q (A.val * B.val) := fun Q _ =>
      heath_brown_bilinear_split K_hb z c'' hc_lt (WQ Q)
    rw [Finset.sum_congr rfl fun Q hQ => by rw [h1 Q hQ, Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => by ring
  change ‖∑ Q ∈ Q_set, μ_wt Q * ∑ C'' : M F c'', (OddTwin.moebius F C''.val : ℂ) * WQ Q C''.val‖ ≤ _
  rw [hhb]
  -- Bound each `j ∈ Icc 1 K_hb` by `C_tup * (c'' + 1)^(2 K_hb) * q^(ε₀ (R'+c'')) * q^(R'+c''-H-Δ/96)`.
  have hj_bound : ∀ j ∈ Finset.Icc 1 K_hb,
      ‖∑ Q ∈ Q_set, μ_wt Q *
          ∑ a ∈ range (c'' + 1), ∑ A : M F a, ∑ B : M F (c'' - a),
            dirPow (moebiusTrunc (F := F) (R := ℂ) z) j A.val *
              dirPow (monicInd (F := F) (R := ℂ)) (j - 1) B.val * WQ Q (A.val * B.val)‖ ≤
        C_tup * ((c'' : ℝ) + 1) ^ (2 * K_hb) *
          (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjK : j ≤ K_hb := (mem_Icc.mp hj).2
    let m : ℕ := j + (j - 1)
    have hm_le : m ≤ 2 * K_hb := by omega
    let wt : (i : Fin m) → F[X] → ℂ := fun i f =>
      if i.val < j then moebiusTrunc (F := F) (R := ℂ) z f else monicInd (F := F) (R := ℂ) f
    have hwt_bd : ∀ i f, ‖wt i f‖ ≤ 1 := fun i f => by
      dsimp only [wt]
      split_ifs
      · unfold moebiusTrunc
        split_ifs
        · by_cases hsq : Squarefree f
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
        · simp
      · unfold monicInd; split_ifs <;> simp
    have hms_mt : IsMonicSupported (moebiusTrunc (F := F) (R := ℂ) z) := fun f hf => by
      unfold moebiusTrunc; rw [if_neg (fun h => hf h.1)]
    have hms_mi : IsMonicSupported (monicInd (F := F) (R := ℂ)) := fun f hf => by
      unfold monicInd; rw [if_neg hf]
    -- Expand the double `dirPow` sum into a single sum over degree tuples `d : Fin m → Fin (c'' + 1)` summing to `c''`.
    have hexpand : ∀ Q ∈ Q_set,
        (∑ a ∈ range (c'' + 1), ∑ A : M F a, ∑ B : M F (c'' - a),
            dirPow (moebiusTrunc (F := F) (R := ℂ) z) j A.val *
              dirPow (monicInd (F := F) (R := ℂ)) (j - 1) B.val * WQ Q (A.val * B.val)) =
          ∑ d ∈ (Finset.univ : Finset (Fin m → Fin (c'' + 1))).filter (fun d => (∑ i : Fin m, (d i).val) = c''),
            ∑ x : (i : Fin m) → M F (d i).val, (∏ i : Fin m, wt i (x i).val) * WQ Q (∏ i : Fin m, (x i).val) := by
      intro Q _
      -- Expand inner `A` sum and `B` sum using `sum_M_dirPow_mul`.
      have hAB : ∀ a ∈ range (c'' + 1),
          (∑ A : M F a, ∑ B : M F (c'' - a),
              dirPow (moebiusTrunc (F := F) (R := ℂ) z) j A.val *
                dirPow (monicInd (F := F) (R := ℂ)) (j - 1) B.val * WQ Q (A.val * B.val)) =
            ∑ d1 ∈ (Finset.univ : Finset (Fin j → Fin (a + 1))).filter (fun d => (∑ i, (d i).val) = a),
              ∑ d2 ∈ (Finset.univ : Finset (Fin (j - 1) → Fin (c'' - a + 1))).filter (fun d => (∑ i, (d i).val) = c'' - a),
                ∑ x1 : (i : Fin j) → M F (d1 i).val, ∑ x2 : (i : Fin (j - 1)) → M F (d2 i).val,
                  ((∏ i : Fin j, moebiusTrunc (F := F) (R := ℂ) z (x1 i).val) *
                    (∏ i : Fin (j - 1), monicInd (F := F) (R := ℂ) (x2 i).val)) *
                    WQ Q ((∏ i : Fin j, (x1 i).val) * (∏ i : Fin (j - 1), (x2 i).val)) := fun a _ => by
        have h1 : (∑ A : M F a, ∑ B : M F (c'' - a),
              dirPow (moebiusTrunc (F := F) (R := ℂ) z) j A.val *
                dirPow (monicInd (F := F) (R := ℂ)) (j - 1) B.val * WQ Q (A.val * B.val)) =
            ∑ A : M F a, dirPow (moebiusTrunc (F := F) (R := ℂ) z) j A.val *
              (∑ B : M F (c'' - a), dirPow (monicInd (F := F) (R := ℂ)) (j - 1) B.val * WQ Q (A.val * B.val)) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by ring
        rw [h1, sum_M_dirPow_mul (moebiusTrunc (F := F) (R := ℂ) z) j a
          (fun X => ∑ B : M F (c'' - a), dirPow (monicInd (F := F) (R := ℂ)) (j - 1) B.val * WQ Q (X * B.val))]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        have hinner : ∀ x1 : (i : Fin j) → M F (d1 i).val,
            (∏ i : Fin j, moebiusTrunc (F := F) (R := ℂ) z (x1 i).val) *
                (∑ B : M F (c'' - a), dirPow (monicInd (F := F) (R := ℂ)) (j - 1) B.val *
                  WQ Q ((∏ i : Fin j, (x1 i).val) * B.val)) =
              ∑ d2 ∈ (Finset.univ : Finset (Fin (j - 1) → Fin (c'' - a + 1))).filter (fun d => (∑ i, (d i).val) = c'' - a),
                ∑ x2 : (i : Fin (j - 1)) → M F (d2 i).val,
                  ((∏ i : Fin j, moebiusTrunc (F := F) (R := ℂ) z (x1 i).val) *
                    (∏ i : Fin (j - 1), monicInd (F := F) (R := ℂ) (x2 i).val)) *
                    WQ Q ((∏ i : Fin j, (x1 i).val) * (∏ i : Fin (j - 1), (x2 i).val)) := fun x1 => by
          rw [sum_M_dirPow_mul (monicInd (F := F) (R := ℂ)) (j - 1) (c'' - a)
            (fun X => WQ Q ((∏ i : Fin j, (x1 i).val) * X)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun d2 _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x2 _ => by ring
        rw [Finset.sum_congr rfl fun x1 _ => hinner x1, Finset.sum_comm]
      rw [Finset.sum_congr rfl hAB]
      -- Combine `(a, d1, d2)` into a single tuple `d : Fin m → Fin (c'' + 1)` via `Fin.append`!
      have hflat :
          (∑ a ∈ range (c'' + 1),
              ∑ d1 ∈ (Finset.univ : Finset (Fin j → Fin (a + 1))).filter (fun d => (∑ i, (d i).val) = a),
                ∑ d2 ∈ (Finset.univ : Finset (Fin (j - 1) → Fin (c'' - a + 1))).filter (fun d => (∑ i, (d i).val) = c'' - a),
                  ∑ x1 : (i : Fin j) → M F (d1 i).val, ∑ x2 : (i : Fin (j - 1)) → M F (d2 i).val,
                    ((∏ i : Fin j, moebiusTrunc (F := F) (R := ℂ) z (x1 i).val) *
                      (∏ i : Fin (j - 1), monicInd (F := F) (R := ℂ) (x2 i).val)) *
                      WQ Q ((∏ i : Fin j, (x1 i).val) * (∏ i : Fin (j - 1), (x2 i).val))) =
            ∑ p ∈ (range (c'' + 1)).sigma (fun a =>
                ((Finset.univ : Finset (Fin j → Fin (a + 1))).filter (fun d => (∑ i, (d i).val) = a)) ×ˢ
                ((Finset.univ : Finset (Fin (j - 1) → Fin (c'' - a + 1))).filter (fun d => (∑ i, (d i).val) = c'' - a))),
              ∑ x1 : (i : Fin j) → M F (p.2.1 i).val, ∑ x2 : (i : Fin (j - 1)) → M F (p.2.2 i).val,
                ((∏ i : Fin j, moebiusTrunc (F := F) (R := ℂ) z (x1 i).val) *
                  (∏ i : Fin (j - 1), monicInd (F := F) (R := ℂ) (x2 i).val)) *
                  WQ Q ((∏ i : Fin j, (x1 i).val) * (∏ i : Fin (j - 1), (x2 i).val)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => (Finset.sum_product' ..).symm
      rw [hflat]
      refine Finset.sum_bij
        (fun p hp =>
          have ha : p.1 ≤ c'' := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hp).1)
          Fin.append (fun i : Fin j => (⟨(p.2.1 i).val, Nat.lt_of_lt_of_le (p.2.1 i).isLt (by omega)⟩ : Fin (c'' + 1)))
            (fun i : Fin (j - 1) => (⟨(p.2.2 i).val, Nat.lt_of_lt_of_le (p.2.2 i).isLt (by omega)⟩ : Fin (c'' + 1))))
        ?_ ?_ ?_ ?_
      · intro ⟨a, d1, d2⟩ hp
        have ha : a ≤ c'' := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hp).1)
        have h1 : (∑ i : Fin j, (d1 i).val) = a := (mem_filter.mp (mem_product.mp (mem_sigma.mp hp).2).1).2
        have h2 : (∑ i : Fin (j - 1), (d2 i).val) = c'' - a := (mem_filter.mp (mem_product.mp (mem_sigma.mp hp).2).2).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
        rw [h1, h2]; omega
      · intro ⟨a₁, d1₁, d2₁⟩ h₁ ⟨a₂, d1₂, d2₂⟩ h₂ heq
        have hsum1 : (∑ i : Fin j, (d1₁ i).val) = a₁ := (mem_filter.mp (mem_product.mp (mem_sigma.mp h₁).2).1).2
        have hsum2 : (∑ i : Fin j, (d1₂ i).val) = a₂ := (mem_filter.mp (mem_product.mp (mem_sigma.mp h₂).2).1).2
        have hd1_val : ∀ i : Fin j, (d1₁ i).val = (d1₂ i).val := fun i => by
          have := congrArg (fun f : Fin m → Fin (c'' + 1) => (f (Fin.castAdd (j - 1) i)).val) heq
          simpa only [Fin.append_left] using this
        have ha_eq : a₁ = a₂ := by
          rw [← hsum1, ← hsum2]; exact Finset.sum_congr rfl fun i _ => hd1_val i
        subst ha_eq
        refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
        · funext i; exact Fin.ext (hd1_val i)
        · funext i
          have hval : (d2₁ i).val = (d2₂ i).val := by
            have := congrArg (fun f : Fin m → Fin (c'' + 1) => (f (Fin.natAdd j i)).val) heq
            simpa only [Fin.append_right] using this
          exact Fin.ext hval
      · intro d hd
        have hsum : (∑ i : Fin m, (d i).val) = c'' := (mem_filter.mp hd).2
        rw [Fin.sum_univ_add] at hsum
        let a := ∑ i : Fin j, (d (Fin.castAdd (j - 1) i)).val
        have ha : a ≤ c'' := by dsimp only [a]; omega
        have h1lt : ∀ i : Fin j, (d (Fin.castAdd (j - 1) i)).val < a + 1 := fun i => by
          have := Finset.single_le_sum (f := fun i : Fin j => (d (Fin.castAdd (j - 1) i)).val)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
          omega
        have h2lt : ∀ i : Fin (j - 1), (d (Fin.natAdd j i)).val < c'' - a + 1 := fun i => by
          have hle := Finset.single_le_sum (f := fun i : Fin (j - 1) => (d (Fin.natAdd j i)).val)
            (fun _ _ => Nat.zero_le _) (mem_univ i)
          have h2sum : (∑ i : Fin (j - 1), (d (Fin.natAdd j i)).val) = c'' - a := by omega
          omega
        let d1 : Fin j → Fin (a + 1) := fun i => ⟨(d (Fin.castAdd (j - 1) i)).val, h1lt i⟩
        let d2 : Fin (j - 1) → Fin (c'' - a + 1) := fun i => ⟨(d (Fin.natAdd j i)).val, h2lt i⟩
        refine ⟨⟨a, d1, d2⟩, mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, by
            show (∑ i : Fin (j - 1), (d (Fin.natAdd j i)).val) = c'' - a; dsimp only [a]; omega⟩⟩⟩, ?_⟩
        funext i
        refine Fin.addCases ?_ ?_ i
        · intro i1; simp only [Fin.append_left]; exact Fin.ext rfl
        · intro i2; simp only [Fin.append_right]; exact Fin.ext rfl
      · intro ⟨a, d1, d2⟩ hp
        have ha : a ≤ c'' := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp hp).1)
        let d' : Fin m → Fin (c'' + 1) :=
          Fin.append (fun i : Fin j => (⟨(d1 i).val, Nat.lt_of_lt_of_le (d1 i).isLt (by omega)⟩ : Fin (c'' + 1)))
            (fun i : Fin (j - 1) => (⟨(d2 i).val, Nat.lt_of_lt_of_le (d2 i).isLt (by omega)⟩ : Fin (c'' + 1)))
        let fwd (x1 : (i : Fin j) → M F (d1 i).val) (x2 : (i : Fin (j - 1)) → M F (d2 i).val) :
            (i : Fin m) → M F (d' i).val :=
          Fin.addCases (m := j) (n := j - 1) (motive := fun i => M F (d' i).val)
            (fun i => ⟨(x1 i).val, by
              have hEq : (d' (Fin.castAdd (j - 1) i)).val = (d1 i).val := by simp [d', Fin.append_left]
              exact hEq.symm ▸ (x1 i).2⟩)
            (fun i => ⟨(x2 i).val, by
              have hEq : (d' (Fin.natAdd j i)).val = (d2 i).val := by simp [d', Fin.append_right]
              exact hEq.symm ▸ (x2 i).2⟩)
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun x12 _ => fwd x12.1 x12.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro ⟨x1a, x2a⟩ _ ⟨x1b, x2b⟩ _ heq
          refine Prod.ext (by funext i; exact Subtype.ext (by
            have := congrArg (fun f : (k : Fin m) → M F (d' k).val => (f (Fin.castAdd (j - 1) i)).val) heq
            simpa only [fwd, Fin.addCases_left] using this))
            (by funext i; exact Subtype.ext (by
              have := congrArg (fun f : (k : Fin m) → M F (d' k).val => (f (Fin.natAdd j i)).val) heq
              simpa only [fwd, Fin.addCases_right] using this))
        · intro x _
          let x1 : (i : Fin j) → M F (d1 i).val := fun i =>
            ⟨(x (Fin.castAdd (j - 1) i)).val, by
              have hEq : (d' (Fin.castAdd (j - 1) i)).val = (d1 i).val := by simp [d', Fin.append_left]
              exact hEq ▸ (x (Fin.castAdd (j - 1) i)).2⟩
          let x2 : (i : Fin (j - 1)) → M F (d2 i).val := fun i =>
            ⟨(x (Fin.natAdd j i)).val, by
              have hEq : (d' (Fin.natAdd j i)).val = (d2 i).val := by simp [d', Fin.append_right]
              exact hEq ▸ (x (Fin.natAdd j i)).2⟩
          refine ⟨(x1, x2), mem_univ _, ?_⟩
          funext i
          refine Fin.addCases ?_ ?_ i
          · intro i1; simp only [fwd, Fin.addCases_left]; exact Subtype.ext rfl
          · intro i2; simp only [fwd, Fin.addCases_right]; exact Subtype.ext rfl
        · intro ⟨x1, x2⟩ _
          rw [Fin.prod_univ_add, Fin.prod_univ_add]
          congr 1
          · congr 1
            · refine Finset.prod_congr rfl fun i _ => by simp [fwd, wt, Fin.addCases_left, i.isLt]
            · refine Finset.prod_congr rfl fun i _ => by
                have hnot : ¬ j + i.val < j := by omega
                simp [fwd, wt, Fin.addCases_right, hnot]
          · congr 1; congr 1
            · refine Finset.prod_congr rfl fun i _ => by simp [fwd, Fin.addCases_left]
            · refine Finset.prod_congr rfl fun i _ => by simp [fwd, Fin.addCases_right]
    rw [Finset.sum_congr rfl fun Q hQ => by rw [hexpand Q hQ, Finset.mul_sum], Finset.sum_comm]
    refine (norm_sum_le _ _).trans ?_
    let TupSet := (Finset.univ : Finset (Fin m → Fin (c'' + 1))).filter (fun d => (∑ i : Fin m, (d i).val) = c'')
    have hTup_card : (TupSet.card : ℝ) ≤ ((c'' : ℝ) + 1) ^ (2 * K_hb) := by
      have h1 : TupSet.card ≤ (c'' + 1) ^ m := by
        calc
          TupSet.card ≤ Fintype.card (Fin m → Fin (c'' + 1)) := Finset.card_le_univ _
          _ = (c'' + 1) ^ m := by simp
      have h2 : (c'' + 1) ^ m ≤ (c'' + 1) ^ (2 * K_hb) := Nat.pow_le_pow_right (Nat.succ_pos c'') hm_le
      exact_mod_cast h1.trans h2
    -- Bound each single degree tuple `d ∈ TupSet`!
    have hdt_bound : ∀ d ∈ TupSet,
        ‖∑ Q ∈ Q_set, μ_wt Q *
            ∑ x : (i : Fin m) → M F (d i).val, (∏ i : Fin m, wt i (x i).val) * WQ Q (∏ i : Fin m, (x i).val)‖ ≤
          C_tup * (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ)) := by
      intro d hd
      have hsum_d : (∑ i : Fin m, (d i).val) = c'' := (mem_filter.mp hd).2
      -- First check if some `i < j` has `(d i).val > z`: then `wt i (x i) = 0`, so the entire sum is `0`!
      by_cases htrunc : ∃ i : Fin m, i.val < j ∧ z < (d i).val
      · obtain ⟨i, hij, hdz⟩ := htrunc
        have hzero : (∑ Q ∈ Q_set, μ_wt Q *
            ∑ x : (i : Fin m) → M F (d i).val, (∏ k : Fin m, wt k (x k).val) * WQ Q (∏ k : Fin m, (x k).val)) = 0 := by
          refine Finset.sum_eq_zero fun Q _ => ?_
          rw [Finset.sum_eq_zero (fun x _ => ?_), mul_zero]
          have hw0 : wt i (x i).val = 0 := by
            dsimp only [wt]; rw [if_pos hij]; unfold moebiusTrunc
            rw [if_neg (fun h => by have := (x i).2.2; omega)]
          rw [Finset.prod_eq_zero (mem_univ i) hw0, zero_mul]
        rw [hzero, norm_zero]; positivity
      · push_neg at htrunc
        -- Now check Type I (`∃ i₀, c'' - L < (d i₀).val`) vs Type II (`∀ i, (d i).val ≤ c'' - L`)!
        by_cases htypeI : ∃ i₀ : Fin m, c'' - L < (d i₀).val
        · obtain ⟨i₀, hi₀⟩ := htypeI
          have hge_j : ¬ i₀.val < j := fun hlt => by
            have := htrunc i₀ hlt; omega
          have hwt_i₀ : ∀ f : M F (d i₀).val, wt i₀ f.val = 1 := fun f => by
            dsimp only [wt]; rw [if_neg hge_j]; unfold monicInd; rw [if_pos f.2.1]
          have hI := tuple_typeI_bound hH hHR hψ hQsq hQT hQh hμ (fun i => (d i).val) hsum_d wt hwt_bd
            i₀ hwt_i₀ hCdiv hε₁_pos.le hdiv
          refine hI.trans ?_
          have hC1 : Cdiv ^ 2 ≤ C_tup := le_max_left _ _
          have hε_le : 2 * ε₁ * (R' : ℝ) ≤ ε₀ * ((R' + c'' : ℕ) : ℝ) := by
            have h2 : 2 * ε₁ ≤ ε₀ := by
              dsimp only [ε₁]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (K_hb : ℝ) + 8)]
              have : (0 : ℝ) ≤ (K_hb : ℝ) := Nat.cast_nonneg _; nlinarith
            have hR_le : (R' : ℝ) ≤ ((R' + c'' : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right R' c''
            nlinarith
          have hrpow_le : (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)) ≤
              (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq_ge1 hε_le
          have hmain_le : (Fintype.card F : ℝ) ^ (R' + (c'' - (d i₀).val)) *
              (if (d i₀).val < R' then Real.sqrt ((Fintype.card F : ℝ) ^ R')
               else (Fintype.card F : ℝ) ^ ((d i₀).val - R')) ≤
              (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ)) := by
            have hdi_le : (d i₀).val ≤ c'' := by
              calc
                (d i₀).val ≤ ∑ i : Fin m, (d i).val :=
                  Finset.single_le_sum (f := fun i : Fin m => (d i).val) (fun _ _ => Nat.zero_le _) (mem_univ i₀)
                _ = c'' := hsum_d
            split_ifs with hlt
            · -- `k < R'`: compare squares!
              have hL_le : (d i₀).val > c'' - L := hi₀
              have hexp : (((R' + (c'' - (d i₀).val)) * 2 + R' : ℕ) : ℤ) ≤
                  ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ)) * 2 := by
                have hLdef : L = Int.toNat (max ((c'' : ℤ) - R') (2 * (H : ℤ) + R' - c'')) + Δ / 12 := rfl
                omega
              have hsq_le : ((Fintype.card F : ℝ) ^ (R' + (c'' - (d i₀).val)) *
                  Real.sqrt ((Fintype.card F : ℝ) ^ R')) ^ 2 ≤
                  ((Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add,
                  ← zpow_natCast, ← zpow_natCast _ 2, ← zpow_mul]
                exact zpow_le_zpow_right₀ hq_ge1 hexp
              exact le_of_sq_le_sq hsq_le (by positivity)
            · push Not at hlt
              rw [← pow_add, ← zpow_natCast]
              refine zpow_le_zpow_right₀ hq_ge1 ?_
              omega
          rw [mul_assoc (Cdiv ^ 2 * (Fintype.card F : ℝ) ^ (2 * ε₁ * (R' : ℝ)))]
          exact mul_le_mul (mul_le_mul hC1 hrpow_le (by positivity) (by positivity))
            hmain_le (by split_ifs <;> positivity) (by positivity)
        · -- **Type II**: every `(d i).val ≤ c'' - L`! Apply `greedy_fin_partition`!
          push Not at htypeI
          obtain ⟨I, hIa_ge, hIa_le⟩ := greedy_fin_partition (fun i => (d i).val) hsum_d hL_pos h3L htypeI
          let a := ∑ i ∈ I, (d i).val
          have hHa : H ≤ a := by omega
          have hbR : c'' - a < R' := by
            have : (c'' : ℤ) - R' + (Δ / 12 : ℤ) ≤ L := by dsimp only [L]; omega
            omega
          obtain ⟨α, hα_bd, h4⟩ := tuple_typeII_fourth_bound hH hHR hψ hQT hQh hμ
            (fun i => (d i).val) hsum_d wt hwt_bd I hHa hbR hCdiv hε₁_pos.le hdiv
          -- Bound `reflectionKernelAtZero H ψ α` by weak (if `A_* ≤ -Δ/24`) or strong (otherwise)!
          let Bα : ℝ := Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (a : ℝ))
          let Bβ : ℝ := Cdiv ^ m * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * ((c'' - a : ℕ) : ℝ))
          let A_star : ℤ := (a : ℤ) + 4 * (H : ℤ) - (c'' : ℤ)
          have hK_bd :
              reflectionKernelAtZero (R₀ := R') H ψ α ≤
                Bα ^ 4 * Crefl * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) *
                  (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ)) := by
            by_cases hAneg : A_star ≤ -((Δ / 24 : ℕ) : ℤ)
            · -- Use `lemma25_weak_reflection_bound` at `J = 0`!
              have hw := hweak (a := a) (R₀ := R') (H := H) (J := 0) hH hHa (Nat.zero_le _) ψ hψ α
                (by positivity) hα_bd
              rw [reflectionKernel_zero_eq] at hw
              refine hw.trans ?_
              have hC1 : 2 * Cw ≤ Crefl := le_max_left _ _
              have hterm1 : (Fintype.card F : ℝ) ^ (-(0 : ℤ)) ≤
                  (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ)) :=
                zpow_le_zpow_right₀ hq_ge1 (by omega)
              have hterm2 : (Fintype.card F : ℝ) ^ ((R' : ℤ) - 2 * ((a + H : ℕ) : ℤ)) ≤
                  (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ)) := by
                refine zpow_le_zpow_right₀ hq_ge1 ?_
                have : 2 * (H : ℤ) + R' - c'' + (Δ / 12 : ℤ) ≤ L := by dsimp only [L]; omega
                dsimp only [A_star]; omega
              have hsum2 : (Fintype.card F : ℝ) ^ (-(0 : ℤ)) +
                  (Fintype.card F : ℝ) ^ ((R' : ℤ) - 2 * ((a + H : ℕ) : ℤ)) ≤
                  2 * (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ)) := by linarith
              calc
                Bα ^ 4 * Cw * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) * _
                  ≤ Bα ^ 4 * Cw * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) *
                      (2 * (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ))) :=
                    mul_le_mul_of_nonneg_left hsum2 (by positivity)
                _ = Bα ^ 4 * (2 * Cw) * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) *
                      (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ)) := by ring
                _ ≤ Bα ^ 4 * Crefl * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) *
                      (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hC1 (by positivity)) (by positivity)) (by positivity)
            · -- Use `lemma25_strong_reflection_bound_unconditional` with `τ := Int.toNat (A_star + Δ / 24) + 1`!
              let τ : ℕ := Int.toNat (A_star + ((Δ / 24 : ℕ) : ℤ)) + 1
              have hτ0 : 0 < τ := Nat.succ_pos _
              have hτ_eq : (τ : ℤ) = A_star + ((Δ / 24 : ℕ) : ℤ) + 1 := by dsimp only [τ]; omega
              have hL_ge2 : 2 * (H : ℤ) + R' - c'' + (Δ / 12 : ℤ) ≤ L := by dsimp only [L]; omega
              have hτ_min : τ ≤ min a (2 * H) := by
                refine le_min ?_ ?_ <;> omega
              have hBτ : max R' (max (3 * a + H - R') (2 * a)) + τ ≤ 2 * (a + H) := by
                have h1 : R' + τ ≤ 2 * (a + H) := by omega
                have h2 : (3 * a + H - R') + τ ≤ 2 * (a + H) := by omega
                have h3 : 2 * a + τ ≤ 2 * (a + H) := by omega
                omega
              have hs := hstrong (a := a) (R₀ := R') (H := H) (τ := τ) hH hHa hτ0 hτ_min hBτ
                ψ hψ α (by positivity) hα_bd
              refine hs.trans ?_
              have hC2 : Cs ≤ Crefl := le_max_right _ _
              have hpow_le : (Fintype.card F : ℝ) ^ (-(τ : ℤ)) ≤
                  (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ)) :=
                zpow_le_zpow_right₀ hq_ge1 (by omega)
              exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2 (by positivity)) (by positivity))
                hpow_le (by positivity) (by positivity)
          -- Combine `h4` and `hK_bd` and take 4th roots!
          have h4_comb :
              ‖∑ Q ∈ Q_set, μ_wt Q *
                  ∑ x : (i : Fin m) → M F (d i).val, (∏ i : Fin m, wt i (x i).val) * WQ Q (∏ i : Fin m, (x i).val)‖ ^ 4 ≤
                (C_tup * (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
                  (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) ^ 4 := by
            have hC_ge : (Cdiv ^ (2 * m)) ^ 4 * Crefl ≤ C_tup ^ 4 := by
              have h1 : Cdiv ^ (2 * m) ≤ Cdiv ^ (4 * K_hb) := pow_le_pow_right₀ hCdiv (by omega)
              have h2 : Cdiv ^ (4 * K_hb) * Crefl ^ (1 / 4 : ℝ) ≤ C_tup := le_max_right _ _
              have h3 : (Cdiv ^ (4 * K_hb) * Crefl ^ (1 / 4 : ℝ)) ^ 4 = (Cdiv ^ (4 * K_hb)) ^ 4 * Crefl := by
                rw [mul_pow, ← Real.rpow_natCast (Crefl ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hCrefl.le]
                norm_num
              calc
                (Cdiv ^ (2 * m)) ^ 4 * Crefl ≤ (Cdiv ^ (4 * K_hb)) ^ 4 * Crefl :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 4) hCrefl.le
                _ = (Cdiv ^ (4 * K_hb) * Crefl ^ (1 / 4 : ℝ)) ^ 4 := h3.symm
                _ ≤ C_tup ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
            have hBprod : Bβ ^ 4 * Bα ^ 4 =
                (Cdiv ^ (2 * m)) ^ 4 * (Fintype.card F : ℝ) ^ (4 * (m : ℝ) * ε₁ * (c'' : ℝ)) := by
              dsimp only [Bβ, Bα]
              have ha_le_c : a ≤ c'' := by omega
              have hp1 : ((Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * ((c'' - a : ℕ) : ℝ))) ^ 4 =
                  (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * ((c'' - a : ℕ) : ℝ) * (4 : ℝ)) := by
                rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hq_pos.le]; norm_cast
              have hp2 : ((Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (a : ℝ))) ^ 4 =
                  (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (a : ℝ) * (4 : ℝ)) := by
                rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hq_pos.le]; norm_cast
              have hr : (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * ((c'' - a : ℕ) : ℝ) * (4 : ℝ)) *
                  (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (a : ℝ) * (4 : ℝ)) =
                  (Fintype.card F : ℝ) ^ (4 * (m : ℝ) * ε₁ * (c'' : ℝ)) := by
                rw [← Real.rpow_add hq_pos]
                congr 1
                have hcsub : ((c'' - a : ℕ) : ℝ) + (a : ℝ) = (c'' : ℝ) := by exact_mod_cast Nat.sub_add_cancel ha_le_c
                calc
                  (m : ℝ) * ε₁ * ((c'' - a : ℕ) : ℝ) * 4 + (m : ℝ) * ε₁ * (a : ℝ) * 4
                    = 4 * (m : ℝ) * ε₁ * (((c'' - a : ℕ) : ℝ) + (a : ℝ)) := by ring
                  _ = 4 * (m : ℝ) * ε₁ * (c'' : ℝ) := by rw [hcsub]
              rw [mul_pow, mul_pow, hp1, hp2]
              calc
                (Cdiv ^ m) ^ 4 * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * ((c'' - a : ℕ) : ℝ) * 4) *
                    ((Cdiv ^ m) ^ 4 * (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (a : ℝ) * 4))
                  = (Cdiv ^ m * Cdiv ^ m) ^ 4 *
                      ((Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * ((c'' - a : ℕ) : ℝ) * 4) *
                        (Fintype.card F : ℝ) ^ ((m : ℝ) * ε₁ * (a : ℝ) * 4)) := by ring
                _ = (Cdiv ^ (2 * m)) ^ 4 * (Fintype.card F : ℝ) ^ (4 * (m : ℝ) * ε₁ * (c'' : ℝ)) := by
                    rw [← pow_add, ← two_mul, hr]
            have hε_exp : 4 * (m : ℝ) * ε₁ * (c'' : ℝ) + ε₁ * ((a + H : ℕ) : ℝ) ≤
                4 * (ε₀ * ((R' + c'' : ℕ) : ℝ)) := by
              have haH : ((a + H : ℕ) : ℝ) ≤ ((R' + c'' : ℕ) : ℝ) := by exact_mod_cast (show a + H ≤ R' + c'' by omega)
              have hcR : (c'' : ℝ) ≤ ((R' + c'' : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left c'' R'
              have hmR : (m : ℝ) ≤ 2 * (K_hb : ℝ) := by exact_mod_cast hm_le
              have hcoeff : (4 * (m : ℝ) + 1) * ε₁ ≤ 4 * ε₀ := by
                dsimp only [ε₁]
                rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (K_hb : ℝ) + 8)]
                have hK : (0 : ℝ) ≤ (K_hb : ℝ) := Nat.cast_nonneg _
                nlinarith
              have h1 : 4 * (m : ℝ) * ε₁ * (c'' : ℝ) ≤ 4 * (m : ℝ) * ε₁ * ((R' + c'' : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hcR (by positivity)
              have h2 : ε₁ * ((a + H : ℕ) : ℝ) ≤ ε₁ * ((R' + c'' : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left haH (by positivity)
              have h3 : (4 * (m : ℝ) + 1) * ε₁ * ((R' + c'' : ℕ) : ℝ) ≤ 4 * ε₀ * ((R' + c'' : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hcoeff (by positivity)
              linarith
            have hmain_exp : (Fintype.card F : ℝ) ^ (4 * R' + 3 * c'' + a) *
                (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ)) ≤
                ((Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) ^ 4 := by
              rw [← zpow_natCast, ← zpow_add₀ hq_ne, ← zpow_natCast _ 4, ← zpow_mul]
              refine zpow_le_zpow_right₀ hq_ge1 ?_
              dsimp only [A_star]; omega
            calc
              ‖_‖ ^ 4 ≤ Bβ ^ 4 * (Fintype.card F : ℝ) ^ (4 * R' + 3 * c'' + a) *
                    reflectionKernelAtZero (R₀ := R') H ψ α := h4
              _ ≤ Bβ ^ 4 * (Fintype.card F : ℝ) ^ (4 * R' + 3 * c'' + a) *
                    (Bα ^ 4 * Crefl * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) *
                      (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ))) :=
                  mul_le_mul_of_nonneg_left hK_bd (by positivity)
              _ = (Bβ ^ 4 * Bα ^ 4) * Crefl * (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ)) *
                    ((Fintype.card F : ℝ) ^ (4 * R' + 3 * c'' + a) *
                      (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ))) := by ring
              _ = ((Cdiv ^ (2 * m)) ^ 4 * Crefl) *
                    ((Fintype.card F : ℝ) ^ (4 * (m : ℝ) * ε₁ * (c'' : ℝ)) *
                      (Fintype.card F : ℝ) ^ (ε₁ * ((a + H : ℕ) : ℝ))) *
                    ((Fintype.card F : ℝ) ^ (4 * R' + 3 * c'' + a) *
                      (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ))) := by rw [hBprod]; ring
              _ = ((Cdiv ^ (2 * m)) ^ 4 * Crefl) *
                    (Fintype.card F : ℝ) ^ (4 * (m : ℝ) * ε₁ * (c'' : ℝ) + ε₁ * ((a + H : ℕ) : ℝ)) *
                    ((Fintype.card F : ℝ) ^ (4 * R' + 3 * c'' + a) *
                      (Fintype.card F : ℝ) ^ (-A_star - ((Δ / 24 : ℕ) : ℤ))) := by rw [← Real.rpow_add hq_pos]
              _ ≤ C_tup ^ 4 *
                    (Fintype.card F : ℝ) ^ (4 * (ε₀ * ((R' + c'' : ℕ) : ℝ))) *
                    ((Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) ^ 4 :=
                  mul_le_mul (mul_le_mul hC_ge (Real.rpow_le_rpow_of_exponent_le hq_ge1 hε_exp)
                    (by positivity) (by positivity)) hmain_exp (by positivity) (by positivity)
              _ = (C_tup * (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
                    (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) ^ 4 := by
                  have hr4 : ((Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ))) ^ 4 =
                      (Fintype.card F : ℝ) ^ (4 * (ε₀ * ((R' + c'' : ℕ) : ℝ))) := by
                    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hq_pos.le]; congr 1; push_cast; ring
                  rw [mul_pow, mul_pow, hr4]
          exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4_comb
    calc
      ∑ d ∈ TupSet, ‖_‖
        ≤ ∑ _d ∈ TupSet, C_tup * (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ)) :=
          Finset.sum_le_sum hdt_bound
      _ = (TupSet.card : ℝ) * (C_tup * (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) := by simp
      _ ≤ ((c'' : ℝ) + 1) ^ (2 * K_hb) * (C_tup * (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) :=
          mul_le_mul_of_nonneg_right hTup_card (by positivity)
      _ = C_tup * ((c'' : ℝ) + 1) ^ (2 * K_hb) * (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ)) := by ring
  -- Combine over `j ∈ Icc 1 K_hb` using `∑_{j=1}^{K_hb} K_hb.choose j ≤ 2^{K_hb}`!
  refine (norm_sum_le _ _).trans ?_
  have hsum_bin : (∑ j ∈ Finset.Icc 1 K_hb, (K_hb.choose j : ℝ)) ≤ (2 : ℝ) ^ K_hb := by
    have hsub : Finset.Icc 1 K_hb ⊆ Finset.range (K_hb + 1) := fun j hj =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
    have h1 : (∑ j ∈ Finset.Icc 1 K_hb, K_hb.choose j) ≤ ∑ j ∈ Finset.range (K_hb + 1), K_hb.choose j :=
      Finset.sum_le_sum_of_subset hsub
    rw [Nat.sum_range_choose] at h1
    exact_mod_cast h1
  calc
    ∑ j ∈ Finset.Icc 1 K_hb, ‖_‖
      ≤ ∑ j ∈ Finset.Icc 1 K_hb, (K_hb.choose j : ℝ) *
          (C_tup * ((c'' : ℝ) + 1) ^ (2 * K_hb) *
            (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hj_bound j hj) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.Icc 1 K_hb, (K_hb.choose j : ℝ)) *
          (C_tup * ((c'' : ℝ) + 1) ^ (2 * K_hb) *
            (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
            (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) := (Finset.sum_mul ..).symm
    _ ≤ (2 : ℝ) ^ K_hb * (C_tup * ((c'' : ℝ) + 1) ^ (2 * K_hb) *
          (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ))) :=
        mul_le_mul_of_nonneg_right hsum_bin (by positivity)
    _ = (2 : ℝ) ^ K_hb * C_tup * ((c'' : ℝ) + 1) ^ (2 * K_hb) *
          (Fintype.card F : ℝ) ^ (ε₀ * ((R' + c'' : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ / 96 : ℕ) : ℤ)) := by ring

/-! ## Section 4: Full Coprime-to-`D₀` Signed Congruence Bound (Both `H ≤ 0` and `H > 0`) -/

/-- **Complete Signed Sum Bound for a Fixed Sieve Triple `(D₀, D₀', W₀)`**:
Handles BOTH `R' ≤ d_J` (pure zero-frequency Möbius bound) and `d_J < R'` (zero-frequency +
Dirichlet removal of `IsCoprime C' D₀` + smooth tail `s > S_cut` + Heath–Brown four-margin reflection). -/
theorem signed_triple_congr_bound {ε₀ : ℝ} (hε₀ : 0 < ε₀) (K_hb : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R' d_J c' Δ S_cut n_deg : ℕ},
        100 ≤ Δ → 4 * S_cut + 100 ≤ Δ → S_cut ≤ c' →
        R' ≤ n_deg → d_J ≤ n_deg → c' ≤ n_deg →
        (d_J < R' →
          let H := R' - d_J
          3 * H + Δ ≤ R' ∧ 4 * H + Δ ≤ c' ∧
          3 * R' + 6 * H + Δ ≤ 4 * c' ∧ 2 * c' + Δ ≤ 3 * R' ∧
          ∀ s ≤ S_cut,
            let c'' := c' - s
            let Δ' := Δ - 4 * S_cut
            let L := Int.toNat (max ((c'' : ℤ) - R') (2 * (H : ℤ) + R' - c'')) + Δ' / 12
            c'' < K_hb * L) →
        (R' ≤ d_J → Δ ≤ c') →
        ∀ {ψ : AddChar F ℂ}, ψ ≠ 1 →
        ∀ {D₀ T₀ h : F[X]}, D₀.Monic → D₀.natDegree ≤ n_deg →
        ∀ {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ},
          (∀ Q ∈ Q_set, Squarefree Q.val) →
          (∀ Q ∈ Q_set, IsCoprime T₀ Q.val) →
          (∀ Q ∈ Q_set, IsCoprime h Q.val) →
          (∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1) →
          (∀ (J' : M F d_J) (C' : M F c'),
            T₀ * J'.val * C'.val - h ≠ 0 ∧ (T₀ * J'.val * C'.val - h).natDegree ≤ n_deg) →
          ‖∑ Q ∈ Q_set, μ_wt Q *
              ∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
                ∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0‖ ≤
            C * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) *
              (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
  let ε₁ : ℝ := ε₀ / 12
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨Cz, hCz, hzero⟩ := zero_frequency_moebius_sum_bound (F := F) hε₁_pos
  obtain ⟨Csm, hCsm, hsm⟩ := smoothCount_le_rpow (F := F) hε₁_pos
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := card_monicDivisors_le_rpow (F := F) hε₁_pos
  obtain ⟨Chb, hChb, hhb⟩ := heath_brown_centered_bound (F := F) hε₁_pos K_hb
  refine ⟨Cz + Csm * (Cdiv + 1) + Csm * Chb, by positivity, ?_⟩
  intro R' d_J c' Δ S_cut n_deg hΔ hSΔ hSc hRn hdJn hcn hlt_hyp hge_hyp ψ hψ D₀ T₀ h hD₀m hD₀deg
    Q_set μ_wt hQsq hQT hQh hμ hne_deg
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := hq_pos.ne'
  have hc'_le_3n : c' ≤ 3 * n_deg := by omega
  have hR'_le_3n : R' ≤ 3 * n_deg := by omega
  -- Helper: zero-frequency sum bound `‖∑ Q ∈ Q_set, μ_wt Q * ∑_{C' coprime to Q * D₀} μ(C')‖`.
  have hzero_sum :
      ‖∑ Q ∈ Q_set, μ_wt Q *
          ∑ C' ∈ (Finset.univ : Finset (M F c')).filter (fun C' => IsCoprime C'.val (Q.val * D₀)),
            (OddTwin.moebius F C'.val : ℂ)‖ ≤
        Cz * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ R' := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ Q ∈ Q_set, ‖μ_wt Q * _‖
        ≤ ∑ _Q ∈ Q_set, Cz * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          rw [norm_mul]
          have hQD_m : (Q.val * D₀).Monic := Q.2.1.mul hD₀m
          have hzb := hzero hQD_m c'
          have hdeg_le : ((c' + (Q.val * D₀).natDegree : ℕ) : ℝ) ≤ 12 * (n_deg : ℝ) := by
            have hd : (Q.val * D₀).natDegree = R' + D₀.natDegree := by
              rw [Q.2.1.natDegree_mul hD₀m, Q.2.2]
            rw [hd]; exact_mod_cast (show c' + (R' + D₀.natDegree) ≤ 12 * n_deg by omega)
          have hrpow : (Fintype.card F : ℝ) ^ (ε₁ * ((c' + (Q.val * D₀).natDegree : ℕ) : ℝ)) ≤
              (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq_ge1 (by dsimp only [ε₁]; nlinarith)
          exact (mul_le_mul (hμ Q hQ) (hzb.trans (mul_le_mul_of_nonneg_left hrpow hCz.le))
            (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _ = (Q_set.card : ℝ) * (Cz * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ))) := by simp
      _ ≤ (Fintype.card F : ℝ) ^ R' * (Cz * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ Q_set).trans_eq (card_M F R')) (by positivity)
      _ = Cz * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ R' := by ring
  by_cases hlt : d_J < R'
  · -- **Case `d_J < R'` (`H := R' - d_J > 0`)**:
    let H : ℕ := R' - d_J
    have hH : 0 < H := by omega
    have hHR : H ≤ R' := by omega
    have hdJ_eq : R' - H = d_J := by omega
    obtain ⟨hM1, hM2, hM3, hM4, hK_all⟩ := hlt_hyp hlt
    -- Split into `t = 0` term + centered term!
    have hsplit :
        (∑ Q ∈ Q_set, μ_wt Q *
            ∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
              ∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) =
          ((Fintype.card F : ℂ) ^ H)⁻¹ *
            (∑ Q ∈ Q_set, μ_wt Q *
              ∑ C' ∈ (Finset.univ : Finset (M F c')).filter (fun C' => IsCoprime C'.val (Q.val * D₀)),
                (OddTwin.moebius F C'.val : ℂ)) +
          ∑ Q ∈ Q_set, μ_wt Q *
            ∑ C' : M F c', coprimeMoebiusM (F := F) (R := ℂ) D₀ C'.val *
              ((∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) -
                ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime C'.val Q.val then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [mul_left_comm, ← mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C' _ => ?_
      unfold coprimeMoebiusM
      have hcop_mul : IsCoprime C'.val (Q.val * D₀) ↔ IsCoprime C'.val Q.val ∧ IsCoprime C'.val D₀ :=
        IsCoprime.mul_right_iff
      by_cases hCD : IsCoprime C'.val D₀
      · have hCD' : C'.val.Monic ∧ IsCoprime C'.val D₀ := ⟨C'.2.1, hCD⟩
        rw [if_pos hCD, if_pos hCD']
        by_cases hCQ : IsCoprime C'.val Q.val
        · rw [if_pos (hcop_mul.mpr ⟨hCQ, hCD⟩), if_pos hCQ]; ring
        · rw [if_neg (fun h => hCQ (hcop_mul.mp h).1), if_neg hCQ]; ring
      · have hCD' : ¬ (C'.val.Monic ∧ IsCoprime C'.val D₀) := fun h => hCD h.2
        rw [if_neg hCD, if_neg hCD', if_neg (fun h => hCD (hcop_mul.mp h).2)]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    -- Bound part 1 (`t = 0`).
    have hpart1 :
        ‖((Fintype.card F : ℂ) ^ H)⁻¹ *
            ∑ Q ∈ Q_set, μ_wt Q *
              ∑ C' ∈ (Finset.univ : Finset (M F c')).filter (fun C' => IsCoprime C'.val (Q.val * D₀)),
                (OddTwin.moebius F C'.val : ℂ)‖ ≤
          Cz * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
            (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have h1 := mul_le_mul_of_nonneg_left hzero_sum (by positivity : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ H)⁻¹)
      refine h1.trans ?_
      have hpow_le : ((Fintype.card F : ℝ) ^ H)⁻¹ * (Fintype.card F : ℝ) ^ R' ≤
          (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq_ne]
        refine zpow_le_zpow_right₀ hq_ge1 ?_
        omega
      have hn1 : (1 : ℝ) ≤ ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n_deg])
      calc
        ((Fintype.card F : ℝ) ^ H)⁻¹ * (Cz * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ R')
          = Cz * 1 * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (((Fintype.card F : ℝ) ^ H)⁻¹ * (Fintype.card F : ℝ) ^ R') := by ring
        _ ≤ Cz * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 hCz.le) (by positivity))
              hpow_le (by positivity) (by positivity)
    -- Rewrite part 2 using `coprimeMoebiusM_eq_dirConv_smoothInd_moebiusM`!
    let W_cent (Q : M F R') (f : F[X]) : ℂ :=
      (∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * f - h then (1 : ℂ) else 0) -
        ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime f Q.val then 1 else 0)
    have hconv :
        (∑ Q ∈ Q_set, μ_wt Q * ∑ C' : M F c', coprimeMoebiusM (F := F) (R := ℂ) D₀ C'.val * W_cent Q C'.val) =
          ∑ s ∈ range (c' + 1),
            ∑ g ∈ (Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val),
              ∑ Q ∈ Q_set, μ_wt Q *
                ∑ C'' : M F (c' - s), (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val) := by
      have hQ_conv : ∀ Q ∈ Q_set,
          (∑ C' : M F c', coprimeMoebiusM (F := F) (R := ℂ) D₀ C'.val * W_cent Q C'.val) =
            ∑ s ∈ range (c' + 1),
              ∑ g ∈ (Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val),
                ∑ C'' : M F (c' - s), (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val) := fun Q _ => by
        rw [coprimeMoebiusM_eq_dirConv_smoothInd_moebiusM hD₀m.ne_zero,
          sum_M_dirConv_mul c' (smoothInd D₀) (moebiusM (F := F) (R := ℂ)) (W_cent Q)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hsg : isSmooth D₀ g.val
        · rw [if_pos hsg]
          refine Finset.sum_congr rfl fun C'' _ => ?_
          unfold smoothInd moebiusM
          rw [if_pos hsg, if_pos C''.2.1, one_mul]
        · rw [if_neg hsg]
          refine Finset.sum_eq_zero fun C'' _ => ?_
          unfold smoothInd
          rw [if_neg hsg, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun Q hQ => by rw [hQ_conv Q hQ, Finset.mul_sum], Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_congr rfl fun Q _ => Finset.mul_sum .., Finset.sum_comm]
    change ‖_‖ + ‖∑ Q ∈ Q_set, μ_wt Q * ∑ C' : M F c', coprimeMoebiusM (F := F) (R := ℂ) D₀ C'.val * W_cent Q C'.val‖ ≤ _
    rw [hconv]
    -- Split `s ∈ range (c' + 1)` into `s ≤ S_cut` (main) and `S_cut < s` (smooth tail)!
    have hsplit_s : range (c' + 1) = range (S_cut + 1) ∪ Finset.Icc (S_cut + 1) c' := by
      ext s; simp only [mem_range, mem_union, mem_Icc]; omega
    have hdisj_s : Disjoint (range (S_cut + 1)) (Finset.Icc (S_cut + 1) c') := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have := mem_range.mp h1; have := (mem_Icc.mp h2).1; omega
    rw [hsplit_s, Finset.sum_union hdisj_s]
    -- Bound smooth tail (`s ∈ Icc (S_cut + 1) c'`)!
    have htail :
        ‖∑ s ∈ Finset.Icc (S_cut + 1) c',
            ∑ g ∈ (Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val),
              ∑ Q ∈ Q_set, μ_wt Q *
                ∑ C'' : M F (c' - s), (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val)‖ ≤
          Csm * (Cdiv + 1) * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
            (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hs_bd : ∀ s ∈ Finset.Icc (S_cut + 1) c',
          ‖∑ g ∈ (Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val),
              ∑ Q ∈ Q_set, μ_wt Q *
                ∑ C'' : M F (c' - s), (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val)‖ ≤
            Csm * (Cdiv + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (S_cut : ℤ)) := by
        intro s hs
        have hs_gt : S_cut < s := by have := (mem_Icc.mp hs).1; omega
        have hs_le : s ≤ c' := (mem_Icc.mp hs).2
        have hg_bd : ∀ g ∈ (Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val),
            ‖∑ Q ∈ Q_set, μ_wt Q *
                ∑ C'' : M F (c' - s), (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val)‖ ≤
              (Cdiv + 1) * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) *
                (Fintype.card F : ℝ) ^ (d_J + (c' - s)) := by
          intro g _
          -- Split `W_cent` into the positive indicator sum and the `- q^{-H}` sum!
          have hsplitW :
              (∑ Q ∈ Q_set, μ_wt Q *
                  ∑ C'' : M F (c' - s), (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val)) =
                (∑ Q ∈ Q_set, ∑ C'' : M F (c' - s), ∑ J' : M F d_J,
                    if Q.val ∣ T₀ * J'.val * (g.val * C''.val) - h then
                      μ_wt Q * (OddTwin.moebius F C''.val : ℂ) else 0) -
                ((Fintype.card F : ℂ) ^ H)⁻¹ *
                  (∑ Q ∈ Q_set, ∑ C'' : M F (c' - s),
                    if IsCoprime (g.val * C''.val) Q.val then
                      μ_wt Q * (OddTwin.moebius F C''.val : ℂ) else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun Q _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun C'' _ => ?_
            dsimp only [W_cent]
            rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun J' _ => by split_ifs <;> ring
            · split_ifs <;> ring
          rw [hsplitW]
          refine (norm_sub_le _ _).trans ?_
          -- Part A: swap `(C'', J')` outside `Q`, then `Q ∣ T₀ J' (g C'') - h` has `≤ τ(...) ≤ Cdiv * q^{ε₁ n_deg}` choices!
          have hA :
              ‖∑ Q ∈ Q_set, ∑ C'' : M F (c' - s), ∑ J' : M F d_J,
                  if Q.val ∣ T₀ * J'.val * (g.val * C''.val) - h then
                    μ_wt Q * (OddTwin.moebius F C''.val : ℂ) else 0‖ ≤
                Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ (d_J + (c' - s)) := by
            rw [Finset.sum_comm]
            refine (norm_sum_le _ _).trans ?_
            calc
              ∑ C'' : M F (c' - s), ‖∑ Q ∈ Q_set, ∑ J' : M F d_J, _‖
                ≤ ∑ _C'' : M F (c' - s), Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) *
                    (Fintype.card F : ℝ) ^ d_J := by
                  refine Finset.sum_le_sum fun C'' _ => ?_
                  rw [Finset.sum_comm]
                  refine (norm_sum_le _ _).trans ?_
                  calc
                    ∑ J' : M F d_J, ‖∑ Q ∈ Q_set, _‖
                      ≤ ∑ _J' : M F d_J, Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) := by
                        refine Finset.sum_le_sum fun J' _ => ?_
                        let C' : M F c' := ⟨g.val * C''.val, g.2.1.mul C''.2.1, by
                          rw [g.2.1.natDegree_mul C''.2.1, g.2.2, C''.2.2]; omega⟩
                        obtain ⟨hPne, hPdeg⟩ := hne_deg J' C'
                        have hsub_div : (Q_set.filter (fun Q => Q.val ∣ T₀ * J'.val * (g.val * C''.val) - h)).card ≤
                            (monicDivisors (T₀ * J'.val * (g.val * C''.val) - h)).card := by
                          refine Finset.card_le_card_of_injOn Subtype.val (fun Q hQ => ?_)
                            (fun _ _ _ _ h => Subtype.ext h)
                          exact (mem_monicDivisors_iff hPne).mpr ⟨Q.2.1, (mem_filter.mp hQ).2⟩
                        rw [← Finset.sum_filter]
                        refine (norm_sum_le _ _).trans ?_
                        calc
                          ∑ Q ∈ Q_set.filter _, ‖μ_wt Q * (OddTwin.moebius F C''.val : ℂ)‖
                            ≤ ∑ _Q ∈ Q_set.filter _, (1 : ℝ) := Finset.sum_le_sum fun Q hQ => by
                              rw [norm_mul]
                              have hmu : ‖(OddTwin.moebius F C''.val : ℂ)‖ ≤ 1 := by
                                by_cases hsq : Squarefree C''.val
                                · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
                                · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
                              exact (mul_le_mul (hμ Q (mem_filter.mp hQ).1) hmu (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
                          _ = ((Q_set.filter (fun Q => Q.val ∣ T₀ * J'.val * (g.val * C''.val) - h)).card : ℝ) := by simp
                          _ ≤ ((monicDivisors (T₀ * J'.val * (g.val * C''.val) - h)).card : ℝ) := by exact_mod_cast hsub_div
                          _ ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * ((T₀ * J'.val * (g.val * C''.val) - h).natDegree : ℝ)) :=
                              hdiv _ hPne
                          _ ≤ Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) :=
                              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq_ge1
                                (mul_le_mul_of_nonneg_left (by exact_mod_cast hPdeg) hε₁_pos.le)) hCdiv.le
                    _ = (Fintype.card F : ℝ) ^ d_J * (Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ))) := by
                        simp [card_M F d_J]
                    _ = Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ d_J := by ring
              _ = (Fintype.card F : ℝ) ^ (c' - s) * (Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ d_J) := by
                  simp [card_M F (c' - s)]
              _ = Cdiv * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ (d_J + (c' - s)) := by
                  rw [pow_add]; ring
          -- Part B: trivial count `q^{-H} * q^{R'} * q^{c' - s} = q^{d_J + (c' - s)}`.
          have hB :
              ‖((Fintype.card F : ℂ) ^ H)⁻¹ *
                  ∑ Q ∈ Q_set, ∑ C'' : M F (c' - s),
                    if IsCoprime (g.val * C''.val) Q.val then μ_wt Q * (OddTwin.moebius F C''.val : ℂ) else 0‖ ≤
                (Fintype.card F : ℝ) ^ (d_J + (c' - s)) := by
            rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
            have hsum_le :
                ‖∑ Q ∈ Q_set, ∑ C'' : M F (c' - s),
                    if IsCoprime (g.val * C''.val) Q.val then μ_wt Q * (OddTwin.moebius F C''.val : ℂ) else 0‖ ≤
                  (Fintype.card F : ℝ) ^ R' * (Fintype.card F : ℝ) ^ (c' - s) := by
              refine (norm_sum_le _ _).trans ?_
              calc
                ∑ Q ∈ Q_set, ‖∑ C'' : M F (c' - s), _‖
                  ≤ ∑ _Q ∈ Q_set, (Fintype.card F : ℝ) ^ (c' - s) := by
                    refine Finset.sum_le_sum fun Q hQ => (norm_sum_le _ _).trans ?_
                    calc
                      ∑ C'' : M F (c' - s), ‖_‖ ≤ ∑ _C'' : M F (c' - s), (1 : ℝ) := Finset.sum_le_sum fun C'' _ => by
                        split_ifs
                        · rw [norm_mul]
                          have hmu : ‖(OddTwin.moebius F C''.val : ℂ)‖ ≤ 1 := by
                            by_cases hsq : Squarefree C''.val
                            · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
                            · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
                          exact (mul_le_mul (hμ Q hQ) hmu (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
                        · simp
                      _ = (Fintype.card F : ℝ) ^ (c' - s) := by simp [card_M F (c' - s)]
                _ = (Q_set.card : ℝ) * (Fintype.card F : ℝ) ^ (c' - s) := by simp
                _ ≤ (Fintype.card F : ℝ) ^ R' * (Fintype.card F : ℝ) ^ (c' - s) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ Q_set).trans_eq (card_M F R')) (by positivity)
            calc
              ((Fintype.card F : ℝ) ^ H)⁻¹ * _
                ≤ ((Fintype.card F : ℝ) ^ H)⁻¹ * ((Fintype.card F : ℝ) ^ R' * (Fintype.card F : ℝ) ^ (c' - s)) :=
                  mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = (Fintype.card F : ℝ) ^ (d_J + (c' - s)) := by
                  have hR_eq : R' = H + d_J := by omega
                  rw [hR_eq, pow_add, pow_add]; field_simp
          have h1r : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) :=
            Real.one_le_rpow hq_ge1 (by positivity)
          have hB' : (Fintype.card F : ℝ) ^ (d_J + (c' - s)) ≤
              1 * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ (d_J + (c' - s)) := by
            rw [one_mul]; exact le_mul_of_one_le_left (by positivity) h1r
          linarith [add_le_add hA (hB.trans hB')]
        have hsm_s : (((Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val)).card : ℝ) ≤
            Csm * (Fintype.card F : ℝ) ^ (ε₁ * ((s + D₀.natDegree : ℕ) : ℝ)) :=
          hsm D₀ hD₀m.ne_zero s
        have hε_s : ε₁ * ((s + D₀.natDegree : ℕ) : ℝ) + ε₁ * (n_deg : ℝ) ≤ ε₀ * (n_deg : ℝ) := by
          have : ((s + D₀.natDegree : ℕ) : ℝ) ≤ 4 * (n_deg : ℝ) := by exact_mod_cast (show s + D₀.natDegree ≤ 4 * n_deg by omega)
          dsimp only [ε₁]; nlinarith
        have hpow_s : (Fintype.card F : ℝ) ^ (d_J + (c' - s)) ≤
            (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (S_cut : ℤ)) := by
          rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hq_ge1 (by omega)
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ g ∈ _, ‖_‖
            ≤ ∑ _g ∈ _, (Cdiv + 1) * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) *
                (Fintype.card F : ℝ) ^ (d_J + (c' - s)) := Finset.sum_le_sum hg_bd
          _ = (((Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val)).card : ℝ) *
                ((Cdiv + 1) * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ (d_J + (c' - s))) := by simp
          _ ≤ (Csm * (Fintype.card F : ℝ) ^ (ε₁ * ((s + D₀.natDegree : ℕ) : ℝ))) *
                ((Cdiv + 1) * (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ)) *
                  (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (S_cut : ℤ))) :=
              mul_le_mul hsm_s (mul_le_mul_of_nonneg_left hpow_s (by positivity)) (by positivity) (by positivity)
          _ = Csm * (Cdiv + 1) * ((Fintype.card F : ℝ) ^ (ε₁ * ((s + D₀.natDegree : ℕ) : ℝ)) *
                (Fintype.card F : ℝ) ^ (ε₁ * (n_deg : ℝ))) *
                (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (S_cut : ℤ)) := by ring
          _ ≤ Csm * (Cdiv + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
                (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (S_cut : ℤ)) := by
              rw [← Real.rpow_add hq_pos]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hq_ge1 hε_s) (by positivity)) (by positivity)
      have hcard_Icc : ((Finset.Icc (S_cut + 1) c').card : ℝ) ≤ ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) := by
        have h1 : (Finset.Icc (S_cut + 1) c').card ≤ n_deg + 1 := by rw [Nat.card_Icc]; omega
        have h2 : ((Finset.Icc (S_cut + 1) c').card : ℝ) ≤ ((n_deg : ℝ) + 1) ^ 1 := by
          rw [pow_one]; exact_mod_cast h1
        have h3 : ((n_deg : ℝ) + 1) ^ 1 ≤ ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n_deg]) (by omega)
        exact h2.trans h3
      have hpow_min : (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (S_cut : ℤ)) ≤
          (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
        zpow_le_zpow_right₀ hq_ge1 (by omega)
      calc
        ∑ s ∈ Finset.Icc (S_cut + 1) c', ‖_‖
          ≤ ∑ _s ∈ Finset.Icc (S_cut + 1) c',
              Csm * (Cdiv + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
                (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (S_cut : ℤ)) := Finset.sum_le_sum hs_bd
        _ = ((Finset.Icc (S_cut + 1) c').card : ℝ) *
              (Csm * (Cdiv + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
                (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (S_cut : ℤ))) := by simp
        _ ≤ ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) *
              (Csm * (Cdiv + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
                (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) :=
            mul_le_mul hcard_Icc (mul_le_mul_of_nonneg_left hpow_min (by positivity)) (by positivity) (by positivity)
        _ = Csm * (Cdiv + 1) * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by ring
    -- Bound main range (`s ∈ range (S_cut + 1)`) using `heath_brown_centered_bound`!
    have hmain :
        ‖∑ s ∈ range (S_cut + 1),
            ∑ g ∈ (Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val),
              ∑ Q ∈ Q_set, μ_wt Q *
                ∑ C'' : M F (c' - s), (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val)‖ ≤
          Csm * Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
            (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
      refine (norm_sum_le _ _).trans ?_
      have hs_bd : ∀ s ∈ range (S_cut + 1),
          ‖∑ g ∈ (Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val),
              ∑ Q ∈ Q_set, μ_wt Q *
                ∑ C'' : M F (c' - s), (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val)‖ ≤
            Csm * Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
        intro s hs
        have hs_le : s ≤ S_cut := Nat.lt_succ_iff.mp (mem_range.mp hs)
        let c'' := c' - s
        let Δ' := Δ - 4 * S_cut
        have hΔ'100 : 100 ≤ Δ' := by dsimp only [Δ']; omega
        have hM1' : 3 * H + Δ' ≤ R' := by dsimp only [Δ']; omega
        have hM2' : 4 * H + Δ' ≤ c'' := by dsimp only [Δ', c'']; omega
        have hM3' : 3 * R' + 6 * H + Δ' ≤ 4 * c'' := by dsimp only [Δ', c'']; omega
        have hM4' : 2 * c'' + Δ' ≤ 3 * R' := by dsimp only [Δ', c'']; omega
        have hKs := hK_all s hs_le
        have hg_bd : ∀ g ∈ (Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val),
            ‖∑ Q ∈ Q_set, μ_wt Q *
                ∑ C'' : M F c'', (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val)‖ ≤
              Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) *
                (Fintype.card F : ℝ) ^ (ε₁ * ((R' + c'' : ℕ) : ℝ)) *
                (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
          intro g _
          -- Filter `Q_set` to `Q_g := Q_set.filter (fun Q => IsCoprime g.val Q.val)`: terms with `¬ IsCoprime g Q` vanish!
          let Q_g := Q_set.filter (fun Q => IsCoprime g.val Q.val)
          have hfilt_eq :
              (∑ Q ∈ Q_set, μ_wt Q * ∑ C'' : M F c'', (OddTwin.moebius F C''.val : ℂ) * W_cent Q (g.val * C''.val)) =
                ∑ Q ∈ Q_g, μ_wt Q * ∑ C'' : M F c'', (OddTwin.moebius F C''.val : ℂ) *
                  ((∑ J' : M F (R' - H), if Q.val ∣ (T₀ * g.val) * J'.val * C''.val - h then (1 : ℂ) else 0) -
                    ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime C''.val Q.val then 1 else 0)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun Q hQ => ?_
            by_cases hgQ : IsCoprime g.val Q.val
            · rw [if_pos hgQ]
              congr 1
              refine Finset.sum_congr rfl fun C'' _ => ?_
              congr 1
              dsimp only [W_cent]
              congr 1
              · refine Finset.sum_bij (fun J' _ => (⟨J'.val, hdJ_eq.symm ▸ J'.2⟩ : M F (R' - H)))
                  (fun _ _ => mem_univ _)
                  (fun _ _ _ _ heq => Subtype.ext (congrArg (Subtype.val : M F (R' - H) → F[X]) heq))
                  (fun K' _ => ⟨⟨K'.val, hdJ_eq ▸ K'.2⟩, mem_univ _, Subtype.ext rfl⟩)
                  fun J' _ => by
                    rw [show T₀ * J'.val * (g.val * C''.val) = T₀ * g.val * J'.val * C''.val by ring]
              · congr 1
                have hiff : IsCoprime (g.val * C''.val) Q.val ↔ IsCoprime C''.val Q.val :=
                  ⟨fun hc => hc.of_mul_left_right, fun hc => hgQ.mul_left hc⟩
                by_cases hc : IsCoprime (g.val * C''.val) Q.val
                · rw [if_pos hc, if_pos (hiff.mp hc)]
                · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
            · rw [if_neg hgQ]
              rw [Finset.sum_eq_zero (fun C'' _ => ?_), mul_zero]
              have hnc : ¬ IsCoprime (g.val * C''.val) Q.val := fun hc => hgQ hc.of_mul_left_left
              have hW0 : W_cent Q (g.val * C''.val) = 0 := by
                dsimp only [W_cent]
                rw [if_neg hnc, mul_zero, sub_zero]
                refine Finset.sum_eq_zero fun J' _ => if_neg fun hdvd => hgQ ?_
                obtain ⟨u, v, huv⟩ := hQh Q hQ
                obtain ⟨q, hq⟩ := hdvd
                exact ⟨u * (T₀ * J'.val * C''.val), v - u * q, by linear_combination huv + u * hq⟩
              rw [hW0, mul_zero]
          rw [hfilt_eq]
          have hhb_g := hhb hH hΔ'100 hM1' hM2' hM3' hM4' hKs hψ
            (Q_set := Q_g) (μ_wt := μ_wt) (T₁ := T₀ * g.val) (h := h)
            (fun Q hQ => hQsq Q (mem_filter.mp hQ).1)
            (fun Q hQ => (hQT Q (mem_filter.mp hQ).1).mul_left (mem_filter.mp hQ).2)
            (fun Q hQ => hQh Q (mem_filter.mp hQ).1)
            (fun Q hQ => hμ Q (mem_filter.mp hQ).1)
          refine hhb_g.trans ?_
          have hc_le : ((c'' : ℝ) + 1) ^ (2 * K_hb) ≤ ((n_deg : ℝ) + 1) ^ (2 * K_hb) :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show c'' + 1 ≤ n_deg + 1 by dsimp only [c'']; omega)) _
          have hpow_le : (Fintype.card F : ℝ) ^ ((R' + c'' : ℤ) - (H : ℤ) - ((Δ' / 96 : ℕ) : ℤ)) ≤
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
            zpow_le_zpow_right₀ hq_ge1 (by dsimp only [c'', Δ', H]; omega)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hChb.le) (by positivity))
            hpow_le (by positivity) (by positivity)
        have hsm_s : (((Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val)).card : ℝ) ≤
            Csm * (Fintype.card F : ℝ) ^ (ε₁ * ((s + D₀.natDegree : ℕ) : ℝ)) :=
          hsm D₀ hD₀m.ne_zero s
        have hε_s : ε₁ * ((s + D₀.natDegree : ℕ) : ℝ) + ε₁ * ((R' + c'' : ℕ) : ℝ) ≤ ε₀ * (n_deg : ℝ) := by
          have : ((s + D₀.natDegree : ℕ) : ℝ) + ((R' + c'' : ℕ) : ℝ) ≤ 4 * (n_deg : ℝ) := by
            exact_mod_cast (show s + D₀.natDegree + (R' + c'') ≤ 4 * n_deg by dsimp only [c'']; omega)
          dsimp only [ε₁]; nlinarith
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ g ∈ _, ‖_‖
            ≤ ∑ _g ∈ _, Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) *
                (Fintype.card F : ℝ) ^ (ε₁ * ((R' + c'' : ℕ) : ℝ)) *
                (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
              Finset.sum_le_sum hg_bd
          _ = (((Finset.univ : Finset (M F s)).filter (fun g => isSmooth D₀ g.val)).card : ℝ) *
                (Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) *
                  (Fintype.card F : ℝ) ^ (ε₁ * ((R' + c'' : ℕ) : ℝ)) *
                  (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := by simp
          _ ≤ (Csm * (Fintype.card F : ℝ) ^ (ε₁ * ((s + D₀.natDegree : ℕ) : ℝ))) *
                (Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) *
                  (Fintype.card F : ℝ) ^ (ε₁ * ((R' + c'' : ℕ) : ℝ)) *
                  (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) :=
              mul_le_mul_of_nonneg_right hsm_s (by positivity)
          _ = Csm * Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) *
                ((Fintype.card F : ℝ) ^ (ε₁ * ((s + D₀.natDegree : ℕ) : ℝ)) *
                  (Fintype.card F : ℝ) ^ (ε₁ * ((R' + c'' : ℕ) : ℝ))) *
                (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by ring
          _ ≤ Csm * Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
                (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
              rw [← Real.rpow_add hq_pos]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hq_ge1 hε_s) (by positivity)) (by positivity)
      have hcard_r : ((range (S_cut + 1)).card : ℝ) ≤ (n_deg : ℝ) + 1 := by
        rw [Finset.card_range]; exact_mod_cast (show S_cut + 1 ≤ n_deg + 1 by omega)
      calc
        ∑ s ∈ range (S_cut + 1), ‖_‖
          ≤ ∑ _s ∈ range (S_cut + 1), Csm * Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) *
              (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
            Finset.sum_le_sum hs_bd
        _ = ((range (S_cut + 1)).card : ℝ) * (Csm * Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) *
              (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := by simp
        _ ≤ ((n_deg : ℝ) + 1) * (Csm * Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb) *
              (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = Csm * Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
            rw [pow_succ]; ring
    have h2 : ‖(∑ s ∈ range (S_cut + 1), _) + ∑ s ∈ Finset.Icc (S_cut + 1) c', _‖ ≤
        Csm * Chb * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
          (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) +
        Csm * (Cdiv + 1) * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
          (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
      (norm_add_le _ _).trans (add_le_add hmain htail)
    linarith [add_le_add hpart1 h2]
  · -- **Case `R' ≤ d_J` (`H ≤ 0`)**: exact count `q^(d_J - R')` + `hzero_sum`!
    push_neg at hlt
    have hΔc : Δ ≤ c' := hge_hyp hlt
    have hrew :
        (∑ Q ∈ Q_set, μ_wt Q *
            ∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
              ∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) =
          (Fintype.card F : ℂ) ^ (d_J - R') *
            ∑ Q ∈ Q_set, μ_wt Q *
              ∑ C' ∈ (Finset.univ : Finset (M F c')).filter (fun C' => IsCoprime C'.val (Q.val * D₀)),
                (OddTwin.moebius F C'.val : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C' _ => ?_
      have hcop_mul : IsCoprime C'.val (Q.val * D₀) ↔ IsCoprime C'.val Q.val ∧ IsCoprime C'.val D₀ :=
        IsCoprime.mul_right_iff
      by_cases hCD : IsCoprime C'.val D₀
      · rw [if_pos hCD]
        by_cases hCQ : IsCoprime C'.val Q.val
        · rw [if_pos (hcop_mul.mpr ⟨hCQ, hCD⟩), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hTCQ : IsCoprime (T₀ * C'.val) Q.val := (hQT Q hQ).mul_left hCQ
          have heq_f : (Finset.univ : Finset (M F d_J)).filter (fun J' => Q.val ∣ T₀ * J'.val * C'.val - h) =
              (Finset.univ : Finset (M F d_J)).filter (fun J' => Q.val ∣ (T₀ * C'.val) * J'.val - h) := by
            ext J'; simp only [mem_filter, mem_univ, true_and, show T₀ * J'.val * C'.val = T₀ * C'.val * J'.val by ring]
          rw [heq_f, card_M_congr_of_le hlt Q.2 hTCQ]; push_cast; ring
        · rw [if_neg (fun h => hCQ (hcop_mul.mp h).1)]
          have hz : (∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun J' _ => if_neg fun hdvd => hCQ ?_
            obtain ⟨u, v, huv⟩ := hQh Q hQ
            obtain ⟨q, hq⟩ := hdvd
            exact ⟨u * (T₀ * J'.val), v - u * q, by linear_combination huv + u * hq⟩
          rw [hz, mul_zero]
      · rw [if_neg hCD, if_neg (fun h => hCD (hcop_mul.mp h).2), zero_mul]
    rw [hrew, norm_mul, norm_pow, Complex.norm_natCast]
    have h1 := mul_le_mul_of_nonneg_left hzero_sum (by positivity : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (d_J - R'))
    refine h1.trans ?_
    have hpow_le : (Fintype.card F : ℝ) ^ (d_J - R') * (Fintype.card F : ℝ) ^ R' ≤
        (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
      rw [← pow_add, Nat.sub_add_cancel hlt, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hq_ge1 (by omega)
    have hn1 : (1 : ℝ) ≤ ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n_deg])
    have hCz_le : Cz ≤ Cz + Csm * (Cdiv + 1) + Csm * Chb := by linarith [mul_nonneg hCsm.le (add_nonneg hCdiv.le zero_le_one), mul_nonneg hCsm.le hChb.le]
    calc
      (Fintype.card F : ℝ) ^ (d_J - R') * (Cz * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) * (Fintype.card F : ℝ) ^ R')
        = Cz * 1 * (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
            ((Fintype.card F : ℝ) ^ (d_J - R') * (Fintype.card F : ℝ) ^ R') := by ring
      _ ≤ (Cz + Csm * (Cdiv + 1) + Csm * Chb) * ((n_deg : ℝ) + 1) ^ (2 * K_hb + 1) *
            (Fintype.card F : ℝ) ^ (ε₀ * (n_deg : ℝ)) *
            (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hCz_le hn1 zero_le_one (by positivity)) (by positivity))
            hpow_le (by positivity) (by positivity)

end

end Conjectures.Goldbach.DswProp26SignedMain


end
