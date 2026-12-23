import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge02
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Weighted

/- SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
   Adapted from xiao-qiu-qiu's OddtwinSignedSieveProducts/MeanSieve.lean,
   commit 17e32bd8b4538ac3c0867bbf017eb38c4cfea56f, based on FruitG1.Emp
   and OddtwinFourMarginCell.Emp (Apache 2.0). The gap now scales with
   the distance from one third. -/
namespace PortalMean

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddtwinFourMarginCellProof
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge Conjectures.Goldbach.DswProp26Bridge02

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma box_sieve_tail (q : ℝ) {κ ε : ℝ} {K_sieve : ℕ}
    (hκ_pos : 0 < κ) (hε : 0 < ε)
    (hK_ge_M : Nat.ceil (4 * (32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 *
      (4 * (Nat.factorial 9 : ℝ))) / ε) + 12 ≤ K_sieve)
    (hinv_le_K1 : 1 / Real.sqrt κ ≤ (K_sieve : ℝ) + 1) :
    2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4) ≤ ε / 4 := by
  let C_tail : ℝ := 32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ))
  let M_tail : ℕ := Nat.ceil (4 * C_tail / ε) + 12
  have hκ4 : 1 / κ ^ 4 ≤ ((K_sieve : ℝ) + 1) ^ 8 := by
    have hsq : 1 / κ = (1 / Real.sqrt κ) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt hκ_pos.le]
    have hle : 1 / κ ≤ ((K_sieve : ℝ) + 1) ^ 2 := by
      rw [hsq]; exact pow_le_pow_left₀ (by positivity) hinv_le_K1 2
    calc 1 / κ ^ 4 = (1 / κ) ^ 4 := by rw [div_pow, one_pow]
      _ ≤ (((K_sieve : ℝ) + 1) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
      _ = ((K_sieve : ℝ) + 1) ^ 8 := by rw [← pow_mul]
  have hpow8 := pow_eight_div_four_pow_le K_sieve
  have hM_gt : 4 * C_tail / ε ≤ (M_tail : ℝ) := by
    have h1 : 4 * C_tail / ε ≤ (Nat.ceil (4 * C_tail / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * C_tail / ε) : ℝ) ≤ (M_tail : ℝ) := by
      exact Nat.cast_le.mpr (Nat.le_add_right _ 12)
    exact h1.trans h2
  have hC_div : C_tail / ((K_sieve : ℝ) + 1) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K_sieve : ℝ) + 1)]
    have h1 := (div_le_iff₀ hε).mp hM_gt
    have h2 : (M_tail : ℝ) ≤ (K_sieve : ℝ) + 1 :=
      (Nat.cast_le.mpr hK_ge_M).trans (le_add_of_nonneg_right zero_le_one)
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hε.le]
  calc
    2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4)
      = 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * ((1 / κ ^ 4) / (4 : ℝ) ^ K_sieve) := by ring
    _ ≤ 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (((K_sieve : ℝ) + 1) ^ 8 / (4 : ℝ) ^ K_sieve) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hκ4 (by positivity)) (by positivity)
    _ ≤ 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * ((4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hpow8 (by positivity)
    _ ≤ C_tail / ((K_sieve : ℝ) + 1) := by
        dsimp only [C_tail]
        have hpos : (0 : ℝ) ≤ Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1) := by positivity
        have h8 : 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ) / ((K_sieve : ℝ) + 1)) =
            8 * (Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1)) := by ring
        have h32 : 32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1) =
            32 * (Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1)) := by ring
        rw [h8, h32]
        exact mul_le_mul_of_nonneg_right (by norm_num) hpos
    _ ≤ ε / 4 := hC_div

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma box_density_scale {n y : ℕ} {ε q τ ρ : ℝ}
    (hε : 0 < ε) (hq_pos : 0 < q) (hτ : 0 ≤ τ) (hn_posR : (0 : ℝ) < n)
    (hyn : (y : ℝ) + 1 ≤ (n : ℝ) + 1)
    (hdens_lb : τ / ((y : ℝ) + 1) ^ 3 ≤ ρ) :
    (ε / 4 * τ) * q ^ n / ((n : ℝ) + 1) ^ 5 ≤
      (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * ρ / (n : ℝ) ^ 2 := by
  have h1 : τ / ((n : ℝ) + 1) ^ 5 ≤
      ((y : ℝ) + 1) ^ 2 * ρ / (n : ℝ) ^ 2 := by
    have hfrac : τ / (((y : ℝ) + 1) * (n : ℝ) ^ 2) ≤
        ((y : ℝ) + 1) ^ 2 * ρ / (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hdens_lb (by positivity : (0 : ℝ) ≤ ((y : ℝ) + 1) ^ 2)
      have hdiv_n := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      refine le_trans ?_ hdiv_n
      have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hy1]
      exact le_refl _
    refine le_trans ?_ hfrac
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    have hn2_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hn_posR.le hn_le 2
    have h13 : ((y : ℝ) + 1) * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
      calc ((y : ℝ) + 1) * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 :=
            mul_le_mul hyn hn2_le (by positivity) (by positivity)
        _ = ((n : ℝ) + 1) ^ 3 := by rw [pow_succ' _ 2]
    have h35 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 5 :=
      pow_le_pow_right₀ (le_add_of_nonneg_left hn_posR.le) (by decide)
    exact h13.trans h35
  calc
    (ε / 4 * τ) * q ^ n / ((n : ℝ) + 1) ^ 5 =
        ((ε / 4) * q ^ n) * (τ / ((n : ℝ) + 1) ^ 5) := by
          rw [← mul_div_assoc, mul_right_comm (ε / 4) τ]
    _ ≤ ((ε / 4) * q ^ n) * (((y : ℝ) + 1) ^ 2 * ρ / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * ρ / (n : ℝ) ^ 2 := by
        rw [← mul_div_assoc, ← mul_assoc]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma box_degree_bound {q γ κ ρ : ℝ} {n y K_sieve D_max : ℕ}
    (hγ : γ = ρ / 10000) (hγ_pos : 0 < γ) (hγ1 : γ ≤ 1 / 2000)
    (hκ_pos : 0 < κ) (hκ_γ : κ < (γ / 20) ^ 2)
    (hK_le_inv : (K_sieve : ℝ) ≤ 1 / Real.sqrt κ)
    (hρn_ge : 40000 * (q + 10) ≤ ρ * (n : ℝ))
    (hy_le : (y : ℝ) ≤ κ * (n : ℝ))
    (hcast : (D_max : ℝ) = q + (4 * (K_sieve : ℝ) + 6) * (y : ℝ)) :
    (D_max : ℝ) ≤ (ρ / 20000) * (n : ℝ) := by
  have hsqrtκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hsqrtκ_lt_γ : Real.sqrt κ < γ / 20 := by rw [Real.sqrt_lt' (by positivity)]; exact hκ_γ
  have hDmax_real : (D_max : ℝ) ≤ (γ / 2) * (n : ℝ) := by
    have hq_le : q ≤ (γ / 4) * (n : ℝ) := by
      apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 40000)
      calc
        40000 * q ≤ 40000 * (q + 10) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (by norm_num)
        _ ≤ ρ * (n : ℝ) := hρn_ge
        _ = 40000 * ((γ / 4) * (n : ℝ)) := by rw [hγ]; ring
    have hKy_le : (4 * (K_sieve : ℝ) + 6) * (y : ℝ) ≤ (γ / 4) * (n : ℝ) := by
      have hK_mul_κ : (K_sieve : ℝ) * κ ≤ Real.sqrt κ := by
        have h1 := mul_le_mul_of_nonneg_right hK_le_inv hκ_pos.le
        have h2 : 1 / Real.sqrt κ * κ = Real.sqrt κ := by
          rw [one_div, inv_mul_eq_div, div_eq_iff hsqrtκ_pos.ne', Real.mul_self_sqrt hκ_pos.le]
        exact h1.trans_eq h2
      have h1 : (4 * (K_sieve : ℝ) + 6) * (y : ℝ) ≤ (4 * (K_sieve : ℝ) + 6) * (κ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hy_le (by positivity)
      have h6κ : 6 * κ ≤ γ / 40 := by
        have hsq : (γ / 20) * (γ / 20) ≤ (1 / 40000 : ℝ) * (γ / 20) :=
          mul_le_mul_of_nonneg_right (by linarith only [hγ1]) (by positivity)
        have hsq2 : (γ / 20) ^ 2 ≤ γ / 800000 := by rw [pow_two]; linarith only [hsq]
        linarith only [hκ_γ, hsq2, hγ_pos]
      have hcoef : (4 * (K_sieve : ℝ) + 6) * κ ≤ γ / 4 := by
        have heq : (4 * (K_sieve : ℝ) + 6) * κ = 4 * ((K_sieve : ℝ) * κ) + 6 * κ := by ring
        linarith only [heq, hK_mul_κ, hsqrtκ_lt_γ, h6κ, hγ_pos]
      exact h1.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n))
    linarith only [hcast, hq_le, hKy_le]
  rw [hγ] at hDmax_real
  linarith only [hDmax_real]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma box_event_error {K : Type} [Field K] [Fintype K]
    (w : K[X] → ℂ) (hw : ∀ A, ‖w A‖ ≤ 1)
    (h : K[X]) (R₀ d₂ c₀ y K_sieve : ℕ) :
    let S_good : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
        w A₀.val * (OddTwin.moebius K C.val : ℂ) else 0
    let S_upper : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h then
        (w A₀.val * (OddTwin.moebius K C.val : ℂ)) *
          (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ) else 0
    ‖S_good - S_upper‖ ≤
        ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h then
            eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C)
          else 0 := by
  intro S_good S_upper
  have hdiff_eq : S_good - S_upper =
      ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if A₀.val ∣ J.val * C.val - h then
          (w A₀.val * (OddTwin.moebius K C.val : ℂ)) *
            ((eventAvoidInd (F := K) y (badAt h) (J, C) - eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℝ) : ℂ)
        else 0 := by
    dsimp only [S_good, S_upper]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A₀ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases hA : A₀.val ∣ J.val * C.val - h
    · unfold eventAvoidInd
      by_cases hno : ∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P
      · rw [ite_eq_left ⟨hA, hno⟩, ite_eq_left hA, ite_eq_left hA, ite_eq_left hno, Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one]
      · rw [ite_eq_right (fun hc => hno hc.2), ite_eq_left hA, ite_eq_left hA, ite_eq_right hno, Complex.ofReal_sub, Complex.ofReal_zero, mul_sub, mul_zero]
    · rw [ite_eq_right (fun hc => hA hc.1), ite_eq_right hA, ite_eq_right hA, sub_zero]
  rw [hdiff_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => ?_)))
  by_cases hA : A₀.val ∣ J.val * C.val - h
  · rw [ite_eq_left hA, ite_eq_left hA, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmu (P : K[X]) : ‖(OddTwin.moebius K P : ℂ)‖ ≤ 1 := by
      by_cases hsq : Squarefree P
      · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
      · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
    have hmuA := hw A₀.val
    have hmuC := hmu C.val
    have hnn : 0 ≤ eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C) :=
      (eventUpperInd_bounds (F := K) y K_sieve (badAt h) (J, C)).1
    have habs : |eventAvoidInd (F := K) y (badAt h) (J, C) - eventUpperInd (F := K) y K_sieve (badAt h) (J, C)| =
        eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C) := by
      rw [abs_sub_comm, abs_of_nonneg hnn]
    rw [habs]
    have hmu1 : ‖w A₀.val‖ * ‖(OddTwin.moebius K C.val : ℂ)‖ ≤ 1 :=
      (mul_le_mul hmuA hmuC (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    exact (mul_le_mul_of_nonneg_right hmu1 hnn).trans_eq (one_mul _)
  · rw [ite_eq_right hA, ite_eq_right hA, norm_zero]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma box_rpow_shift {q : ℝ} (hq_pos : 0 < q) (n : ℕ) (x : ℝ) :
    q ^ n * (q * q ^ x) = q ^ ((n : ℝ) + (1 + x)) := by
  rw [Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_add hq_pos, Real.rpow_one]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma box_decay_product {z t C u v w q Q η : ℝ}
    (hz : 0 < z) (hQ : 0 ≤ Q) (huv : 0 ≤ u * v)
    (ht : t ≤ 4 * z) (hpow : u * v ≤ Q * (q * w))
    (hdecay : 4 * C ^ 2 * q * z ^ 8 * w ≤ η) :
    z ^ 2 * (t * C ^ 2 * u * v) ≤ η * Q / z ^ 5 := by
  rw [le_div_iff₀ (pow_pos hz 5)]
  calc
    z ^ 2 * (t * C ^ 2 * u * v) * z ^ 5 =
        z ^ 7 * C ^ 2 * t * (u * v) := by
          rw [show z ^ 7 = z ^ 2 * z ^ 5 from pow_add z 2 5]
          ac_rfl
    _ ≤ z ^ 7 * C ^ 2 * (4 * z) * (Q * (q * w)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hpow huv (by positivity)
    _ = (4 * C ^ 2 * q * z ^ 8 * w) * Q := by
        rw [show z ^ 8 = z ^ 7 * z from pow_succ z 7]
        ac_rfl
    _ ≤ η * Q := mul_le_mul_of_nonneg_right hdecay hQ

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma box_squareful_term {n y : ℕ} {κ q ε₁ Cdiv η : ℝ}
    (hq_ge1 : 1 ≤ q) (hn_posR : (0 : ℝ) < n)
    (_hκ : 0 < κ) (hy_ge : κ * (n : ℝ) - 1 < (y : ℝ)) (hy_le_n : y ≤ n)
    (hε : ε₁ ≤ κ / 8)
    (hdecay : 4 * Cdiv ^ 2 * q * ((n : ℝ) + 1) ^ 8 * q ^ (-((κ / 2) * (n : ℝ))) ≤ η) :
    ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y)) ≤
      η * q ^ n / ((n : ℝ) + 1) ^ 5 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  have hpow : q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) ≤ q ^ n * (q * q ^ (-((κ / 2) * (n : ℝ)))) := by
    have h1 : q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) = q ^ (2 * ε₁ * (n : ℝ) + ((n - y : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast q (n - y), ← Real.rpow_add hq_pos]
    rw [h1, box_rpow_shift hq_pos]
    refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
    rw [Nat.cast_sub hy_le_n]
    have hε1 : ε₁ * (n : ℝ) ≤ (κ / 8) * (n : ℝ) := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)
    linarith only [hε1, hy_ge, mul_nonneg _hκ.le hn_posR.le]
  have hn4 : (n : ℝ) + 4 ≤ 4 * ((n : ℝ) + 1) := by linarith only [hn_posR]
  exact box_decay_product (by positivity) (by positivity) (by positivity) hn4 hpow hdecay

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma box_sieve_term {n y K_sieve : ℕ} {q ρ ε κ : ℝ}
    (hq_pos : 0 < q) (hdens_nn : 0 ≤ ρ) (hn_pos : 0 < n)
    (hκ_pos : 0 < κ) (hy_ge : κ * (n : ℝ) - 1 < (y : ℝ))
    (h4K_tail : 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4) ≤ ε / 4) :
    ((n : ℝ) + 1) ^ 2 *
      (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * ρ / ((y : ℝ) + 1) ^ 2) ≤
    (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * ρ / (n : ℝ) ^ 2 := by
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hratio : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4 ≤ 4 / κ ^ 4 := by
    have hnum : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 4 := by
      have : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith only [show (1 : ℝ) ≤ n by exact_mod_cast hn_pos]
      have : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      exact (mul_le_mul_of_nonneg_right this (sq_nonneg (n : ℝ))).trans_eq (by ring)
    have hden : (κ * (n : ℝ)) ^ 4 ≤ ((y : ℝ) + 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hy_ge]) 4
    calc
      ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4
        ≤ (4 * (n : ℝ) ^ 4) / (κ * (n : ℝ)) ^ 4 := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 4 / κ ^ 4 := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_posR.ne'
        rw [mul_pow]; field_simp [hn_ne]
  rw [le_div_iff₀ (pow_pos hn_posR 2)]
  calc
    ((n : ℝ) + 1) ^ 2 *
        (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * ρ / ((y : ℝ) + 1) ^ 2) *
        (n : ℝ) ^ 2
      = (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
          (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4)) *
          (q ^ n * ((y : ℝ) + 1) ^ 2 * ρ) := by
        have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hy1]
    _ ≤ (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4)) *
          (q ^ n * ((y : ℝ) + 1) ^ 2 * ρ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
    _ ≤ (ε / 4) * (q ^ n * ((y : ℝ) + 1) ^ 2 * ρ) :=
        mul_le_mul_of_nonneg_right h4K_tail (by positivity)
    _ = (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * ρ := by simp only [mul_assoc]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma box_four_terms {a b c d m Q x y z ε : ℝ}
    (ha : m * a ≤ ε / 4 * Q * x * y / z)
    (hb : m * b ≤ ε / 4 * Q * x * y / z)
    (hc : m * c ≤ ε / 4 * Q * x * y / z)
    (hd : m * d ≤ ε / 4 * Q * x * y / z) :
    m * (a + b + c + d) ≤ ε * Q * x * y / z := by
  rw [mul_add, mul_add, mul_add]
  exact (add_le_add (add_le_add (add_le_add ha hb) hc) hd).trans_eq (by ring)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma gap_term {n y D_max gap : ℕ} {q ε₁ Cdiv η ρ : ℝ}
    (hq_ge1 : 1 ≤ q) (hyn : (y : ℝ) + 1 ≤ (n : ℝ) + 1)
    (hD : (D_max : ℝ) ≤ ρ / 4000 * (n : ℝ))
    (hgap_ge : ρ / 400 * (n : ℝ) - 1 < (gap : ℝ)) (hε : ε₁ ≤ ρ / 4000)
    (hdecay : 4 * Cdiv ^ 2 * q * ((n : ℝ) + 1) ^ 8 * q ^ (-((ρ / 800 : ℝ) * (n : ℝ))) ≤ η) :
    ((n : ℝ) + 1) ^ 2 *
      (4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) ≤
      η * q ^ n / ((n : ℝ) + 1) ^ 5 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  have hpow : q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) ≤
      q ^ n * (q * q ^ (-((ρ / 800 : ℝ) * (n : ℝ)))) := by
    have h1 : q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) =
        q ^ (2 * ε₁ * (n : ℝ) + (((n + 3 * D_max : ℤ) - (gap : ℤ) : ℤ) : ℝ)) := by
      rw [← Real.rpow_intCast q ((n + 3 * D_max : ℤ) - (gap : ℤ)), ← Real.rpow_add hq_pos]
    rw [h1, box_rpow_shift hq_pos]
    refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
    have hε1 : ε₁ * (n : ℝ) ≤ (ρ / 4000 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)
    push_cast; linarith only [hε1, hD, hgap_ge]
  have ht := mul_le_mul_of_nonneg_left hyn (by norm_num : (0 : ℝ) ≤ 4)
  exact box_decay_product (by positivity) (by positivity) (by positivity) ht hpow hdecay

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
lemma signed_term {n B D_max S_cut : ℕ} {ρ θ q ε₀ Csig η : ℝ}
    (hq_ge1 : 1 ≤ q) (hCsig : 0 < Csig) (hε₀ : ε₀ = ρ / 1600)
    (hDmax : (D_max : ℝ) ≤ (ρ / 20000) * (n : ℝ))
    (hS_ge : (ρ / 16) * (n : ℝ) - 1 < (S_cut : ℝ))
    (hSθ : (S_cut : ℝ) ≤ θ * (n : ℝ))
    (hdecay : 2 * Csig * q * ((n : ℝ) + 1) ^ (B + 7) * q ^ (-((ρ / 32) * (n : ℝ))) ≤ η) :
    ((n : ℝ) + 1) ^ 2 *
      (Csig * ((n : ℝ) + 1) ^ B * q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) *
        (q ^ (-θ * (n : ℝ)) + q ^ (-(S_cut : ℝ)))) ≤
      η * q ^ n / ((n : ℝ) + 1) ^ 5 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  have hshort : q ^ (-θ * (n : ℝ)) ≤ q ^ (-(S_cut : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq_ge1 (by rw [neg_mul]; exact neg_le_neg hSθ)
  have hsum : q ^ (-θ * (n : ℝ)) + q ^ (-(S_cut : ℝ)) ≤ 2 * q ^ (-(S_cut : ℝ)) := by
    rw [two_mul]
    exact add_le_add hshort le_rfl
  -- The floor in the cutoff costs one power of q.
  have hpow : q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) * q ^ (-(S_cut : ℝ)) ≤
      q ^ n * (q * q ^ (-((ρ / 32) * (n : ℝ)))) := by
    rw [← Real.rpow_natCast q (n + 3 * D_max), ← Real.rpow_add hq_pos,
      ← Real.rpow_add hq_pos, box_rpow_shift hq_pos]
    refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hε₀]
    linarith only [hDmax, hS_ge, Nat.cast_nonneg (α := ℝ) D_max]
  rw [le_div_iff₀ (by positivity : 0 < ((n : ℝ) + 1) ^ 5)]
  calc
    ((n : ℝ) + 1) ^ 2 *
        (Csig * ((n : ℝ) + 1) ^ B * q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) *
          (q ^ (-θ * (n : ℝ)) + q ^ (-(S_cut : ℝ)))) * ((n : ℝ) + 1) ^ 5
      ≤ ((n : ℝ) + 1) ^ 2 *
        (Csig * ((n : ℝ) + 1) ^ B * q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) *
          (2 * q ^ (-(S_cut : ℝ)))) * ((n : ℝ) + 1) ^ 5 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)) (by positivity)
    _ = 2 * Csig * ((n : ℝ) + 1) ^ (B + 7) *
          (q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) * q ^ (-(S_cut : ℝ))) := by
      rw [show B + 7 = 2 + B + 5 by omega, pow_add _ (2 + B) 5, pow_add _ 2 B]
      ac_rfl
    _ ≤ 2 * Csig * ((n : ℝ) + 1) ^ (B + 7) * (q ^ n * (q * q ^ (-((ρ / 32) * (n : ℝ))))) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 * Csig * q * ((n : ℝ) + 1) ^ (B + 7) * q ^ (-((ρ / 32) * (n : ℝ)))) * q ^ n := by
      ac_rfl
    _ ≤ η * q ^ n := mul_le_mul_of_nonneg_right hdecay (by positivity)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8400 in
theorem gaps {n y q₀ i j D : ℕ} {κ ρ : ℝ}
    (hn_q : 40000 * (q₀ + 10) ≤ n) (hn : (0:ℝ)<n)
    (hk : κ < 1/1000) (hy : (y:ℝ) ≤ κ*n)
    (hr : 0<ρ) (hr' : ρ ≤ 1) (hD : (D:ℝ) ≤ ρ/20000*n)
    (hi : i ≤ n) (hj : j ≤ n)
    (hi₀ : (1/3+ρ)*(n:ℝ) ≤ i) (hi₁ : (i:ℝ) ≤ 19/40*n)
    (hj₀ : 1/3*(n:ℝ) ≤ j) (hj₁ : (j:ℝ) ≤ 19/40*n) :
    let gap := ⌊ρ/400*(n:ℝ)⌋₊
    q₀+46*y ≤ n-i ∧ D ≤ i ∧ D ≤ j ∧ D ≤ n-j ∧
      gap ≤ n-j ∧ gap ≤ j ∧ (n-i)+gap ≤ n ∧ (n-i)+D ≤ 2*(n-(n-i)-gap) := by
  intro gap
  have hq : (40000:ℝ)*q₀ ≤ n := by
    exact_mod_cast (Nat.mul_le_mul_left 40000 (Nat.le_add_right q₀ 10)).trans hn_q
  have hy' := hy.trans (mul_le_mul_of_nonneg_right hk.le hn.le)
  have hg : (gap:ℝ) ≤ ρ/400*n := Nat.floor_le (by positivity)
  have h₀ := mul_pos hr hn
  have h₁ := mul_le_of_le_one_left hn.le hr'
  have hgi : gap ≤ i := Nat.cast_le.mp (show (gap:ℝ) ≤ i by linarith)
  have hni : ((n-i:ℕ):ℝ)=n-(i:ℝ) := Nat.cast_sub hi
  have hnj : ((n-j:ℕ):ℝ)=n-(j:ℝ) := Nat.cast_sub hj
  refine ⟨?_,?_,?_,?_,?_,?_,by omega,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hni]
    linarith
  · exact Nat.cast_le.mp (show (D:ℝ) ≤ i by linarith)
  · exact Nat.cast_le.mp (show (D:ℝ) ≤ j by linarith)
  · exact Nat.cast_le.mp (show (D:ℝ) ≤ ((n-j:ℕ):ℝ) by linarith)
  · exact Nat.cast_le.mp (show (gap:ℝ) ≤ ((n-j:ℕ):ℝ) by linarith)
  · exact Nat.cast_le.mp (show (gap:ℝ) ≤ j by linarith)
  rw [Nat.sub_sub_self hi]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hgi,hni]
  linarith

end PortalMean
