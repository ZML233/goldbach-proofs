import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge02
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Weighted

namespace OddtwinFourMarginCellProof

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge Conjectures.Goldbach.DswProp26Bridge02

noncomputable section

private lemma box_sieve_tail (q : ℝ) {κ ε : ℝ} {K_sieve : ℕ}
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

private lemma box_density_scale {n y : ℕ} {ε q τ ρ : ℝ}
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

private lemma box_degree_bound {q γ κ δ : ℝ} {n y K_sieve D_max : ℕ}
    (hγ : γ = δ / 10000) (hγ_pos : 0 < γ) (hγ1 : γ ≤ 1 / 2000)
    (hκ_pos : 0 < κ) (hκ_γ : κ < (γ / 20) ^ 2)
    (hK_le_inv : (K_sieve : ℝ) ≤ 1 / Real.sqrt κ)
    (hδn_ge : 40000 * (q + 10) ≤ δ * (n : ℝ))
    (hy_le : (y : ℝ) ≤ κ * (n : ℝ))
    (hcast : (D_max : ℝ) = q + (4 * (K_sieve : ℝ) + 6) * (y : ℝ)) :
    (D_max : ℝ) ≤ (δ / 20000) * (n : ℝ) := by
  have hsqrtκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hsqrtκ_lt_γ : Real.sqrt κ < γ / 20 := by rw [Real.sqrt_lt' (by positivity)]; exact hκ_γ
  have hDmax_real : (D_max : ℝ) ≤ (γ / 2) * (n : ℝ) := by
    have hq_le : q ≤ (γ / 4) * (n : ℝ) := by
      apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 40000)
      calc
        40000 * q ≤ 40000 * (q + 10) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (by norm_num)
        _ ≤ δ * (n : ℝ) := hδn_ge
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

private lemma box_cut_length {q δ : ℝ} {n Δ S_cut K_hb : ℕ}
    (hq3 : 3 ≤ q) (hδ_pos : 0 < δ) (hn_posR : (0 : ℝ) < n)
    (hδn_ge : 40000 * (q + 10) ≤ δ * (n : ℝ))
    (hΔ_ge : (δ / 2) * (n : ℝ) - 1 < (Δ : ℝ))
    (hS_le : (S_cut : ℝ) ≤ (δ / 16) * (n : ℝ))
    (hScast : ((Δ - 4 * S_cut : ℕ) : ℝ) = (Δ : ℝ) - 4 * (S_cut : ℝ))
    (hK_ge : 120 / δ ≤ (K_hb : ℝ)) :
    n < K_hb * ((Δ - 4 * S_cut) / 12) := by
  have hdiff_ge : (δ / 5) * (n : ℝ) ≤ ((Δ - 4 * S_cut : ℕ) : ℝ) := by
    have h1 : (δ / 4) * (n : ℝ) - 1 ≤ (Δ : ℝ) - 4 * (S_cut : ℝ) := by
      linarith only [hΔ_ge, hS_le]
    rw [hScast]; linarith only [h1, hδn_ge, hq3]
  have hdiv12 : (δ / 70) * (n : ℝ) ≤ (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) := by
    have hnat : ((Δ - 4 * S_cut) / 12) * 12 + 11 ≥ Δ - 4 * S_cut := by omega
    have hR : (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) * 12 + 11 ≥ ((Δ - 4 * S_cut : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hR, hdiff_ge, hδn_ge, hq3]
  have hprod : (n : ℝ) < (K_hb : ℝ) * (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) := by
    have h1 : (120 / δ) * ((δ / 70) * (n : ℝ)) = (12 / 7 : ℝ) * (n : ℝ) := by field_simp [hδ_pos.ne']; ring
    have h2 : (120 / δ) * ((δ / 70) * (n : ℝ)) ≤ (K_hb : ℝ) * (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) :=
      mul_le_mul hK_ge hdiv12 (by positivity) (by positivity)
    linarith only [h1, h2, hn_posR]
  exact_mod_cast hprod

private lemma box_event_error {K : Type} [Field K] [Fintype K]
    (h : K[X]) (R₀ d₂ c₀ y K_sieve : ℕ) :
    let S_good : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
        (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ) else 0
    let S_upper : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h then
        ((OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)) *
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
          ((OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)) *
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
    have hmuA := hmu A₀.val
    have hmuC := hmu C.val
    have hnn : 0 ≤ eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C) :=
      (eventUpperInd_bounds (F := K) y K_sieve (badAt h) (J, C)).1
    have habs : |eventAvoidInd (F := K) y (badAt h) (J, C) - eventUpperInd (F := K) y K_sieve (badAt h) (J, C)| =
        eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C) := by
      rw [abs_sub_comm, abs_of_nonneg hnn]
    rw [habs]
    have hmu1 : ‖(OddTwin.moebius K A₀.val : ℂ)‖ * ‖(OddTwin.moebius K C.val : ℂ)‖ ≤ 1 :=
      (mul_le_mul hmuA hmuC (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    exact (mul_le_mul_of_nonneg_right hmu1 hnn).trans_eq (one_mul _)
  · rw [ite_eq_right hA, ite_eq_right hA, norm_zero]

private lemma box_rpow_shift {q : ℝ} (hq_pos : 0 < q) (n : ℕ) (x : ℝ) :
    q ^ n * (q * q ^ x) = q ^ ((n : ℝ) + (1 + x)) := by
  rw [Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_add hq_pos, Real.rpow_one]

private lemma box_decay_product {z t C u v w q Q η : ℝ}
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

private lemma box_squareful_term {n y : ℕ} {κ q ε₁ Cdiv η : ℝ}
    (hq_ge1 : 1 ≤ q) (hn_posR : (0 : ℝ) < n)
    (hκn_ge : (20000 : ℝ) ≤ κ * (n : ℝ))
    (hy_ge : κ * (n : ℝ) - 1 < (y : ℝ)) (hy_le_n : y ≤ n)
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
    linarith only [hε1, hy_ge, hκn_ge]
  have hn4 : (n : ℝ) + 4 ≤ 4 * ((n : ℝ) + 1) := by linarith only [hn_posR]
  exact box_decay_product (by positivity) (by positivity) (by positivity) hn4 hpow hdecay

private lemma box_sieve_term {n y K_sieve : ℕ} {q ρ ε κ : ℝ}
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

private lemma box_gap_term {n y D_max gap : ℕ} {q ε₁ Cdiv η : ℝ}
    (hq_ge1 : 1 ≤ q) (hyn : (y : ℝ) + 1 ≤ (n : ℝ) + 1)
    (hDmax_4k : (D_max : ℝ) ≤ 1 / 4000 * (n : ℝ))
    (hgap : gap = n / 400) (hε : ε₁ ≤ 1 / 4000)
    (hdecay : 4 * Cdiv ^ 2 * q * ((n : ℝ) + 1) ^ 8 * q ^ (-((1 / 800 : ℝ) * (n : ℝ))) ≤ η) :
    ((n : ℝ) + 1) ^ 2 *
      (4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) ≤
      η * q ^ n / ((n : ℝ) + 1) ^ 5 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  have hpow : q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) ≤
      q ^ n * (q * q ^ (-((1 / 800 : ℝ) * (n : ℝ)))) := by
    have h1 : q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) =
        q ^ (2 * ε₁ * (n : ℝ) + (((n + 3 * D_max : ℤ) - (gap : ℤ) : ℤ) : ℝ)) := by
      rw [← Real.rpow_intCast q ((n + 3 * D_max : ℤ) - (gap : ℤ)), ← Real.rpow_add hq_pos]
    rw [h1, box_rpow_shift hq_pos]
    refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
    have hε1 : ε₁ * (n : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)
    have hgap_ge : (n : ℝ) / 400 - 1 ≤ (gap : ℝ) := by
      have h1 : n < (gap + 1) * 400 := by omega
      have h2 : (n : ℝ) < ((gap : ℝ) + 1) * 400 := by exact_mod_cast h1
      linarith only [h2]
    push_cast; linarith only [hε1, hDmax_4k, hgap_ge]
  have ht := mul_le_mul_of_nonneg_left hyn (by norm_num : (0 : ℝ) ≤ 4)
  exact box_decay_product (by positivity) (by positivity) (by positivity) ht hpow hdecay

private lemma box_signed_term {n K_hb D_max Δ S_cut : ℕ} {δ q ε₀ Csig η : ℝ}
    (hq3 : 3 ≤ q) (hCsig : 0 < Csig) (hε₀ : ε₀ = δ / 1600)
    (hδn_ge : 40000 * (q + 10) ≤ δ * (n : ℝ))
    (hDmax_δ : (D_max : ℝ) ≤ (δ / 20000) * (n : ℝ))
    (hΔ_ge : (δ / 2) * (n : ℝ) - 1 < (Δ : ℝ))
    (hS_le : (S_cut : ℝ) ≤ (δ / 16) * (n : ℝ))
    (hS_ge : (δ / 16) * (n : ℝ) - 1 < (S_cut : ℝ))
    (hScut_le : 4 * S_cut ≤ Δ)
    (hdecay : Csig * q * ((n : ℝ) + 1) ^ (2 * K_hb + 8) * q ^ (-((δ / 800) * (n : ℝ))) ≤ η) :
    ((n : ℝ) + 1) ^ 2 *
      (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
        q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) ≤
      η * q ^ n / ((n : ℝ) + 1) ^ 5 := by
  have hq_pos : 0 < q := by linarith only [hq3]
  have hq_ge1 : 1 ≤ q := by linarith only [hq3]
  have hScast : ((Δ - 4 * S_cut : ℕ) : ℝ) = (Δ : ℝ) - 4 * (S_cut : ℝ) := by
    rw [Nat.cast_sub hScut_le, Nat.cast_mul, Nat.cast_ofNat]
  have hn5 : (0 : ℝ) < ((n : ℝ) + 1) ^ 5 := by positivity
  have hqn : 0 ≤ q ^ n := pow_nonneg hq_pos.le n
  rw [le_div_iff₀ hn5]
  have hpow : q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) ≤
      q ^ n * (q * q ^ (-((δ / 800) * (n : ℝ)))) := by
    have h1 : q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) =
        q ^ (ε₀ * (n : ℝ) + (((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ) : ℤ) : ℝ)) := by
      rw [← Real.rpow_intCast q _, ← Real.rpow_add hq_pos]
    rw [h1, box_rpow_shift hq_pos]
    refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
    have hmin_ge : (δ / 400) * (n : ℝ) - 1 ≤ ((min S_cut ((Δ - 4 * S_cut) / 96) : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      refine le_min (by linarith only [hS_ge, hδn_ge, hq3]) ?_
      have hnat : ((Δ - 4 * S_cut) / 96) * 96 + 95 ≥ Δ - 4 * S_cut := by omega
      have hR : (((Δ - 4 * S_cut) / 96 : ℕ) : ℝ) * 96 + 95 ≥ ((Δ - 4 * S_cut : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hScast] at hR
      linarith only [hR, hΔ_ge, hS_le, hδn_ge, hq3]
    have hmin_int : ((min (S_cut : ℤ) (((Δ : ℤ) - 4 * (S_cut : ℤ)) / 96) : ℤ) : ℝ) =
        ((min S_cut ((Δ - 4 * S_cut) / 96) : ℕ) : ℝ) := by
      have hZ : min (S_cut : ℤ) (((Δ : ℤ) - 4 * (S_cut : ℤ)) / 96) =
          ((min S_cut ((Δ - 4 * S_cut) / 96) : ℕ) : ℤ) := by omega
      rw [hZ, Int.cast_natCast]
    rw [Int.cast_sub, hmin_int, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [hε₀]
    linarith only [hDmax_δ, hmin_ge, hδn_ge, hq3]
  calc
    ((n : ℝ) + 1) ^ 2 *
        (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) * ((n : ℝ) + 1) ^ 5
      = Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 8) *
          (q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := by
            rw [show 2 * K_hb + 8 = 2 + (2 * K_hb + 1) + 5 by omega,
              pow_add _ (2 + (2 * K_hb + 1)) 5, pow_add _ 2 (2 * K_hb + 1)]
            ac_rfl
    _ ≤ Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 8) * (q ^ n * (q * q ^ (-((δ / 800) * (n : ℝ))))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (Csig * q * ((n : ℝ) + 1) ^ (2 * K_hb + 8) * q ^ (-((δ / 800) * (n : ℝ)))) * q ^ n := by ac_rfl
    _ ≤ η * q ^ n := mul_le_mul_of_nonneg_right hdecay hqn

private lemma box_four_terms {a b c d m Q x y z ε : ℝ}
    (ha : m * a ≤ ε / 4 * Q * x * y / z)
    (hb : m * b ≤ ε / 4 * Q * x * y / z)
    (hc : m * c ≤ ε / 4 * Q * x * y / z)
    (hd : m * d ≤ ε / 4 * Q * x * y / z) :
    m * (a + b + c + d) ≤ ε * Q * x * y / z := by
  rw [mul_add, mul_add, mul_add]
  exact (add_le_add (add_le_add (add_le_add ha hb) hc) hd).trans_eq (by ring)

private lemma box_slice_gaps {n y q₀ d₁ d₂ D_max : ℕ} {κ : ℝ}
    (hn_q : 40000 * (q₀ + 10) ≤ n) (hn_posR : (0 : ℝ) < n)
    (hκ_le1 : κ < 1 / 1000) (hy_le : (y : ℝ) ≤ κ * (n : ℝ))
    (hDmax_4k : (D_max : ℝ) ≤ 1 / 4000 * (n : ℝ))
    (hd₁_le : d₁ ≤ n) (hd₂_le : d₂ ≤ n)
    (hd₁v : 17 / 50 * (n : ℝ) ≤ (d₁ : ℝ)) (hd₁W : (d₁ : ℝ) ≤ 475 / 1000 * (n : ℝ))
    (hd₂u : 17 / 50 * (n : ℝ) ≤ (d₂ : ℝ)) (hd₂U : (d₂ : ℝ) ≤ 475 / 1000 * (n : ℝ)) :
    let gap := n / 400
    q₀ + 46 * y ≤ n - d₁ ∧ D_max ≤ d₁ ∧ D_max ≤ d₂ ∧ D_max ≤ n - d₂ ∧
      gap ≤ n - d₂ ∧ gap ≤ d₂ ∧ (n - d₁) + gap ≤ n ∧
      (n - d₁) + D_max ≤ 2 * (n - (n - d₁) - gap) := by
  intro gap
  have hR₀_y : q₀ + 46 * y ≤ n - d₁ := by
    have : (q₀ : ℝ) + 46 * (y : ℝ) ≤ (n : ℝ) - (d₁ : ℝ) := by
      have hqR : (q₀ : ℝ) ≤ (n : ℝ) / 40000 := by
        have : (40000 : ℝ) * (q₀ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_left 40000 (Nat.le_add_right q₀ 10)).trans hn_q
        linarith only [this]
      have hκn : κ * (n : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hκ_le1.le hn_posR.le
      linarith only [hqR, hκn, hy_le, hd₁W, hn_posR]
    have hcast : ((n - d₁ : ℕ) : ℝ) = (n : ℝ) - (d₁ : ℝ) := Nat.cast_sub hd₁_le
    rw [← hcast] at this
    exact_mod_cast this
  have hD_d₁ : D_max ≤ d₁ := by
    have : (D_max : ℝ) ≤ (d₁ : ℝ) := by linarith only [hd₁v, hDmax_4k, hn_posR]
    exact Nat.cast_le.mp this
  have hD_d₂ : D_max ≤ d₂ := by
    have : (D_max : ℝ) ≤ (d₂ : ℝ) := by linarith only [hd₂u, hDmax_4k, hn_posR]
    exact Nat.cast_le.mp this
  have hd₂cast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
  have hD_c₀ : D_max ≤ n - d₂ := by
    have : (D_max : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) := by linarith only [hd₂U, hDmax_4k, hd₂cast, hn_posR]
    exact Nat.cast_le.mp this
  have hgap_mul : (gap : ℝ) * 400 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 400
  have hgap_c₀ : gap ≤ n - d₂ := by
    exact Nat.cast_le.mp (show (gap : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) by linarith only [hgap_mul, hd₂U, hd₂cast, hn_posR])
  have hgap_d₂ : gap ≤ d₂ := by
    exact Nat.cast_le.mp (show (gap : ℝ) ≤ (d₂ : ℝ) by linarith only [hgap_mul, hd₂u, hn_posR])
  have hgap_le_d₁ : gap ≤ d₁ := by
    exact Nat.cast_le.mp (show (gap : ℝ) ≤ (d₁ : ℝ) by
      linarith only [hgap_mul, hd₁v, hn_posR])
  have hgap_R₀ : (n - d₁) + gap ≤ n :=
    (Nat.add_le_add_left hgap_le_d₁ _).trans_eq (Nat.sub_add_cancel hd₁_le)
  have hgap_half : (n - d₁) + D_max ≤ 2 * (n - (n - d₁) - gap) := by
    rw [Nat.sub_sub_self hd₁_le]
    have hR : ((n - d₁ : ℕ) : ℝ) + (D_max : ℝ) ≤ 2 * ((d₁ : ℝ) - (gap : ℝ)) := by
      rw [Nat.cast_sub hd₁_le]; linarith only [hgap_mul, hd₁v, hDmax_4k, hn_posR]
    have hR2 : (((n - d₁) + D_max : ℕ) : ℝ) ≤ ((2 * (d₁ - gap) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hgap_le_d₁]
      exact hR
    exact Nat.cast_le.mp hR2
  exact ⟨hR₀_y, hD_d₁, hD_d₂, hD_c₀, hgap_c₀, hgap_d₂, hgap_R₀, hgap_half⟩

private lemma box_slice_margins {n d₁ d₂ D_max Δ S_cut i j : ℕ}
    (hm : 50*j ≥ 17*7200 ∧ 2*i+3*j > 2*7200 ∧ 4*i+3*j > 3*7200 ∧
          9*i+2*j > 5*7200 ∧ 7200+2*j > 3*(i+1))
    (hn_posR : (0 : ℝ) < n) (hd₂_le : d₂ ≤ n)
    (hLi : (i : ℝ) / 7200 * (n : ℝ) ≤ (d₁ : ℝ))
    (hLj : (j : ℝ) / 7200 * (n : ℝ) ≤ (d₂ : ℝ))
    (hUi : (d₁ : ℝ) < ((i : ℝ) + 1) / 7200 * (n : ℝ))
    (hd₂U : (d₂ : ℝ) ≤ 475 / 1000 * (n : ℝ))
    (hDmax_δ : (D_max : ℝ) ≤ (1 / 7200 / 20000) * (n : ℝ))
    (hDmax_4k : (D_max : ℝ) ≤ 1 / 4000 * (n : ℝ))
    (hΔ_le : (Δ : ℝ) ≤ (1 / 7200 / 2) * (n : ℝ))
    (hS_le : (S_cut : ℝ) ≤ (1 / 7200 / 16) * (n : ℝ)) :
    S_cut + D_max ≤ n - d₂ ∧
    2 * n + 5 * D_max + Δ ≤ 2 * d₁ + 3 * d₂ ∧
    3 * n + 9 * D_max + Δ ≤ 4 * d₁ + 3 * d₂ ∧
    5 * n + 19 * D_max + Δ ≤ 9 * d₁ + 2 * d₂ ∧
    3 * d₁ + Δ ≤ n + 2 * d₂ ∧ Δ + D_max ≤ n - d₂ := by
  have hd₂cast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
  have hSc : S_cut + D_max ≤ n - d₂ := by
    have : (S_cut : ℝ) + (D_max : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) := by
      linarith only [hS_le, hDmax_4k, hd₂U, hd₂cast, hn_posR]
    exact_mod_cast this
  have hM1 : 2 * n + 5 * D_max + Δ ≤ 2 * d₁ + 3 * d₂ := by
    have : 2 * (n : ℝ) + 5 * (D_max : ℝ) + (Δ : ℝ) ≤ 2 * (d₁ : ℝ) + 3 * (d₂ : ℝ) := by
      have hmR : (2 : ℝ)*7200 + 1 ≤ 2*(i : ℝ) + 3*(j : ℝ) := by
        exact_mod_cast (show 2*7200 + 1 ≤ 2*i + 3*j from hm.2.1)
      have hscaled := mul_le_mul_of_nonneg_right hmR hn_posR.le
      linarith only [hLi, hLj, hscaled, hDmax_δ, hΔ_le, hn_posR]
    exact_mod_cast this
  have hM2 : 3 * n + 9 * D_max + Δ ≤ 4 * d₁ + 3 * d₂ := by
    have : 3 * (n : ℝ) + 9 * (D_max : ℝ) + (Δ : ℝ) ≤ 4 * (d₁ : ℝ) + 3 * (d₂ : ℝ) := by
      have hmR : (3 : ℝ)*7200 + 1 ≤ 4*(i : ℝ) + 3*(j : ℝ) := by
        exact_mod_cast (show 3*7200 + 1 ≤ 4*i + 3*j from hm.2.2.1)
      have hscaled := mul_le_mul_of_nonneg_right hmR hn_posR.le
      linarith only [hLi, hLj, hscaled, hDmax_δ, hΔ_le, hn_posR]
    exact_mod_cast this
  have hM3 : 5 * n + 19 * D_max + Δ ≤ 9 * d₁ + 2 * d₂ := by
    have : 5 * (n : ℝ) + 19 * (D_max : ℝ) + (Δ : ℝ) ≤ 9 * (d₁ : ℝ) + 2 * (d₂ : ℝ) := by
      have hmR : (5 : ℝ)*7200 + 1 ≤ 9*(i : ℝ) + 2*(j : ℝ) := by
        exact_mod_cast (show 5*7200 + 1 ≤ 9*i + 2*j from hm.2.2.2.1)
      have hscaled := mul_le_mul_of_nonneg_right hmR hn_posR.le
      linarith only [hLi, hLj, hscaled, hDmax_δ, hΔ_le, hn_posR]
    exact_mod_cast this
  have hM4 : 3 * d₁ + Δ ≤ n + 2 * d₂ := by
    have : 3 * (d₁ : ℝ) + (Δ : ℝ) ≤ (n : ℝ) + 2 * (d₂ : ℝ) := by
      have hmR : 3*((i : ℝ) + 1) + 1 ≤ 7200 + 2*(j : ℝ) := by
        exact_mod_cast (show 3*(i+1) + 1 ≤ 7200 + 2*j from hm.2.2.2.2)
      have hscaled := mul_le_mul_of_nonneg_right hmR hn_posR.le
      linarith only [hUi, hLj, hscaled, hΔ_le, hn_posR]
    exact_mod_cast this
  have hΔ_c₀ : Δ + D_max ≤ n - d₂ := by
    have : (Δ : ℝ) + (D_max : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) := by
      linarith only [hd₂U, hΔ_le, hDmax_4k, hd₂cast, hn_posR]
    exact_mod_cast this
  exact ⟨hSc, hM1, hM2, hM3, hM4, hΔ_c₀⟩

set_option maxHeartbeats 4000000 in
lemma emp_bound_cell (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (i j : ℕ) (h1 : 2400 ≤ j) (h2 : j ≤ i) (h3 : i < 3420)
    (hm : 50*j ≥ 17*7200 ∧ 2*i+3*j > 2*7200 ∧ 4*i+3*j > 3*7200 ∧
          9*i+2*j > 5*7200 ∧ 7200+2*j > 3*(i+1))
    (c d : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k_e : ℝ, 0 < k_e ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k_e →
      ∀ᶠ n : ℕ in Filter.atTop,
        let y := ⌊κ * (n : ℝ)⌋₊
        ∀ (s : Kˣ) (h : K[X]), h ≠ 0 → h - C (1 - (s : K)) * X ^ n ∈ dswV K n →
          ‖∑ F ∈ dswM K n,
            let G := C (s : K) * F + h
            if dswRough K y (F * G) then
              ((ZcBox n ((i : ℝ) / 7200) ((i + 1 : ℝ) / 7200) c ((normalizedFactors F).map Polynomial.natDegree) : ℝ) : ℂ) *
              ((ZcBox n ((j : ℝ) / 7200) ((j + 1 : ℝ) / 7200) d ((normalizedFactors G).map Polynomial.natDegree) : ℝ) : ℂ)
            else 0‖ ≤
          ε * (Fintype.card K : ℝ) ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
  have hq : 3 ≤ Fintype.card K := by
    have hp_dvd : p ∣ Fintype.card K := by
      have hord : addOrderOf (1 : K) = p := CharP.eq K (CharP.addOrderOf_one K) inferInstance
      rw [← hord]
      exact addOrderOf_dvd_card
    exact hp.trans (Nat.le_of_dvd Fintype.card_pos hp_dvd)
  let q : ℝ := Fintype.card K
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hq_pos : 0 < q := by linarith only [hq3]
  have hq_ge1 : 1 ≤ q := by linarith only [hq3]
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar (F := K) p
  let u : ℝ := 17 / 50
  let W : ℝ := 475 / 1000
  let δ : ℝ := 1 / 7200
  have hδ_pos : 0 < δ := by norm_num [δ]
  let K_hb : ℕ := Nat.ceil (120 / δ) + 2
  let ε₀ : ℝ := δ / 1600
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨Csig, hCsig, hsig_main⟩ := fixed_deg_signed_upper_bound (K := K) hε₀_pos K_hb
  let C_tail : ℝ := 32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ))
  let M_tail : ℕ := Nat.ceil (4 * C_tail / ε) + 12
  let γ : ℝ := δ / 10000
  have hγ_pos : 0 < γ := by positivity
  let k_e : ℝ := (min (min (1 / ((M_tail : ℝ) + 1) ^ 2) ((γ / 20) ^ 2)) (1 / 1000 : ℝ)) / 2
  have hk_pos : 0 < k_e := by positivity
  refine ⟨k_e, hk_pos, fun κ hκ_pos hκ_le => ?_⟩
  have hκ_lt : κ < min (min (1 / ((M_tail : ℝ) + 1) ^ 2) ((γ / 20) ^ 2)) (1 / 1000 : ℝ) := by
    dsimp only [k_e] at hκ_le; linarith only [hκ_pos, hκ_le]
  have hκ_le1 : κ < 1 / 1000 := hκ_lt.trans_le (min_le_right _ _)
  have hκ_M : κ < 1 / ((M_tail : ℝ) + 1) ^ 2 :=
    hκ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_γ : κ < (γ / 20) ^ 2 :=
    hκ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsqrtκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  let K_sieve : ℕ := max 10 ⌊1 / Real.sqrt κ⌋₊
  have hK10 : 10 ≤ K_sieve := le_max_left _ _
  have hK_ge_M : M_tail ≤ K_sieve := by
    have hinv_gt : (M_tail : ℝ) + 1 < 1 / Real.sqrt κ := by
      rw [lt_div_iff₀ hsqrtκ_pos]
      have h1 : Real.sqrt κ < 1 / ((M_tail : ℝ) + 1) := by
        rw [Real.sqrt_lt' (by positivity), div_pow, one_pow]; exact hκ_M
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (M_tail : ℝ) + 1)).mp h1
      linarith only [this]
    exact (Nat.le_floor (by linarith only [hinv_gt] : (M_tail : ℝ) ≤ 1 / Real.sqrt κ)).trans (le_max_right _ _)
  have hK_le_inv : (K_sieve : ℝ) ≤ 1 / Real.sqrt κ := by
    have hinv_ge10 : (10 : ℝ) ≤ 1 / Real.sqrt κ := by
      have : Real.sqrt κ < 1 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith only [hκ_le1]
      rw [le_div_iff₀ hsqrtκ_pos]; linarith only [this]
    have hfl : (⌊1 / Real.sqrt κ⌋₊ : ℝ) ≤ 1 / Real.sqrt κ := Nat.floor_le (by positivity)
    dsimp only [K_sieve]
    rw [Nat.cast_max]
    exact max_le (by exact_mod_cast hinv_ge10) hfl
  have hinv_le_K1 : 1 / Real.sqrt κ ≤ (K_sieve : ℝ) + 1 := by
    have h1 : 1 / Real.sqrt κ < (⌊1 / Real.sqrt κ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊1 / Real.sqrt κ⌋₊ : ℝ) ≤ (K_sieve : ℝ) := by exact_mod_cast le_max_right 10 ⌊1 / Real.sqrt κ⌋₊
    exact h1.le.trans (add_le_add h2 le_rfl)
  have h4K_tail := box_sieve_tail q hκ_pos hε hK_ge_M hinv_le_K1
  let ε₁ : ℝ := min (κ / 8) (1 / 4000 : ℝ)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  obtain ⟨Cdiv0, _, hdiv0⟩ := card_monicDivisors_le_rpow (F := K) hε₁_pos
  let Cdiv : ℝ := max 1 Cdiv0
  have hCdiv : 1 ≤ Cdiv := le_max_left _ _
  have hdiv : ∀ f : K[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * q ^ (ε₁ * (f.natDegree : ℝ)) :=
    fun f hf => (hdiv0 f hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  let η_target : ℝ := (ε / 4) * (1 / 3 : ℝ) ^ (Fintype.card K + 3)
  have hη_pos : 0 < η_target := by positivity
  obtain ⟨N1, hN1⟩ := poly_mul_q_neg_le_eventually hq3 (A := 4 * Cdiv ^ 2 * q) (by positivity)
    (c := κ / 2) (by positivity) 8 hη_pos
  obtain ⟨N2, hN2⟩ := poly_mul_q_neg_le_eventually hq3 (A := 4 * Cdiv ^ 2 * q) (by positivity)
    (c := (1 / 800 : ℝ)) (by norm_num) 8 hη_pos
  obtain ⟨N3, hN3⟩ := poly_mul_q_neg_le_eventually hq3 (A := Csig * q) (by positivity)
    (c := δ / 800) (by positivity) (2 * K_hb + 8) hη_pos
  let N_lin : ℕ := max (max (Nat.ceil (40000 * (q + 10) / δ)) (Nat.ceil (20000 / κ)))
    (max (40000 * (Fintype.card K + 10)) 10000)
  let N_tot : ℕ := max (max N1 N2) (max N3 N_lin)
  filter_upwards [Filter.eventually_ge_atTop N_tot] with n hn
  have hn_N1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_N2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_N3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_lin : N_lin ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_10k : 10000 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_lin
  have hn_pos : 0 < n := (show 0 < 10000 by decide).trans_le hn_10k
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_q : 40000 * (Fintype.card K + 10) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_lin
  have hn_δq : 40000 * (q + 10) / δ ≤ (n : ℝ) := by
    have h1 : 40000 * (q + 10) / δ ≤ (Nat.ceil (40000 * (q + 10) / δ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (40000 * (q + 10) / δ) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_lin
    exact h1.trans (Nat.cast_le.mpr h2)
  have hn_κ : 20000 / κ ≤ (n : ℝ) := by
    have h1 : 20000 / κ ≤ (Nat.ceil (20000 / κ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (20000 / κ) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_lin
    exact h1.trans (Nat.cast_le.mpr h2)
  have hδn_ge : 40000 * (q + 10) ≤ δ * (n : ℝ) := by
    exact ((div_le_iff₀ hδ_pos).mp hn_δq).trans_eq (mul_comm _ _)
  have hκn_ge : (20000 : ℝ) ≤ κ * (n : ℝ) := by
    exact ((div_le_iff₀ hκ_pos).mp hn_κ).trans_eq (mul_comm _ _)
  dsimp only
  let y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
  have hy_ge : κ * (n : ℝ) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
  have hy_le_n : y ≤ n := by
    have h1 : κ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith only [hκ_le1])
    exact Nat.cast_le.mp (hy_le.trans h1)
  have hyn : (y : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hy_le_n) le_rfl
  intro s h hh_ne hh
  have hbj : (j + 1 : ℝ) / 7200 < 1 / 2 := by
    have hj : (j : ℝ) < 3420 := by exact_mod_cast (h2.trans_lt h3)
    linarith only [hj]
  have hbi : (i + 1 : ℝ) / 7200 < 1 / 2 := by
    have hi : (i : ℝ) < 3420 := by exact_mod_cast h3
    linarith only [hi]
  rw [weighted_sum_eq_deg_slices hbi hbj s.ne_zero hh]
  let Dbox := (Finset.range (n + 1)).filter
    (fun r : ℕ => ((r : ℝ) / n) ∈ Set.Ico ((i : ℝ) / 7200) ((i + 1 : ℝ) / 7200))
  let Ebox := (Finset.range (n + 1)).filter
    (fun r : ℕ => ((r : ℝ) / n) ∈ Set.Ico ((j : ℝ) / 7200) ((j + 1 : ℝ) / 7200))
  have hdens_lb : (1 / 3 : ℝ) ^ (Fintype.card K + 3) / ((y : ℝ) + 1) ^ 3 ≤ dswDensity K y h := by
    rw [dswDensity_eq_smallPrimes]; exact density_lower_bound hq y h
  have hdens_nn : 0 ≤ dswDensity K y h := le_trans (by positivity) hdens_lb
  have hRHS_lb := box_density_scale hε hq_pos (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (Fintype.card K + 3))
    hn_posR hyn hdens_lb
  let D_max : ℕ := Fintype.card K + (4 * K_sieve + 6) * y
  let gap : ℕ := n / 400
  let Δ : ℕ := ⌊(δ / 2) * (n : ℝ)⌋₊
  let S_cut : ℕ := ⌊(δ / 16) * (n : ℝ)⌋₊
  have hcast : (D_max : ℝ) = q + (4 * (K_sieve : ℝ) + 6) * (y : ℝ) := by
    simp only [D_max, q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hDmax_δ := box_degree_bound (γ := γ) (δ := δ) rfl hγ_pos (by norm_num [γ, δ])
    hκ_pos hκ_γ hK_le_inv hδn_ge hy_le hcast
  have hDmax_4k : (D_max : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) := by
    have : δ / 20000 ≤ (1 / 4000 : ℝ) := by dsimp only [δ]; norm_num
    exact hDmax_δ.trans (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg n))
  have hΔ_le : (Δ : ℝ) ≤ (δ / 2) * (n : ℝ) := Nat.floor_le (by positivity)
  have hΔ_ge : (δ / 2) * (n : ℝ) - 1 < (Δ : ℝ) := Nat.sub_one_lt_floor _
  have hS_le : (S_cut : ℝ) ≤ (δ / 16) * (n : ℝ) := Nat.floor_le (by positivity)
  have hS_ge : (δ / 16) * (n : ℝ) - 1 < (S_cut : ℝ) := Nat.sub_one_lt_floor _
  have hΔ100 : 100 ≤ Δ := by
    have : (100 : ℝ) ≤ (Δ : ℝ) := by dsimp only [δ] at hΔ_ge hδn_ge; linarith only [hΔ_ge, hδn_ge, hq3]
    exact_mod_cast this
  have hSΔ : 4 * S_cut + 100 ≤ Δ := by
    have : (4 * (S_cut : ℝ) + 100) ≤ (Δ : ℝ) := by dsimp only [δ] at hΔ_ge hS_le hδn_ge; linarith only [hΔ_ge, hS_le, hδn_ge, hq3]
    exact_mod_cast this
  have hScut_le : 4 * S_cut ≤ Δ := (Nat.le_add_right _ 100).trans hSΔ
  have hScast : ((Δ - 4 * S_cut : ℕ) : ℝ) = (Δ : ℝ) - 4 * (S_cut : ℝ) := by
    rw [Nat.cast_sub hScut_le, Nat.cast_mul, Nat.cast_ofNat]
  have hK_ge : 120 / δ ≤ (K_hb : ℝ) := by
    have h1 : 120 / δ ≤ (Nat.ceil (120 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (120 / δ) : ℝ) ≤ (K_hb : ℝ) := by
      exact Nat.cast_le.mpr (Nat.le_add_right _ 2)
    exact h1.trans h2
  have hK_hb_ok := box_cut_length hq3 hδ_pos hn_posR hδn_ge hΔ_ge hS_le hScast hK_ge
  let B_slice : ℝ :=
    ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) +
    2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
    4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) +
    Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
      q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))
  have hB_nn : 0 ≤ B_slice := by positivity
  have hslice_bd : ∀ d₁ ∈ Dbox, ∀ d₂ ∈ Ebox,
      ‖((((d₁ : ℝ) / n - c : ℝ) : ℂ) * (((d₂ : ℝ) / n - d : ℝ) : ℂ)) *
          ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
            if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
              (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
            else 0‖ ≤ B_slice := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨hd₁r, hd₁lo, hd₁hi⟩ := mem_filter.mp hd₁
    obtain ⟨hd₂r, hd₂lo, hd₂hi⟩ := mem_filter.mp hd₂
    have hd₁_le : d₁ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd₁r)
    have hd₂_le : d₂ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd₂r)
    have hiU : (i : ℝ) + 1 ≤ 3420 := by exact_mod_cast (show i + 1 ≤ 3420 from h3)
    have hji : (j : ℝ) ≤ i := by exact_mod_cast h2
    have hjL : (17 : ℝ) * 7200 ≤ 50 * (j : ℝ) := by exact_mod_cast hm.1
    have hLi := (le_div_iff₀ hn_posR).mp hd₁lo
    have hLj := (le_div_iff₀ hn_posR).mp hd₂lo
    have hUi := (div_lt_iff₀ hn_posR).mp hd₁hi
    have hUj := (div_lt_iff₀ hn_posR).mp hd₂hi
    have hd₁v : u * (n : ℝ) ≤ (d₁ : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (by dsimp only [u]; linarith only [hjL, hji]) hn_posR.le) hLi
    have hd₁W : (d₁ : ℝ) ≤ W * (n : ℝ) :=
      hUi.le.trans (mul_le_mul_of_nonneg_right (by dsimp only [W]; linarith only [hiU]) hn_posR.le)
    have hd₂u : u * (n : ℝ) ≤ (d₂ : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (by dsimp only [u]; linarith only [hjL]) hn_posR.le) hLj
    have hd₂U : (d₂ : ℝ) ≤ W * (n : ℝ) :=
      hUj.le.trans (mul_le_mul_of_nonneg_right (by dsimp only [W]; linarith only [hiU, hji]) hn_posR.le)
    rw [norm_mul]
    have hw_le1 : ‖((((d₁ : ℝ) / n - c : ℝ) : ℂ) * (((d₂ : ℝ) / n - d : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |(d₁ : ℝ) / n - c| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [hc0, hc1, hd₁lo, hd₁hi, hbi, Nat.cast_nonneg (α := ℝ) i]
      have h2 : |(d₂ : ℝ) / n - d| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [hd0, hd1, hd₂lo, hd₂hi, hbj, Nat.cast_nonneg (α := ℝ) j]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    refine (mul_le_mul_of_nonneg_right hw_le1 (norm_nonneg _)).trans ?_
    rw [one_mul]
    let R₀ := n - d₁
    let c₀ := n - d₂
    let S_orig : ℂ := ∑ A₀ : OddTwin.M K R₀, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
        (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ) else 0
    let S_good : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
        (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ) else 0
    let S_upper : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h then
        ((OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)) *
          (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ) else 0
    have htri : ‖S_orig‖ ≤ ‖S_orig - S_good‖ + ‖S_good - S_upper‖ + ‖S_upper‖ := by
      have h1 : S_orig = (S_orig - S_good) + (S_good - S_upper) + S_upper := by
        rw [add_assoc, sub_add_cancel, sub_add_cancel]
      conv_lhs => rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hP1 : ‖S_orig - S_good‖ ≤ ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) :=
      drop_squareful_error hd₁_le hd₂_le s.ne_zero hh_ne hh hCdiv hε₁_pos.le hdiv
    have hP2_le : ‖S_good - S_upper‖ ≤
        ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h then
            eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C)
          else 0 :=
      box_event_error h R₀ d₂ c₀ y K_sieve
    obtain ⟨hR₀_y, hD_d₁, hD_d₂, hD_c₀, hgap_c₀, hgap_d₂, hgap_R₀, hgap_half⟩ :=
      box_slice_gaps hn_q hn_posR hκ_le1 hy_le hDmax_4k hd₁_le hd₂_le hd₁v hd₁W hd₂u hd₂U
    have hP2 : ‖S_good - S_upper‖ ≤
        2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) :=
      hP2_le.trans (fixed_deg_unsigned_tail_bound hq hψ hd₁_le hd₂_le hK10 (le_refl _) hR₀_y
        hD_d₂ hD_c₀ hD_d₁ hgap_c₀ hgap_d₂ hgap_R₀ hgap_half hCdiv hε₁_pos.le hdiv)
    obtain ⟨hSc, hM1, hM2, hM3, hM4, hΔ_c₀⟩ :=
      box_slice_margins hm hn_posR hd₂_le hLi hLj hUi hd₂U hDmax_δ hDmax_4k hΔ_le hS_le
    have hP3 : ‖S_upper‖ ≤
        Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
      hsig_main hq hψ hd₁_le hd₂_le (le_refl _) hD_d₁ hD_d₂ hD_c₀ hΔ100 hSΔ hSc hM1 hM2 hM3 hM4 hΔ_c₀ hK_hb_ok s.ne_zero hh
    dsimp only [B_slice]
    simpa only [add_assoc] using htri.trans (add_le_add (add_le_add hP1 hP2) hP3)
  have hDbox_card : (Dbox.card : ℝ) ≤ (n : ℝ) + 1 := by
    have h1 : Dbox.card ≤ n + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
    exact_mod_cast h1
  have hEbox_card : (Ebox.card : ℝ) ≤ (n : ℝ) + 1 := by
    have hcard : Ebox.card ≤ n + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
    exact_mod_cast hcard
  have hsum_le :
      ‖∑ d₁ ∈ Dbox, ∑ d₂ ∈ Ebox,
          ((((d₁ : ℝ) / n - c : ℝ) : ℂ) * (((d₂ : ℝ) / n - d : ℝ) : ℂ)) *
            ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
              if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
              else 0‖ ≤
        ((n : ℝ) + 1) ^ 2 * B_slice := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ d₁ ∈ Dbox, ‖∑ d₂ ∈ Ebox, _‖
        ≤ ∑ d₁ ∈ Dbox, ∑ d₂ ∈ Ebox, ‖_‖ := Finset.sum_le_sum fun d₁ _ => norm_sum_le _ _
      _ ≤ ∑ _d₁ ∈ Dbox, ∑ _d₂ ∈ Ebox, B_slice := Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hslice_bd d₁ hd₁ d₂ hd₂
      _ = (Dbox.card : ℝ) * ((Ebox.card : ℝ) * B_slice) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * B_slice) :=
          mul_le_mul hDbox_card (mul_le_mul_of_nonneg_right hEbox_card hB_nn) (by positivity) (by positivity)
      _ = ((n : ℝ) + 1) ^ 2 * B_slice := by rw [sq, mul_assoc]
  have hQ1 := (box_squareful_term (ε₁ := ε₁) hq_ge1 hn_posR hκn_ge hy_ge hy_le_n
    (min_le_left _ _) (hN1 n hn_N1)).trans hRHS_lb
  have hQ2 := box_sieve_term hq_pos hdens_nn hn_pos hκ_pos hy_ge h4K_tail
  have hQ3 := (box_gap_term (gap := gap) (ε₁ := ε₁) hq_ge1 hyn hDmax_4k rfl
    (min_le_right _ _) (hN2 n hn_N2)).trans hRHS_lb
  have hQ4 := (box_signed_term (ε₀ := ε₀) (δ := δ) hq3 hCsig rfl hδn_ge hDmax_δ
    hΔ_ge hS_le hS_ge hScut_le (hN3 n hn_N3)).trans hRHS_lb
  exact hsum_le.trans (box_four_terms hQ1 hQ2 hQ3 hQ4)

end
end OddtwinFourMarginCellProof
