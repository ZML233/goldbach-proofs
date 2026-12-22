import Conjectures.Goldbach.DswStepPerturbedSawinSum.Bounds
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge02

/- Box -/
section
/-
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
Released under the MIT License. Adapted from DswFourMarginReflectionRectangle.Bridge02
for the Section 5 sieve and its progression estimate. See the accompanying license.
-/
open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge
namespace Fruit.Box
noncomputable section

open Conjectures.Goldbach.DswProp26Bridge02
private theorem pow_div_factorial_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact (Finset.single_le_sum (f := fun i => x ^ i / (Nat.factorial i : ℝ))
    (fun i _ => by positivity) hmem).trans hsum

private theorem pow_eight_div_four_pow_le (m : ℕ) :
    ((m : ℝ) + 1) ^ 8 / (4 : ℝ) ^ m ≤ (4 * (Nat.factorial 9 : ℝ)) / ((m : ℝ) + 1) := by
  have hexp1 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexpm : Real.exp (m : ℝ) ≤ (4 : ℝ) ^ m := by
    rw [show (m : ℝ) = (m : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 m
  have hexp9 : ((m : ℝ) + 1) ^ 9 / (Nat.factorial 9 : ℝ) ≤ Real.exp ((m : ℝ) + 1) :=
    pow_div_factorial_le_exp_of_nonneg (by positivity) 9
  have hexpm1 : Real.exp ((m : ℝ) + 1) ≤ 4 * (4 : ℝ) ^ m := by
    rw [Real.exp_add]
    exact mul_le_mul hexpm hexp1 (Real.exp_pos 1).le (by positivity) |>.trans_eq (mul_comm _ _)
  have h9 : ((m : ℝ) + 1) ^ 9 ≤ 4 * (Nat.factorial 9 : ℝ) * (4 : ℝ) ^ m := by
    have h1 := hexp9.trans hexpm1
    have hfac : (0 : ℝ) < Nat.factorial 9 := by positivity
    rw [div_le_iff₀ hfac] at h1
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ h4_pos hm1_pos]
  calc
    ((m : ℝ) + 1) ^ 8 * ((m : ℝ) + 1) = ((m : ℝ) + 1) ^ 9 := by ring
    _ ≤ 4 * (Nat.factorial 9 : ℝ) * (4 : ℝ) ^ m := h9

private theorem poly_mul_q_neg_le_eventually {q : ℝ} (hq : 3 ≤ q) {A c : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (P : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * ((n : ℝ) + 1) ^ P * q ^ (-(c * (n : ℝ))) ≤ η := by
  have hq_pos : 0 < q := by linarith
  have hexp1 : Real.exp 1 ≤ q := Real.exp_one_lt_d9.le.trans (by linarith)
  let C0 : ℝ := A * Real.exp c * (Nat.factorial (P + 1) : ℝ) / c ^ (P + 1)
  refine ⟨Nat.ceil (C0 / η) + 1, fun n hn => ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq_ge_exp : Real.exp (c * (n : ℝ)) ≤ q ^ (c * (n : ℝ)) := by
    have h1 : Real.exp (c * (n : ℝ)) = (Real.exp 1) ^ (c * (n : ℝ)) := by
      rw [← Real.exp_mul, one_mul]
    rw [h1]
    exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp1 (by positivity)
  have hqneg : q ^ (-(c * (n : ℝ))) ≤ Real.exp (-(c * (n : ℝ))) := by
    rw [Real.rpow_neg hq_pos.le, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hq_ge_exp
  have hpow_exp : ((n : ℝ) + 1) ^ P * Real.exp (-(c * (n : ℝ))) ≤
      Real.exp c * (Nat.factorial (P + 1) : ℝ) / (c ^ (P + 1) * ((n : ℝ) + 1)) := by
    have hfact := pow_div_factorial_le_exp_of_nonneg (x := c * ((n : ℝ) + 1)) (by positivity) (P + 1)
    have hfac_pos : (0 : ℝ) < Nat.factorial (P + 1) := by positivity
    rw [div_le_iff₀ hfac_pos] at hfact
    have hprod_le : (c * ((n : ℝ) + 1)) ^ (P + 1) * Real.exp (-(c * ((n : ℝ) + 1))) ≤ (Nat.factorial (P + 1) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hfact (Real.exp_pos (-(c * ((n : ℝ) + 1)))).le
      have h2 : Real.exp (c * ((n : ℝ) + 1)) * (Nat.factorial (P + 1) : ℝ) * Real.exp (-(c * ((n : ℝ) + 1))) =
          (Nat.factorial (P + 1) : ℝ) := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have hexp_split : Real.exp (-(c * (n : ℝ))) = Real.exp c * Real.exp (-(c * ((n : ℝ) + 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split, le_div_iff₀ (by positivity : (0 : ℝ) < c ^ (P + 1) * ((n : ℝ) + 1))]
    calc
      ((n : ℝ) + 1) ^ P * (Real.exp c * Real.exp (-(c * ((n : ℝ) + 1)))) * (c ^ (P + 1) * ((n : ℝ) + 1))
        = Real.exp c * ((c * ((n : ℝ) + 1)) ^ (P + 1) * Real.exp (-(c * ((n : ℝ) + 1)))) := by
          rw [mul_pow, pow_succ]; ring
      _ ≤ Real.exp c * (Nat.factorial (P + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos c).le
  have hC0_div : C0 / ((n : ℝ) + 1) ≤ η := by
    rw [div_le_iff₀ hn1_pos]
    have hceil : C0 / η ≤ (n : ℝ) + 1 := by
      have h1 : C0 / η ≤ (Nat.ceil (C0 / η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C0 / η) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show Nat.ceil (C0 / η) ≤ n + 1 by omega)
      linarith
    have := (div_le_iff₀ hη).mp hceil
    linarith
  calc
    A * ((n : ℝ) + 1) ^ P * q ^ (-(c * (n : ℝ)))
      ≤ A * (((n : ℝ) + 1) ^ P * Real.exp (-(c * (n : ℝ)))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqneg (by positivity)) hA
    _ ≤ A * (Real.exp c * (Nat.factorial (P + 1) : ℝ) / (c ^ (P + 1) * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hpow_exp hA
    _ = C0 / ((n : ℝ) + 1) := by dsimp only [C0]; rw [div_div, ← mul_div_assoc, mul_assoc]
    _ ≤ η := hC0_div

set_option maxHeartbeats 6000000 in
theorem box (K : Type) [Field K] [Fintype K]
    (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (ho : Odd (Fintype.card K)) {τ : ℝ} (hτ : 0 < τ) (hprog : ∀ᶠ n in Filter.atTop, onWindow K τ n)
    (u U v W : ℝ)
    (hu : 17 / 50 ≤ u) (huU : u < U) (hUv : U ≤ v) (hvW : v < W) (hW : W ≤ 11 / 20)
    (hleft : W ≤ 4*u-1) (hright : 5*W+2*U ≤ 3)
    (hregion : (1087 ≤ Fruit.q K ∧ 3/8 ≤ v) ∨ (Fruit.q K = 625 ∧ 1 ≤ 5*v-3*U))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ dswV K n →
    ‖∑ F ∈ dswM K n,
      let G := Polynomial.C a * F + h
      if dswRough K y (F * G) then dswZ K n v W F * dswZ K n u U G else 0‖ ≤
      ε * (Fintype.card K : ℝ) ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
  have hq : 3 ≤ Fintype.card K := by
    have hp_dvd : p ∣ Fintype.card K := by
      have hord : addOrderOf (1 : K) = p := CharP.eq K (CharP.addOrderOf_one K) inferInstance
      rw [← hord]
      exact addOrderOf_dvd_card
    have hq_pos : 0 < Fintype.card K := Fintype.card_pos
    exact hp.trans (Nat.le_of_dvd hq_pos hp_dvd)
  let q : ℝ := Fintype.card K
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hq_pos : 0 < q := by linarith
  have hq_ge1 : 1 ≤ q := by linarith
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar (F := K) p
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.1 hprog
  let δ := bandwidth τ q
  have hq1 : 1 < q := by linarith
  have hδ_pos : 0 < δ := width_pos hτ hq1
  have hδ_lim : δ ≤ 1/1000000 := (min_le_left _ _).trans (min_le_left _ _)
  have hδτ : δ ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le10 : δ ≤ 1/10 := by linarith
  let ε₀ : ℝ := δ / 1600
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨Csig,hCsig,hsig_main⟩ := signed_upper (K:=K) (τ:=τ) hε₀_pos
  let C_tail : ℝ := 32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ))
  have hCtail_pos : 0 < C_tail := by positivity
  let M_tail : ℕ := Nat.ceil (4 * C_tail / ε) + 12
  let γ : ℝ := min (δ / 10000) (1 / 2000 : ℝ)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by norm_num)
  let k : ℝ := min (min (1 / ((M_tail : ℝ) + 1) ^ 2) ((γ / 20) ^ 2)) (1 / 1000 : ℝ)
  have hk_pos : 0 < k := by positivity
  refine ⟨k, hk_pos, fun κ hκ_pos hκ_lt => ?_⟩
  have hκ_le1 : κ < 1 / 1000 := hκ_lt.trans_le (min_le_right _ _)
  have hκ_M : κ < 1 / ((M_tail : ℝ) + 1) ^ 2 :=
    hκ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_γ : κ < (γ / 20) ^ 2 :=
    hκ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsqrtκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hsqrtκ_lt_γ : Real.sqrt κ < γ / 20 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hκ_γ
  have hκ_lt_sqrt : κ < Real.sqrt κ := by
    have h1 : κ < 1 := by linarith
    have h2 : κ * κ < κ * 1 := mul_lt_mul_of_pos_left h1 hκ_pos
    rw [mul_one] at h2
    exact (Real.lt_sqrt hκ_pos.le).mpr (by nlinarith)
  let K_sieve : ℕ := max 10 ⌊1 / Real.sqrt κ⌋₊
  have hK10 : 10 ≤ K_sieve := le_max_left _ _
  have hK_ge_M : M_tail ≤ K_sieve := by
    have hinv_gt : (M_tail : ℝ) + 1 < 1 / Real.sqrt κ := by
      rw [lt_div_iff₀ hsqrtκ_pos]
      have hsq : ((M_tail : ℝ) + 1) ^ 2 * κ < 1 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((M_tail : ℝ) + 1) ^ 2)).mp hκ_M
        linarith
      have h1 : Real.sqrt κ < 1 / ((M_tail : ℝ) + 1) := by
        rw [Real.sqrt_lt' (by positivity), div_pow, one_pow]
        exact hκ_M
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (M_tail : ℝ) + 1)).mp h1
      linarith
    have hfl : M_tail ≤ ⌊1 / Real.sqrt κ⌋₊ := Nat.le_floor (by linarith)
    exact hfl.trans (le_max_right _ _)
  have hK_le_inv : (K_sieve : ℝ) ≤ 1 / Real.sqrt κ := by
    have hinv_ge10 : (10 : ℝ) ≤ 1 / Real.sqrt κ := by
      have : Real.sqrt κ < 1 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
      rw [le_div_iff₀ hsqrtκ_pos]; linarith
    have hfl : (⌊1 / Real.sqrt κ⌋₊ : ℝ) ≤ 1 / Real.sqrt κ := Nat.floor_le (by positivity)
    dsimp only [K_sieve]
    rw [Nat.cast_max]
    exact max_le (by exact_mod_cast hinv_ge10) hfl
  have hinv_le_K1 : 1 / Real.sqrt κ ≤ (K_sieve : ℝ) + 1 := by
    have h1 : 1 / Real.sqrt κ < (⌊1 / Real.sqrt κ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊1 / Real.sqrt κ⌋₊ : ℝ) ≤ (K_sieve : ℝ) := by exact_mod_cast le_max_right 10 ⌊1 / Real.sqrt κ⌋₊
    linarith
  have h4K_tail : 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4) ≤ ε / 4 := by
    have hκ4 : 1 / κ ^ 4 ≤ ((K_sieve : ℝ) + 1) ^ 8 := by
      have hsq : 1 / κ = (1 / Real.sqrt κ) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hκ_pos.le]
      have hle : 1 / κ ≤ ((K_sieve : ℝ) + 1) ^ 2 := by
        rw [hsq]; exact pow_le_pow_left₀ (by positivity) hinv_le_K1 2
      calc
        1 / κ ^ 4 = (1 / κ) ^ 4 := by rw [div_pow, one_pow]
        _ ≤ (((K_sieve : ℝ) + 1) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
        _ = ((K_sieve : ℝ) + 1) ^ 8 := by ring
    have hpow8 := pow_eight_div_four_pow_le K_sieve
    have hK_bd : (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1) ≤ (4 * (Nat.factorial 9 : ℝ)) / (M_tail : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast (show M_tail ≤ K_sieve + 1 by omega))
    have hM_gt : 4 * C_tail / ε ≤ (M_tail : ℝ) := by
      have h1 : 4 * C_tail / ε ≤ (Nat.ceil (4 * C_tail / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * C_tail / ε) : ℝ) ≤ (M_tail : ℝ) := by exact_mod_cast (show Nat.ceil (4 * C_tail / ε) ≤ M_tail by omega)
      linarith
    have hC_div : C_tail / ((K_sieve : ℝ) + 1) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K_sieve : ℝ) + 1)]
      have h1 := (div_le_iff₀ hε).mp hM_gt
      have h2 : (M_tail : ℝ) ≤ (K_sieve : ℝ) + 1 := by exact_mod_cast (show M_tail ≤ K_sieve + 1 by omega)
      nlinarith
    calc
      2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4)
        = 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * ((1 / κ ^ 4) / (4 : ℝ) ^ K_sieve) := by ring
      _ ≤ 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (((K_sieve : ℝ) + 1) ^ 8 / (4 : ℝ) ^ K_sieve) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hκ4 (by positivity)) (by positivity)
      _ ≤ 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * ((4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow8 (by positivity)
      _ ≤ C_tail / ((K_sieve : ℝ) + 1) := by
          dsimp only [C_tail]
          rw [← mul_div_assoc]
          have hpos : (0 : ℝ) ≤ Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1) := by positivity
          have heq : 8 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1) =
              8 * (Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1)) := by ring
          have heq2 : 32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1) =
              32 * (Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ)) / ((K_sieve : ℝ) + 1)) := by ring
          linarith
      _ ≤ ε / 4 := hC_div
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
    (c := δ / 800) (by positivity) 8 hη_pos
  let N_lin : ℕ := max (max (Nat.ceil (40000 * (q + 10) / δ)) (Nat.ceil (20000 / κ)))
    (max (40000 * (Fintype.card K + 10)) 10000)
  let N_tot : ℕ := max (max N1 N2) (max N3 N_lin)
  refine ⟨max N₀ N_tot, fun n hN => ?_⟩
  have hpn := hN₀ n ((le_max_left _ _).trans hN)
  have hn : N_tot ≤ n := (le_max_right _ _).trans hN
  have hn_N1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_N2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_N3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_lin : N_lin ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_10k : 10000 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_lin
  have hn_pos : 0 < n := by omega
  have hn_q : 40000 * (Fintype.card K + 10) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_lin
  have hn_δq : 40000 * (q + 10) / δ ≤ (n : ℝ) := by
    have h1 : 40000 * (q + 10) / δ ≤ (Nat.ceil (40000 * (q + 10) / δ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (40000 * (q + 10) / δ) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_lin
    exact h1.trans (by exact_mod_cast h2)
  have hn_κ : 20000 / κ ≤ (n : ℝ) := by
    have h1 : 20000 / κ ≤ (Nat.ceil (20000 / κ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (20000 / κ) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_lin
    exact h1.trans (by exact_mod_cast h2)
  have hδn_ge : 40000 * (q + 10) ≤ δ * (n : ℝ) := by
    have := (div_le_iff₀ hδ_pos).mp hn_δq; linarith
  have hκn_ge : (20000 : ℝ) ≤ κ * (n : ℝ) := by
    have := (div_le_iff₀ hκ_pos).mp hn_κ; linarith
  dsimp only
  let y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
  have hy_ge : κ * (n : ℝ) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
  have hy_le_n : y ≤ n := by
    have h1 : κ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith)
    exact_mod_cast hy_le.trans h1
  intro a ha h hh_ne hh
  rw [target_sum_eq_deg_slices ha hh]
  let D1 := (Finset.range (n + 1)).filter (fun d : ℕ => v * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ W * (n : ℝ))
  let D2 := (Finset.range (n + 1)).filter (fun d : ℕ => u * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ U * (n : ℝ))
  have hdens_lb : (1 / 3 : ℝ) ^ (Fintype.card K + 3) / ((y : ℝ) + 1) ^ 3 ≤ dswDensity K y h := by
    rw [dswDensity_eq_smallPrimes]; exact density_lower_bound hq y h
  have hdens_nn : 0 ≤ dswDensity K y h := le_trans (by positivity) hdens_lb
  have hRHS_lb : η_target * q ^ n / ((n : ℝ) + 1) ^ 5 ≤
      (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
    have hyn : (y : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show y + 1 ≤ n + 1 by omega)
    have h1 : (1 / 3 : ℝ) ^ (Fintype.card K + 3) / ((n : ℝ) + 1) ^ 5 ≤
        ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
      have hfrac : (1 / 3 : ℝ) ^ (Fintype.card K + 3) / (((y : ℝ) + 1) * (n : ℝ) ^ 2) ≤
          ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hdens_lb (by positivity : (0 : ℝ) ≤ ((y : ℝ) + 1) ^ 2)
        have hdiv_n := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
        refine le_trans ?_ hdiv_n
        have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hy1]
        exact le_refl _
      refine le_trans ?_ hfrac
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hn2_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hn_le 2
      have h13 : ((y : ℝ) + 1) * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
        calc ((y : ℝ) + 1) * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 :=
              mul_le_mul hyn hn2_le (by positivity) (by positivity)
          _ = ((n : ℝ) + 1) ^ 3 := by ring
      have h35 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 5 :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
      linarith
    calc
      η_target * q ^ n / ((n : ℝ) + 1) ^ 5
        = ((ε / 4) * q ^ n) * ((1 / 3 : ℝ) ^ (Fintype.card K + 3) / ((n : ℝ) + 1) ^ 5) := by dsimp only [η_target]; ring
      _ ≤ ((ε / 4) * q ^ n) * (((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by ring
  let D_max : ℕ := Fintype.card K + (4 * K_sieve + 6) * y
  let gap : ℕ := n / 400
  let S_cut : ℕ := ⌊(δ / 16) * (n : ℝ)⌋₊
  have hDmax_real : (D_max : ℝ) ≤ (γ / 2) * (n : ℝ) := by
    have hq_le : q ≤ (γ / 4) * (n : ℝ) := by
      have h1 : q ≤ (δ / 40000) * (n : ℝ) := by linarith
      have h2 : q ≤ (1 / 8000 : ℝ) * (n : ℝ) := by
        have : (40000 : ℝ) * q ≤ (n : ℝ) := by dsimp only [q]; exact_mod_cast (show 40000 * Fintype.card K ≤ n by omega)
        linarith
      dsimp only [γ]
      rcases min_cases (δ / 10000) (1 / 2000 : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> linarith
    have hKy_le : (4 * (K_sieve : ℝ) + 6) * (y : ℝ) ≤ (γ / 4) * (n : ℝ) := by
      have hK_mul_κ : (K_sieve : ℝ) * κ ≤ Real.sqrt κ := by
        have h1 := mul_le_mul_of_nonneg_right hK_le_inv hκ_pos.le
        have h2 : 1 / Real.sqrt κ * κ = Real.sqrt κ := by
          rw [one_div, inv_mul_eq_div, div_eq_iff hsqrtκ_pos.ne', Real.mul_self_sqrt hκ_pos.le]
        linarith
      have h1 : (4 * (K_sieve : ℝ) + 6) * (y : ℝ) ≤ (4 * (K_sieve : ℝ) + 6) * (κ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hy_le (by positivity)
      have h6κ : 6 * κ ≤ γ / 40 := by
        have hγ1 : γ ≤ 1 / 2000 := min_le_right _ _
        have hsq : (γ / 20) * (γ / 20) ≤ (1 / 40000 : ℝ) * (γ / 20) :=
          mul_le_mul_of_nonneg_right (by linarith only [hγ1]) (by positivity)
        have hsq2 : (γ / 20) ^ 2 ≤ γ / 800000 := by rw [pow_two]; linarith only [hsq]
        linarith only [hκ_γ, hsq2, hγ_pos]
      have hcoef : (4 * (K_sieve : ℝ) + 6) * κ ≤ γ / 4 := by
        have heq : (4 * (K_sieve : ℝ) + 6) * κ = 4 * ((K_sieve : ℝ) * κ) + 6 * κ := by ring
        linarith only [heq, hK_mul_κ, hsqrtκ_lt_γ, h6κ, hγ_pos]
      have h4 : (4 * (K_sieve : ℝ) + 6) * (κ * (n : ℝ)) ≤ (γ / 4) * (n : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg n)
      exact h1.trans h4
    have hcast : (D_max : ℝ) = q + (4 * (K_sieve : ℝ) + 6) * (y : ℝ) := by
      dsimp only [D_max, q]; push_cast; rfl
    linarith
  have hDmax_δ : (D_max : ℝ) ≤ (δ / 20000) * (n : ℝ) :=
    hDmax_real.trans (mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith [min_le_left (δ / 10000) (1 / 2000 : ℝ)]) (Nat.cast_nonneg n))
  have hDmax_4k : (D_max : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) :=
    hDmax_real.trans (mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith [min_le_right (δ / 10000) (1 / 2000 : ℝ)]) (Nat.cast_nonneg n))
  have hS_le : (S_cut : ℝ) ≤ (δ / 16) * (n : ℝ) := Nat.floor_le (by positivity)
  have hS_ge : (δ / 16) * (n : ℝ) - 1 < (S_cut : ℝ) := Nat.sub_one_lt_floor _
  have hsave := enough hτ hq1 hS_le
  have hτshift : 2*(D_max:ℝ) + S_cut ≤ τ*n := by
    linarith only [hS_le,hDmax_δ,mul_le_mul_of_nonneg_right hδτ (Nat.cast_nonneg n),
      mul_nonneg hτ.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hshift : 2*(D_max:ℝ) + S_cut ≤ 1/100000*n := by
    linarith only [hS_le,hDmax_δ,mul_le_mul_of_nonneg_right hδ_lim (Nat.cast_nonneg n),
      Nat.cast_nonneg (α:=ℝ) n]
  have hslice_bd : ∀ d₁ ∈ D1, ∀ d₂ ∈ D2,
      ‖((if 2 * d₁ = n then (1 / 2 : ℂ) else 1) * (if 2 * d₂ = n then (1 / 2 : ℂ) else 1)) *
          ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
            if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
              (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
            else 0‖ ≤
        ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) +
        2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) +
        Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ)) := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨hd₁r, hd₁v, hd₁W⟩ := mem_filter.mp hd₁
    obtain ⟨hd₂r, hd₂u, hd₂U⟩ := mem_filter.mp hd₂
    have hd₁_le : d₁ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd₁r)
    have hd₂_le : d₂ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd₂r)
    rw [norm_mul]
    have hw_le1 : ‖(if 2 * d₁ = n then (1 / 2 : ℂ) else 1) * (if 2 * d₂ = n then (1 / 2 : ℂ) else 1)‖ ≤ 1 := by
      rw [norm_mul]
      have h1 : ‖if 2 * d₁ = n then (1 / 2 : ℂ) else 1‖ ≤ 1 := by split_ifs <;> norm_num
      have h2 : ‖if 2 * d₂ = n then (1 / 2 : ℂ) else 1‖ ≤ 1 := by split_ifs <;> norm_num
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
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
      have h1 : S_orig = (S_orig - S_good) + (S_good - S_upper) + S_upper := by ring
      conv_lhs => rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hP1 : ‖S_orig - S_good‖ ≤ ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) :=
      drop_squareful_error hd₁_le hd₂_le ha hh_ne hh hCdiv hε₁_pos.le hdiv
    have hP2_le : ‖S_good - S_upper‖ ≤
        ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h then
            eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C)
          else 0 := by
      have hdiff_eq : S_good - S_upper =
          ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            if A₀.val ∣ J.val * C.val - h then
              ((OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)) *
                ((eventAvoidInd (F := K) y (badAt h) (J, C) - eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℝ) : ℂ)
            else 0 := by
        dsimp only [S_good, S_upper]
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun A₀ _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun C _ => ?_
        by_cases hA : A₀.val ∣ J.val * C.val - h
        · unfold eventAvoidInd
          by_cases hno : ∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P
          · rw [ite_eq_left ⟨hA, hno⟩, ite_eq_left hA, ite_eq_left hA, ite_eq_left hno, Complex.ofReal_sub, Complex.ofReal_one]; ring
          · rw [ite_eq_right (fun hc => hno hc.2), ite_eq_left hA, ite_eq_left hA, ite_eq_right hno, Complex.ofReal_sub, Complex.ofReal_zero]; ring
        · rw [ite_eq_right (fun hc => hA hc.1), ite_eq_right hA, ite_eq_right hA, sub_zero]
      rw [hdiff_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => ?_)))
      by_cases hA : A₀.val ∣ J.val * C.val - h
      · rw [ite_eq_left hA, ite_eq_left hA, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hmuA : ‖(OddTwin.moebius K A₀.val : ℂ)‖ ≤ 1 := by
          by_cases hsq : Squarefree A₀.val
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
        have hmuC : ‖(OddTwin.moebius K C.val : ℂ)‖ ≤ 1 := by
          by_cases hsq : Squarefree C.val
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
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
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hd₁_R : (17 / 50 : ℝ) * (n : ℝ) ≤ (d₁ : ℝ) ∧ (d₁ : ℝ) ≤ (11 / 20 : ℝ) * (n : ℝ) :=
      ⟨(mul_le_mul_of_nonneg_right (by linarith) hn_nn).trans hd₁v,
       hd₁W.trans (mul_le_mul_of_nonneg_right hW hn_nn)⟩
    have hd₂_R : (17 / 50 : ℝ) * (n : ℝ) ≤ (d₂ : ℝ) ∧ (d₂ : ℝ) ≤ (11 / 20 : ℝ) * (n : ℝ) :=
      ⟨(mul_le_mul_of_nonneg_right hu hn_nn).trans hd₂u,
       hd₂U.trans (mul_le_mul_of_nonneg_right (by linarith) hn_nn)⟩
    have hR₀_y : Fintype.card K + 46 * y ≤ n - d₁ := by
      have : (Fintype.card K : ℝ) + 46 * (y : ℝ) ≤ (n : ℝ) - (d₁ : ℝ) := by
        have hqR : (Fintype.card K : ℝ) ≤ (n : ℝ) / 40000 := by
          have : (40000 : ℝ) * (Fintype.card K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 40000 * Fintype.card K ≤ n by omega)
          linarith
        have hκn : κ * (n : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hκ_le1.le hn_nn
        linarith only [hqR, hκn, hy_le, hd₁_R.2]
      have hcast : ((n - d₁ : ℕ) : ℝ) = (n : ℝ) - (d₁ : ℝ) := Nat.cast_sub hd₁_le
      exact_mod_cast (show ((Fintype.card K + 46 * y : ℕ) : ℝ) ≤ ((n - d₁ : ℕ) : ℝ) by push_cast; linarith)
    have hD_d₁ : D_max ≤ d₁ := by
      have : (D_max : ℝ) ≤ (d₁ : ℝ) := by linarith
      exact_mod_cast this
    have hD_d₂ : D_max ≤ d₂ := by
      have : (D_max : ℝ) ≤ (d₂ : ℝ) := by linarith
      exact_mod_cast this
    have hD_c₀ : D_max ≤ n - d₂ := by
      have hcast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
      have : (D_max : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hgap_c₀ : gap ≤ n - d₂ := by
      have hcast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
      have h1 : (gap : ℝ) * 400 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 400
      exact_mod_cast (show (gap : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) by linarith)
    have hgap_d₂ : gap ≤ d₂ := by
      have h1 : (gap : ℝ) * 400 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 400
      exact_mod_cast (show (gap : ℝ) ≤ (d₂ : ℝ) by linarith)
    have hgap_R₀ : (n - d₁) + gap ≤ n := by
      have h1 : (gap : ℝ) * 400 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 400
      have h2 : (gap : ℝ) ≤ (d₁ : ℝ) := by linarith
      have : gap ≤ d₁ := by exact_mod_cast h2
      omega
    have hgap_half : (n - d₁) + D_max ≤ 2 * (n - (n - d₁) - gap) := by
      have h1 : (gap : ℝ) * 400 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 400
      have hsub : n - (n - d₁) = d₁ := Nat.sub_sub_self hd₁_le
      rw [hsub]
      have hgap_le_d₁ : gap ≤ d₁ := by exact_mod_cast (show (gap : ℝ) ≤ (d₁ : ℝ) by linarith)
      have hR : ((n - d₁ : ℕ) : ℝ) + (D_max : ℝ) ≤ 2 * ((d₁ : ℝ) - (gap : ℝ)) := by
        rw [Nat.cast_sub hd₁_le]; linarith
      have hR2 : (((n - d₁) + D_max : ℕ) : ℝ) ≤ ((2 * (d₁ - gap) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hgap_le_d₁]; linarith
      exact_mod_cast hR2
    have hP2 : ‖S_good - S_upper‖ ≤
        2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) :=
      hP2_le.trans (fixed_deg_unsigned_tail_bound hq hψ hd₁_le hd₂_le hK10 (le_refl _) hR₀_y
        hD_d₂ hD_c₀ hD_d₁ hgap_c₀ hgap_d₂ hgap_R₀ hgap_half hCdiv hε₁_pos.le hdiv)
    have hreg := box_region (by linarith : 1/3 ≤ u) hUv hleft hright hregion
      hn_pos hd₁v hd₁W hd₂u hd₂U
    have hoff := thicken (by omega : 100 ≤ n) hd₁_le hd₂_le hreg hshift hτshift
    have hP3 : ‖S_upper‖ ≤
        Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ)) :=
      hsig_main hq hd₁_le hd₂_le (le_refl _) hD_d₁ hD_d₂ hD_c₀ ho hpn hoff hsave ha hh
    linarith
  have hD1_card : (D1.card : ℝ) ≤ (n : ℝ) + 1 := by
    have h1 : D1.card ≤ n + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
    exact_mod_cast h1
  have hD2_card : (D2.card : ℝ) ≤ (n : ℝ) + 1 := by
    have h1 : D2.card ≤ n + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
    exact_mod_cast h1
  let B_slice : ℝ :=
    ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) +
    2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
    4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) +
    Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
      q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ))
  have hB_nn : 0 ≤ B_slice := by positivity
  have hsum_le :
      ‖∑ d₁ ∈ D1, ∑ d₂ ∈ D2,
          ((if 2 * d₁ = n then (1 / 2 : ℂ) else 1) * (if 2 * d₂ = n then (1 / 2 : ℂ) else 1)) *
            ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
              if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
              else 0‖ ≤
        ((n : ℝ) + 1) ^ 2 * B_slice := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ d₁ ∈ D1, ‖∑ d₂ ∈ D2, _‖
        ≤ ∑ d₁ ∈ D1, ∑ d₂ ∈ D2, ‖_‖ := Finset.sum_le_sum fun d₁ _ => norm_sum_le _ _
      _ ≤ ∑ _d₁ ∈ D1, ∑ _d₂ ∈ D2, B_slice := Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hslice_bd d₁ hd₁ d₂ hd₂
      _ = (D1.card : ℝ) * ((D2.card : ℝ) * B_slice) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * B_slice) :=
          mul_le_mul hD1_card (mul_le_mul_of_nonneg_right hD2_card hB_nn) (by positivity) (by positivity)
      _ = ((n : ℝ) + 1) ^ 2 * B_slice := by ring
  have hQ1 : ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y)) ≤
      (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
    refine le_trans ?_ hRHS_lb
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 5)]
    have hpow : q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) ≤ q ^ n * (q * q ^ (-((κ / 2) * (n : ℝ)))) := by
      have hcast : ((n - y : ℕ) : ℝ) = (n : ℝ) - (y : ℝ) := Nat.cast_sub hy_le_n
      have h1 : q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) = q ^ (2 * ε₁ * (n : ℝ) + ((n : ℝ) - (y : ℝ))) := by
        rw [← Real.rpow_natCast q (n - y), hcast, ← Real.rpow_add hq_pos]
      have h2 : q ^ n * (q * q ^ (-((κ / 2) * (n : ℝ)))) = q ^ ((n : ℝ) + (1 + -((κ / 2) * (n : ℝ)))) := by
        have hq1 : q * q ^ (-((κ / 2) * (n : ℝ))) = q ^ (1 + -((κ / 2) * (n : ℝ))) := by
          rw [show q * q ^ (-((κ / 2) * (n : ℝ))) = q ^ (1 : ℝ) * q ^ (-((κ / 2) * (n : ℝ))) by rw [Real.rpow_one],
            ← Real.rpow_add hq_pos]
        rw [hq1, ← Real.rpow_natCast q n, ← Real.rpow_add hq_pos]
      rw [h1, h2]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hε1 : ε₁ * (n : ℝ) ≤ (κ / 8) * (n : ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
      linarith only [hε1, hy_ge]
    have hn4 : (n : ℝ) + 4 ≤ 4 * ((n : ℝ) + 1) := by linarith
    have hdecay := hN1 n hn_N1
    calc
      ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y)) * ((n : ℝ) + 1) ^ 5
        = ((n : ℝ) + 1) ^ 7 * ((n : ℝ) + 4) * Cdiv ^ 2 * (q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y)) := by ring
      _ ≤ ((n : ℝ) + 1) ^ 7 * (4 * ((n : ℝ) + 1)) * Cdiv ^ 2 * (q ^ n * (q * q ^ (-((κ / 2) * (n : ℝ))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn4 (by positivity)) (by positivity))
            hpow (by positivity) (by positivity)
      _ = (4 * Cdiv ^ 2 * q * ((n : ℝ) + 1) ^ 8 * q ^ (-((κ / 2) * (n : ℝ)))) * q ^ n := by ring
      _ ≤ η_target * q ^ n := mul_le_mul_of_nonneg_right hdecay (by positivity)
  have hQ2 : ((n : ℝ) + 1) ^ 2 *
        (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2) ≤
      (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
    have hratio : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4 ≤ 4 / κ ^ 4 := by
      have hy1_ge : κ * (n : ℝ) ≤ (y : ℝ) + 1 := by linarith [hy_ge]
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        linarith
      have hnum : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 4 := by
        have h1 : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hn1_le 2
        calc ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = 4 * (n : ℝ) ^ 4 := by ring
      have hden : (κ * (n : ℝ)) ^ 4 ≤ ((y : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hy1_ge 4
      have hpos_den : 0 < (κ * (n : ℝ)) ^ 4 := by positivity
      calc
        ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4
          ≤ (4 * (n : ℝ) ^ 4) / (κ * (n : ℝ)) ^ 4 := div_le_div₀ (by positivity) hnum hpos_den hden
        _ = 4 / κ ^ 4 := by
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            rw [mul_pow]; field_simp [hn_ne]
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hn2_pos]
    calc
      ((n : ℝ) + 1) ^ 2 *
          (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2) *
          (n : ℝ) ^ 2
        = (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
            (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 / ((y : ℝ) + 1) ^ 4)) *
            (q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h) := by
              have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hy1]
      _ ≤ (2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * (4 / κ ^ 4)) *
            (q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
      _ ≤ (ε / 4) * (q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h) :=
          mul_le_mul_of_nonneg_right h4K_tail (by positivity)
      _ = (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h := by ring
  have hQ3 : ((n : ℝ) + 1) ^ 2 *
        (4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) ≤
      (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
    refine le_trans ?_ hRHS_lb
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 5)]
    have hpow : q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) ≤
        q ^ n * (q * q ^ (-((1 / 800 : ℝ) * (n : ℝ)))) := by
      have h1 : q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) =
          q ^ (2 * ε₁ * (n : ℝ) + (((n + 3 * D_max : ℤ) - (gap : ℤ) : ℤ) : ℝ)) := by
        rw [← Real.rpow_intCast q ((n + 3 * D_max : ℤ) - (gap : ℤ)), ← Real.rpow_add hq_pos]
      have h2 : q ^ n * (q * q ^ (-((1 / 800 : ℝ) * (n : ℝ)))) = q ^ ((n : ℝ) + (1 + -((1 / 800 : ℝ) * (n : ℝ)))) := by
        have hq1 : q * q ^ (-((1 / 800 : ℝ) * (n : ℝ))) = q ^ (1 + -((1 / 800 : ℝ) * (n : ℝ))) := by
          rw [show q * q ^ (-((1 / 800 : ℝ) * (n : ℝ))) = q ^ (1 : ℝ) * q ^ (-((1 / 800 : ℝ) * (n : ℝ))) by rw [Real.rpow_one],
            ← Real.rpow_add hq_pos]
        rw [hq1, ← Real.rpow_natCast q n, ← Real.rpow_add hq_pos]
      rw [h1, h2]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hε1 : ε₁ * (n : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)
      have hgap_ge : (n : ℝ) / 400 - 1 ≤ (gap : ℝ) := by
        have h1 : n < (gap + 1) * 400 := by dsimp only [gap]; omega
        have h2 : (n : ℝ) < ((gap : ℝ) + 1) * 400 := by exact_mod_cast h1
        linarith
      push_cast
      linarith only [hε1, hDmax_4k, hgap_ge]
    have hyn : (y : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show y + 1 ≤ n + 1 by omega)
    have hdecay := hN2 n hn_N2
    calc
      ((n : ℝ) + 1) ^ 2 * (4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) * ((n : ℝ) + 1) ^ 5
        = 4 * Cdiv ^ 2 * ((n : ℝ) + 1) ^ 7 * ((y : ℝ) + 1) *
            (q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ))) := by ring
      _ ≤ 4 * Cdiv ^ 2 * ((n : ℝ) + 1) ^ 7 * ((n : ℝ) + 1) *
            (q ^ n * (q * q ^ (-((1 / 800 : ℝ) * (n : ℝ))))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hyn (by positivity)) hpow (by positivity) (by positivity)
      _ = (4 * Cdiv ^ 2 * q * ((n : ℝ) + 1) ^ 8 * q ^ (-((1 / 800 : ℝ) * (n : ℝ)))) * q ^ n := by ring
      _ ≤ η_target * q ^ n := mul_le_mul_of_nonneg_right hdecay (by positivity)
  have hQ4 : ((n : ℝ) + 1) ^ 2 *
        (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ))) ≤
      (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
    refine le_trans ?_ hRHS_lb
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 5)]
    have hpow : q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ)) ≤
        q ^ n * (q * q ^ (-((δ / 800) * (n : ℝ)))) := by
      have h1 : q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ)) =
          q ^ (ε₀ * (n : ℝ) + (((n + 3 * D_max : ℤ) - (S_cut : ℤ) : ℤ) : ℝ)) := by
        rw [← Real.rpow_intCast q _, ← Real.rpow_add hq_pos]
      have h2 : q ^ n * (q * q ^ (-((δ / 800) * (n : ℝ)))) = q ^ ((n : ℝ) + (1 + -((δ / 800) * (n : ℝ)))) := by
        have hq1 : q * q ^ (-((δ / 800) * (n : ℝ))) = q ^ (1 + -((δ / 800) * (n : ℝ))) := by
          rw [show q * q ^ (-((δ / 800) * (n : ℝ))) = q ^ (1 : ℝ) * q ^ (-((δ / 800) * (n : ℝ))) by rw [Real.rpow_one],
            ← Real.rpow_add hq_pos]
        rw [hq1, ← Real.rpow_natCast q n, ← Real.rpow_add hq_pos]
      rw [h1, h2]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast,Int.cast_natCast]
      dsimp only [ε₀]
      linarith only [hDmax_δ,hS_ge,hδn_ge,hq3]
    have hdecay := hN3 n hn_N3
    calc
      ((n : ℝ) + 1) ^ 2 *
          (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ))) * ((n : ℝ) + 1) ^ 5
        = Csig * ((n : ℝ) + 1) ^ 8 *
            (q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ))) := by
              ring
      _ ≤ Csig * ((n : ℝ) + 1) ^ 8 * (q ^ n * (q * q ^ (-((δ / 800) * (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (Csig * q * ((n : ℝ) + 1) ^ 8 * q ^ (-((δ / 800) * (n : ℝ)))) * q ^ n := by ring
      _ ≤ η_target * q ^ n := mul_le_mul_of_nonneg_right hdecay (by positivity)
  have hsum_split : ((n : ℝ) + 1) ^ 2 * B_slice ≤
      ε * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
    dsimp only [B_slice]
    rw [mul_add, mul_add, mul_add]
    have h4 : 4 * (ε / 4 * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2) =
        ε * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by ring
    linarith only [hQ1, hQ2, hQ3, hQ4, h4]
  exact hsum_le.trans hsum_split

end
end Fruit.Box
end

/- Rectangle -/
section
open Polynomial Finset Filter
open scoped Classical
noncomputable section
namespace Fruit
open Conjectures.Goldbach.DswProp26Bridge

variable {K : Type} [Field K] [Fintype K]

lemma monics_eq (n : ℕ) : dswM K n = monics K n := by
  ext f
  rw [mem_dswM_iff,mem_monics]
  rfl

lemma upto_eq (n : ℕ) : dswUpto K n = upto K n := by
  ext f
  rw [mem_dswUpto_iff,upto_iff]

lemma density_eq (y : ℕ) (h : K[X]) : dswDensity K y h = density y h := by
  unfold dswDensity density primes
  congr 1
  rw [upto_eq]

lemma avoid_iff {P : K[X]} {y : ℕ} : dswRough K y P ↔ avoid y P := by
  simp only [dswRough,upto_eq,avoid,primes,mem_filter,and_imp]

lemma marks_agree (n : ℕ) (l r : ℝ) (P : K[X]) :
    dswZ K n l r P = complexZ n l r P := by
  simp only [dswZ,complexZ,dswMu,upto_eq]

def realSum (n y : ℕ) (a : K) (h : K[X]) (u U v W : ℝ) : ℝ :=
  ∑ F ∈ monics K n,
    let Y := C a * F + h
    if Squarefree (F*Y) ∧ (∀ P ∈ primes K y, ¬ P ∣ F*Y) then
      Z n v W F * Z n u U Y else 0

lemma realSum_eq (n y : ℕ) (a : K) (h : K[X]) (u U v W : ℝ) :
    realSum n y a h u U v W = boxSum n y a h u U v W := by
  have eq {P : Prop} {i j : Decidable P} (x z : ℝ) :
      @ite ℝ P i x z = @ite ℝ P j x z := by rw [Subsingleton.elim i j]
  refine sum_congr rfl fun F _ => ?_
  exact eq _ _

lemma rectangle (ho : Odd (Fintype.card K))
    {τ : ℝ} (hτ : 0 < τ) (hprog : ∀ᶠ n in atTop, onWindow K τ n) (u U v W : ℝ)
    (_hu : 1/3 ≤ u) (huU : u < U) (hUv : U < v) (hvW : v < W)
    (hl : W ≤ 4*u-1) (hr : 5*W+2*U ≤ 3)
    (hregion : (1087 ≤ q K ∧ 3/8 ≤ v) ∨ (q K = 625 ∧ 1 ≤ 5*v-3*U))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : K[X], h ≠ 0 →
      (h - C (1-a) * X ^ n).natDegree < n →
      |realSum n ⌊κ*n⌋₊ a h u U v W| ≤
        ε * q K ^ n * (((⌊κ*n⌋₊:ℕ):ℝ)+1)^2 * density ⌊κ*n⌋₊ h / (n:ℝ)^2 := by
  have hp : 3 ≤ ringChar K := by
    have h2 := (CharP.char_is_prime K (ringChar K)).two_le
    have hn := Nat.odd_iff.mp ho
    have he := FiniteField.even_card_iff_char_two (F := K)
    omega
  have hW : W < 1/2 := by linarith
  have hU : U < 1/2 := by linarith
  have hu' : 17/50 ≤ u := by rcases hregion with h | h <;> linarith [h.2]
  obtain ⟨k,hk,hκ⟩ := Box.box K (ringChar K) hp ho hτ hprog u U v W
    hu' huU hUv.le hvW (by linarith) hl hr hregion ε hε
  refine ⟨k,hk,fun κ hpos hsmall => ?_⟩
  obtain ⟨N,hN⟩ := hκ κ hpos hsmall
  refine ⟨N+1,?_⟩
  intro n hn a ha h hh hd
  have hv : h - C (1-a) * X ^ n ∈ dswV K n := by
    rw [mem_dswV_iff]
    exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hd))
  have H := hN n (by omega) a ha h hh hv
  rw [realSum_eq,← Real.norm_eq_abs,← Complex.norm_real,boxSum_cast (by omega) _ a h hU hW]
  simpa only [density_eq,monics_eq,marks_agree,avoid_iff,q] using H

end Fruit
end
end

/- LargeReduction -/
section
open scoped Classical
namespace Fruit

theorem large_of_shortBound
    (h : ∀ (K : Type) [Field K] [Fintype K], 5 ≤ ringChar K → 1087 ≤ q K → shortBound K) : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    5 ≤ ringChar K → 1087 ≤ q →
    ∀ u U₁ v W : ℝ, 1/3 ≤ u → u < U₁ → U₁ < v → v < W →
      W ≤ 4*u-1 → 5*W+2*U₁ ≤ 3 → 3/8 ≤ v →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n →
    let y := ⌊κ*n⌋₊
    let primes := (U y).filter Irreducible
    let V := ∏ P ∈ primes, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    let Z := fun (l r : ℝ) (F : Polynomial K) =>
      ∑ d ∈ (Finset.range (n+1)).filter (fun (d : ℕ) => l*n ≤ (d : ℝ) ∧ (d : ℝ) ≤ r*n), G d F
    |∑ F ∈ M n,
      let Y := Polynomial.C a * F + h
      if Squarefree (F*Y) ∧ (∀ P ∈ primes, ¬ P ∣ F*Y) then Z v W F * Z u U₁ Y else 0| ≤
      ε * q^n * ((y : ℝ)+1)^2 * V / (n : ℝ)^2) := by
  classical
  intro K _ _ q' M U mu G hp hq u U₁ v W hu huU hUv hvW hl hr hb
  have he : 1087 ≤ Fintype.card K := by
    change 1087 ≤ (Fintype.card K:ℝ) at hq
    exact_mod_cast hq
  have ho := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (F:=K) (by omega))
  have hw := transfer ho (.inl he) (h K hp hq)
  exact rectangle ho (τ:=1/100000) (by norm_num) hw u U₁ v W hu huU hUv hvW hl hr (.inl ⟨hq,hb⟩)

end Fruit
end

/- SpecialReduction -/
section
open scoped Classical
namespace Fruit

theorem special_of_shortBound
    (h : ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 625 → shortBound K) : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    q = 625 →
    ∀ u U₁ v W : ℝ, 1/3 ≤ u → u < U₁ → U₁ < v → v < W →
      W ≤ 4*u-1 → 5*W+2*U₁ ≤ 3 → 1 ≤ 5*v-3*U₁ →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n →
    let y := ⌊κ*n⌋₊
    let primes := (U y).filter Irreducible
    let V := ∏ P ∈ primes, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    let Z := fun (l r : ℝ) (F : Polynomial K) =>
      ∑ d ∈ (Finset.range (n+1)).filter (fun (d : ℕ) => l*n ≤ (d : ℝ) ∧ (d : ℝ) ≤ r*n), G d F
    |∑ F ∈ M n,
      let Y := Polynomial.C a * F + h
      if Squarefree (F*Y) ∧ (∀ P ∈ primes, ¬ P ∣ F*Y) then Z v W F * Z u U₁ Y else 0| ≤
      ε * q^n * ((y : ℝ)+1)^2 * V / (n : ℝ)^2) := by
  classical
  intro K _ _ q' M U mu G hq u U₁ v W hu huU hUv hvW hl hr hb
  have he : Fintype.card K = 625 := by
    change (Fintype.card K:ℝ) = 625 at hq
    exact_mod_cast hq
  have ho : Odd (Fintype.card K) := by rw [he]; decide
  have hw := transfer ho (.inr he) (h K he)
  exact rectangle ho (τ:=1/100000) (by norm_num) hw u U₁ v W hu huU hUv hvW hl hr (.inr ⟨hq,hb⟩)

end Fruit
end

/- WindowLink -/
section
open Filter
open scoped Classical
namespace Fruit

def PerturbedSawinSum : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    let phi := fun g : Polynomial K => ((M g.natDegree).filter (fun Y => IsCoprime Y g)).card
    let mean := fun (n d : ℕ) (g : Polynomial K) =>
      (∑ Y ∈ (M n).filter (fun Y => IsCoprime Y g), G d Y) / (phi g : ℝ)
    let prog := fun (n d : ℕ) (g a : Polynomial K) =>
      ∑ Y ∈ (M n).filter (fun Y => g ∣ Y - a), G d Y
    q = 625 → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ u v : ℝ, 1/3 ≤ u → u ≤ v → v ≤ 4*u-1 → 5*v+2*u ≤ 3 → 1 ≤ 5*v-3*u →
    ∀ r d m : ℕ, 2 ≤ m → m ≤ r → d < m →
    |(r : ℝ) - n| ≤ δ*n → |(d : ℝ) - u*n| ≤ δ*n → |(m : ℝ) - (1-v)*n| ≤ δ*n →
    ∀ g ∈ M m, Squarefree g → ∀ a : Polynomial K, IsCoprime a g →
      |prog r d g a| ≤ q^(r-m) * Real.exp (-(n : ℝ)/100))

lemma window_of_perturbed (H : PerturbedSawinSum)
    {K : Type} [Field K] [Fintype K] (hq : q K = 625) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n in atTop, onWindow K τ n := by
  obtain ⟨τ,hτ,N,hN⟩ := H K hq
  refine ⟨τ,hτ,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn r d m hnear g hg hs a ha
  obtain ⟨hm,hr,hd,u,v,⟨hu,hv,hl,hb,hcase⟩,hn₁,hn₂,hn₃⟩ := hnear
  have h₅ : 1 ≤ 5*v-3*u := by
    rcases hcase with h | h
    · linarith [h.1]
    · exact h.2
  rw [exponent,ite_eq_left hq,show -(n:ℝ)*(1/100) = -(n:ℝ)/100 by ring]
  exact hN n hn u v hu hv hl hb h₅ r d m hm hr hd hn₁ hn₂ hn₃ g hg hs a ha

end Fruit
end

/- SpecialLink -/
section
open scoped Classical
namespace Fruit

theorem special_of_perturbed (H : PerturbedSawinSum) : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    q = 625 →
    ∀ u U₁ v W : ℝ, 1/3 ≤ u → u < U₁ → U₁ < v → v < W →
      W ≤ 4*u-1 → 5*W+2*U₁ ≤ 3 → 1 ≤ 5*v-3*U₁ →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n →
    let y := ⌊κ*n⌋₊
    let primes := (U y).filter Irreducible
    let V := ∏ P ∈ primes, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    let Z := fun (l r : ℝ) (F : Polynomial K) =>
      ∑ d ∈ (Finset.range (n+1)).filter (fun (d : ℕ) => l*n ≤ (d : ℝ) ∧ (d : ℝ) ≤ r*n), G d F
    |∑ F ∈ M n,
      let Y := Polynomial.C a * F + h
      if Squarefree (F*Y) ∧ (∀ P ∈ primes, ¬ P ∣ F*Y) then Z v W F * Z u U₁ Y else 0| ≤
      ε * q^n * ((y : ℝ)+1)^2 * V / (n : ℝ)^2) := by
  classical
  intro K _ _ q' M U mu G hq u U₁ v W hu huU hUv hvW hl hr hb
  have he : Fintype.card K = 625 := by
    change (Fintype.card K:ℝ) = 625 at hq
    exact_mod_cast hq
  have ho : Odd (Fintype.card K) := by rw [he]; decide
  obtain ⟨τ,hτ,hw⟩ := window_of_perturbed H (K:=K) hq
  exact rectangle ho hτ hw u U₁ v W hu huU hUv hvW hl hr (.inr ⟨hq,hb⟩)

end Fruit
end

/- PerturbedReduction -/
section
open Filter
open scoped Classical
namespace Fruit

theorem perturbed_of_shortBound
    (h : ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 625 → shortBound K) : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    let phi := fun g : Polynomial K => ((M g.natDegree).filter (fun Y => IsCoprime Y g)).card
    let mean := fun (n d : ℕ) (g : Polynomial K) =>
      (∑ Y ∈ (M n).filter (fun Y => IsCoprime Y g), G d Y) / (phi g : ℝ)
    let prog := fun (n d : ℕ) (g a : Polynomial K) =>
      ∑ Y ∈ (M n).filter (fun Y => g ∣ Y - a), G d Y
    q = 625 → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ u v : ℝ, 1/3 ≤ u → u ≤ v → v ≤ 4*u-1 → 5*v+2*u ≤ 3 → 1 ≤ 5*v-3*u →
    ∀ r d m : ℕ, 2 ≤ m → m ≤ r → d < m →
    |(r : ℝ) - n| ≤ δ*n → |(d : ℝ) - u*n| ≤ δ*n → |(m : ℝ) - (1-v)*n| ≤ δ*n →
    ∀ g ∈ M m, Squarefree g → ∀ a : Polynomial K, IsCoprime a g →
      |prog r d g a| ≤ q^(r-m) * Real.exp (-(n : ℝ)/100)) := by
  classical
  intro K _ _ q' M U mu G phi mean' prog hq
  have hcard : Fintype.card K = 625 := by
    change (Fintype.card K:ℝ) = 625 at hq
    exact_mod_cast hq
  have ho : Odd (Fintype.card K) := by rw [hcard]; decide
  obtain ⟨N,hN⟩ := eventually_atTop.1 (transfer ho (.inr hcard) (h K hcard))
  refine ⟨1/100000,by norm_num,N,?_⟩
  intro n hn u v hu hv h₁ h₂ h₃ r d m hm hmr hd hr he hg g hgm hsq a ha
  have hw : window (q K) n r d m :=
    ⟨hm,hmr,hd,u,v,⟨hu,hv,h₁,h₂,.inr ⟨hq,h₃⟩⟩,hr,he,hg⟩
  have hfinal := hN n hn r d m hw g hgm hsq a ha
  rw [exponent,ite_eq_left (show q K = 625 from hq),
    show -(n:ℝ) * (1/100) = -(n:ℝ)/100 by ring] at hfinal
  exact hfinal

end Fruit
end

/- Consequences -/
section
open scoped Classical
namespace Fruit

def LargeResidualBox : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    5 ≤ ringChar K → 1087 ≤ q →
    ∀ u U₁ v W : ℝ, 1/3 ≤ u → u < U₁ → U₁ < v → v < W →
      W ≤ 4*u-1 → 5*W+2*U₁ ≤ 3 → 3/8 ≤ v →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n →
    let y := ⌊κ*n⌋₊
    let primes := (U y).filter Irreducible
    let V := ∏ P ∈ primes, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    let Z := fun (l r : ℝ) (F : Polynomial K) =>
      ∑ d ∈ (Finset.range (n+1)).filter (fun (d : ℕ) => l*n ≤ (d : ℝ) ∧ (d : ℝ) ≤ r*n), G d F
    |∑ F ∈ M n,
      let Y := Polynomial.C a * F + h
      if Squarefree (F*Y) ∧ (∀ P ∈ primes, ¬ P ∣ F*Y) then Z v W F * Z u U₁ Y else 0| ≤
      ε * q^n * ((y : ℝ)+1)^2 * V / (n : ℝ)^2)

def SpecialResidualBox : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    q = 625 →
    ∀ u U₁ v W : ℝ, 1/3 ≤ u → u < U₁ → U₁ < v → v < W →
      W ≤ 4*u-1 → 5*W+2*U₁ ≤ 3 → 1 ≤ 5*v-3*U₁ →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n →
    let y := ⌊κ*n⌋₊
    let primes := (U y).filter Irreducible
    let V := ∏ P ∈ primes, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    let Z := fun (l r : ℝ) (F : Polynomial K) =>
      ∑ d ∈ (Finset.range (n+1)).filter (fun (d : ℕ) => l*n ≤ (d : ℝ) ∧ (d : ℝ) ≤ r*n), G d F
    |∑ F ∈ M n,
      let Y := Polynomial.C a * F + h
      if Squarefree (F*Y) ∧ (∀ P ∈ primes, ¬ P ∣ F*Y) then Z v W F * Z u U₁ Y else 0| ≤
      ε * q^n * ((y : ℝ)+1)^2 * V / (n : ℝ)^2)

theorem all_of_odd
    (H : ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) → shortBound K) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum := by
  have hp : PerturbedSawinSum :=
    perturbed_of_shortBound (fun K _ _ he => H K (by rw [he]; decide))
  refine ⟨large_of_shortBound ?_, special_of_perturbed hp, hp⟩
  intro K _ _ hc _
  exact H K (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (F:=K) (by omega)))

theorem all_of_gamma (H : GammaProgression) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  all_of_odd (fun _ _ _ ho => of_gamma H ho)

theorem all_of_positive (H : PositiveMarkFiber) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  all_of_odd (fun _ _ _ ho => of_positive H ho)

end Fruit
end
