import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Sieve
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.AnalyticCore
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.SignedMain
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge01
import Mathlib.Tactic

/-
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
Released under the MIT License (Proposition 2.6 rectangle assembly:
unsigned sieve tail, signed four-margin bound, and final theorem).
-/

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26SignedMain Conjectures.Goldbach.DswProp26Bridge

namespace Conjectures.Goldbach.DswProp26Bridge02

noncomputable section

variable {K : Type} [Field K] [Fintype K]

/-! ## Section 1: Elementary Algebraic & Decay Helpers -/

private theorem two_pow_card_factorSet_le_monicDivisors {Q : K[X]} (hQm : Q.Monic) :
    (2 : ℝ) ^ (factorSet Q).card ≤ ((monicDivisors Q).card : ℝ) := by
  have hQne : Q ≠ 0 := hQm.ne_zero
  have hnat : 2 ^ (factorSet Q).card ≤ (monicDivisors Q).card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun S => ∏ P ∈ S, P) ?_ ?_
    · intro S hS
      have hSsub : S ⊆ factorSet Q := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
      have hSm : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic _ _ fun P hP =>
        ((mem_factorSet hQne).mp (hSsub hP)).2.1
      have hcop : (S : Set K[X]).Pairwise IsCoprime := by
        intro P hP P' hP' hne
        have h1 := (mem_factorSet hQne).mp (hSsub (Finset.mem_coe.mp hP))
        have h2 := (mem_factorSet hQne).mp (hSsub (Finset.mem_coe.mp hP'))
        exact h1.1.coprime_iff_not_dvd.mpr fun hd =>
          hne (Polynomial.eq_of_monic_of_associated h1.2.1 h2.2.1 (h1.1.associated_of_dvd h2.1 hd))
      have hSdvd : (∏ P ∈ S, P) ∣ Q :=
        Finset.prod_dvd_of_coprime hcop fun P hP => ((mem_factorSet hQne).mp (hSsub hP)).2.2
      exact Finset.mem_coe.mpr ((mem_monicDivisors_iff hQne).mpr ⟨hSm, hSdvd⟩)
    · intro S₁ h₁ S₂ h₂ heq
      have hS₁ : S₁ ⊆ factorSet Q := Finset.mem_powerset.mp (Finset.mem_coe.mp h₁)
      have hS₂ : S₂ ⊆ factorSet Q := Finset.mem_powerset.mp (Finset.mem_coe.mp h₂)
      have hfac : ∀ S ⊆ factorSet Q, ∀ P, P ∈ S ↔ (P.Monic ∧ Irreducible P ∧ P ∣ ∏ R ∈ S, R) := by
        intro S hS P
        constructor
        · intro hPS
          have hPinfo := (mem_factorSet hQne).mp (hS hPS)
          exact ⟨hPinfo.2.1, hPinfo.1, Finset.dvd_prod_of_mem _ hPS⟩
        · rintro ⟨hPm, hPi, hPd⟩
          have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
          have hind : ∀ T : Finset K[X], P ∣ ∏ R ∈ T, R → ∃ R ∈ T, P ∣ R := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro hd; rw [Finset.prod_empty] at hd; exact absurd (isUnit_of_dvd_one hd) hPi.not_isUnit
            | insert a T haT ih =>
              intro hd; rw [Finset.prod_insert haT] at hd
              rcases hPp.dvd_or_dvd hd with h1 | h2
              · exact ⟨a, mem_insert_self a T, h1⟩
              · obtain ⟨R, hRT, hPR⟩ := ih h2; exact ⟨R, mem_insert_of_mem hRT, hPR⟩
          obtain ⟨R, hRS, hPR⟩ := hind S hPd
          have hRinfo := (mem_factorSet hQne).mp (hS hRS)
          have hEq : P = R := Polynomial.eq_of_monic_of_associated hPm hRinfo.2.1
            (hPi.associated_of_dvd hRinfo.1 hPR)
          exact hEq ▸ hRS
      dsimp only at heq
      ext P
      rw [hfac S₁ hS₁ P, hfac S₂ hS₂ P, heq]
  exact_mod_cast hnat

private theorem squarefree_mul_of_isCoprime {A B : K[X]} (hA : Squarefree A) (hB : Squarefree B)
    (hcop : IsCoprime A B) : Squarefree (A * B) := by
  have hAne : A ≠ 0 := hA.ne_zero
  have hBne : B ≠ 0 := hB.ne_zero
  intro r hr
  by_contra hru
  have hrne : r ≠ 0 := fun h0 => mul_ne_zero hAne hBne (zero_dvd_iff.mp (by rw [h0, zero_mul] at hr; exact hr))
  obtain ⟨q, hqi, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hru hrne
  have hqp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi
  have hq2 : q * q ∣ A * B := (mul_dvd_mul hqr hqr).trans hr
  rcases hqp.dvd_or_dvd ((dvd_mul_right q q).trans hq2) with hqA | hqB
  · have hqnd : ¬ q ∣ B := fun hqB => hqi.not_isUnit (hcop.isUnit_of_dvd' hqA hqB)
    have hcop_q2B : IsCoprime (q * q) B :=
      (hqi.coprime_iff_not_dvd.mpr hqnd).mul_left (hqi.coprime_iff_not_dvd.mpr hqnd)
    exact hqi.not_isUnit (hA q (hcop_q2B.dvd_of_dvd_mul_right hq2))
  · have hqnd : ¬ q ∣ A := fun hqA => hqi.not_isUnit (hcop.isUnit_of_dvd' hqA hqB)
    have hcop_q2A : IsCoprime (q * q) A :=
      (hqi.coprime_iff_not_dvd.mpr hqnd).mul_left (hqi.coprime_iff_not_dvd.mpr hqnd)
    exact hqi.not_isUnit (hB q (hcop_q2A.dvd_of_dvd_mul_left hq2))

private theorem factorSet_mul_disjoint {A B : K[X]} (hAm : A.Monic) (hBm : B.Monic)
    (hcop : IsCoprime A B) :
    factorSet (A * B) = factorSet A ∪ factorSet B ∧ Disjoint (factorSet A) (factorSet B) := by
  have hABne : A * B ≠ 0 := mul_ne_zero hAm.ne_zero hBm.ne_zero
  constructor
  · ext P
    rw [mem_factorSet hABne, mem_union, mem_factorSet hAm.ne_zero, mem_factorSet hBm.ne_zero]
    constructor
    · rintro ⟨hPi, hPm, hPd⟩
      have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
      rcases hPp.dvd_or_dvd hPd with hPA | hPB
      · exact Or.inl ⟨hPi, hPm, hPA⟩
      · exact Or.inr ⟨hPi, hPm, hPB⟩
    · rintro (⟨hPi, hPm, hPA⟩ | ⟨hPi, hPm, hPB⟩)
      · exact ⟨hPi, hPm, hPA.trans (dvd_mul_right A B)⟩
      · exact ⟨hPi, hPm, hPB.trans (dvd_mul_left B A)⟩
  · rw [Finset.disjoint_left]
    intro P hPA hPB
    have h1 := (mem_factorSet hAm.ne_zero).mp hPA
    have h2 := (mem_factorSet hBm.ne_zero).mp hPB
    exact h1.1.not_isUnit (hcop.isUnit_of_dvd' h1.2.2 h2.2.2)

private theorem moebius_mul_coprime_split {D₀ C' : K[X]} (hD₀sq : Squarefree D₀) :
    (OddTwin.moebius K (D₀ * C') : ℂ) =
      (OddTwin.moebius K D₀ : ℂ) * (if IsCoprime C' D₀ then (OddTwin.moebius K C' : ℂ) else 0) := by
  by_cases hcop : IsCoprime C' D₀
  · rw [if_pos hcop]
    by_cases hCsq : Squarefree C'
    · have hsq : Squarefree (D₀ * C') := squarefree_mul_of_isCoprime hD₀sq hCsq hcop.symm
      have hmul : OddTwin.moebius K (D₀ * C') = OddTwin.moebius K D₀ * OddTwin.moebius K C' := by
        unfold OddTwin.moebius
        rw [hsq.moebius_eq, hD₀sq.moebius_eq, hCsq.moebius_eq, ← pow_add]
        congr 1
        have hne1 : D₀ ≠ 0 := hD₀sq.ne_zero
        have hne2 : C' ≠ 0 := hCsq.ne_zero
        have hnf : ∀ f : K[X], (UniqueFactorizationMonoid.factors f).card =
            (UniqueFactorizationMonoid.normalizedFactors f).card := fun f => by
          simp [UniqueFactorizationMonoid.normalizedFactors]
        rw [hnf, hnf, hnf, UniqueFactorizationMonoid.normalizedFactors_mul hne1 hne2, Multiset.card_add]
      rw [hmul]; push_cast; rfl
    · have hnsq : ¬ Squarefree (D₀ * C') := fun h => hCsq (h.squarefree_of_dvd (dvd_mul_left C' D₀))
      simp [hCsq, hnsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
  · rw [if_neg hcop, mul_zero]
    have hnsq : ¬ Squarefree (D₀ * C') := by
      intro hsq
      apply hcop
      have hg_nu : IsUnit (EuclideanDomain.gcd C' D₀) := by
        have hgd : EuclideanDomain.gcd C' D₀ * EuclideanDomain.gcd C' D₀ ∣ D₀ * C' := by
          rw [mul_comm D₀ C']
          exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left C' D₀) (EuclideanDomain.gcd_dvd_right C' D₀)
        exact hsq _ hgd
      obtain ⟨u, hu⟩ := hg_nu
      refine ⟨EuclideanDomain.gcdA C' D₀ * (u⁻¹ : K[X]ˣ), EuclideanDomain.gcdB C' D₀ * (u⁻¹ : K[X]ˣ), ?_⟩
      calc
        EuclideanDomain.gcdA C' D₀ * ↑u⁻¹ * C' + EuclideanDomain.gcdB C' D₀ * ↑u⁻¹ * D₀
          = (C' * EuclideanDomain.gcdA C' D₀ + D₀ * EuclideanDomain.gcdB C' D₀) * ↑u⁻¹ := by ring
        _ = EuclideanDomain.gcd C' D₀ * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = ↑u * ↑u⁻¹ := by rw [hu]
        _ = 1 := u.mul_inv
    simp [hnsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]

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

/-! ## Section 2: Fixed-Degree Unsigned Sieve Tail Bound -/

set_option maxHeartbeats 1200000 in
theorem fixed_deg_unsigned_tail_bound (hq : 3 ≤ Fintype.card K) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1)
    {n y d₁ d₂ K_sieve D_max gap : ℕ}
    (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
    (hK : 10 ≤ K_sieve) (hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
    (hR₀_y : Fintype.card K + 46 * y ≤ n - d₁)
    (hD_d₂ : D_max ≤ d₂) (hD_c₀ : D_max ≤ n - d₂) (hD_d₁ : D_max ≤ d₁)
    (hgap_c₀ : gap ≤ n - d₂) (hgap_d₂ : gap ≤ d₂)
    (hgap_R₀ : (n - d₁) + gap ≤ n)
    (hgap_half : (n - d₁) + D_max ≤ 2 * (n - (n - d₁) - gap))
    {h : K[X]}
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv) (hε₁ : 0 ≤ ε₁)
    (hdiv : ∀ f : K[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let R₀ := n - d₁
    let c₀ := n - d₂
    (∑ A₀ ∈ A0Good K R₀ y h,
      ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if A₀.val ∣ J.val * C.val - h then
          eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C)
        else 0) ≤
      2 * Real.exp (4 * (Fintype.card K : ℝ)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
          (Fintype.card K : ℝ) ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
          (Fintype.card K : ℝ) ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) := by
  dsimp only
  let R₀ := n - d₁
  let c₀ := n - d₂
  let q : ℝ := Fintype.card K
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hR₀_le_n : R₀ ≤ n := Nat.sub_le n d₁
  -- Per-`A₀` sieve tail bound via `dyadic_event_sieve_upper_tail`.
  let ε_abs : ℝ := 2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (2 * D_max) * q ^ (n - R₀ - gap)
  have hε_nn : 0 ≤ ε_abs := by positivity
  have hA0_bound : ∀ A₀ ∈ A0Good K R₀ y h,
      (∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if A₀.val ∣ J.val * C.val - h then
          eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C)
        else 0) ≤
        q ^ (n - R₀) * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) +
          2 * ((y : ℝ) + 1) * q ^ D_max * ε_abs := by
    intro A₀ hA₀
    obtain ⟨_, hA₀sq, hA₀sm, hA₀h⟩ := mem_filter.mp hA₀
    let Ω : Finset (OddTwin.M K d₂ × OddTwin.M K c₀) :=
      (Finset.univ : Finset (OddTwin.M K d₂ × OddTwin.M K c₀)).filter (fun p => A₀.val ∣ p.1.val * p.2.val - h)
    have hΩ_eq :
        (∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            if A₀.val ∣ J.val * C.val - h then
              eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C)
            else 0) =
          ∑ p ∈ Ω, (eventUpperInd (F := K) y K_sieve (badAt h) p - eventAvoidInd (F := K) y (badAt h) p) := by
      dsimp only [Ω]; rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hΩ_eq]
    let eulerA₀ : ℝ := ∏ P ∈ factorSet A₀.val, (1 - (q ^ P.natDegree)⁻¹)
    have heulerA₀_bounds : 0 ≤ eulerA₀ ∧ eulerA₀ ≤ 1 := by
      constructor
      · refine Finset.prod_nonneg fun P hP => ?_
        have hPd := ((mem_factorSet A₀.2.1.ne_zero).mp hP).1.natDegree_pos
        have h1 : (1 : ℝ) ≤ q ^ P.natDegree := one_le_pow₀ hq_ge1
        linarith [inv_le_one_of_one_le₀ h1]
      · refine Finset.prod_le_one₀ (fun P hP => ?_) (fun P _ => ?_)
        · have h1 : (1 : ℝ) ≤ q ^ P.natDegree := one_le_pow₀ hq_ge1
          linarith [inv_le_one_of_one_le₀ h1]
        · linarith [show (0 : ℝ) ≤ (q ^ P.natDegree)⁻¹ by positivity]
    let M_W : ℝ := q ^ (n - R₀) * eulerA₀
    have hMW0 : 0 ≤ M_W := mul_nonneg (by positivity) heulerA₀_bounds.1
    have hMW_le : M_W ≤ q ^ (n - R₀) := by
      calc M_W = q ^ (n - R₀) * eulerA₀ := rfl
        _ ≤ q ^ (n - R₀) * 1 := mul_le_mul_of_nonneg_left heulerA₀_bounds.2 (by positivity)
        _ = q ^ (n - R₀) := mul_one _
    have hu0 : ∀ P ∈ smallPrimes (F := K) y, 0 ≤ hitProb K h P := fun P hP => (hitProb_bounds hq hP).1
    have hu1 : ∀ P ∈ smallPrimes (F := K) y, hitProb K h P ≤ 1 := fun P hP => (hitProb_bounds hq hP).2.1
    have hu2 : ∀ P ∈ smallPrimes (F := K) y, 2 ≤ P.natDegree →
        hitProb K h P ≤ 3 / (Fintype.card K : ℝ) ^ P.natDegree := fun P hP => (hitProb_bounds hq hP).2.2
    -- Prove the AP approximation for every `L ⊆ smallPrimes y` with `deg(∏ L) ≤ D_max`!
    have hAP : ∀ L ⊆ smallPrimes (F := K) y, (∏ P ∈ L, P).natDegree ≤ D_max →
        |(∑ p ∈ Ω, if ∀ P ∈ L, badAt h p P then (1 : ℝ) else 0) - M_W * ∏ P ∈ L, hitProb K h P| ≤ ε_abs := by
      intro L hLsub hLdeg
      have hLHS_exp :
          (∑ p ∈ Ω, if ∀ P ∈ L, badAt h p P then (1 : ℝ) else 0) =
            ∑ f ∈ L.pi (primeChoices h), (∏ P ∈ L.attach, choiceSign (f P.1 P.2)) *
              ∑ p ∈ Ω, if tripleD0 L f ∣ p.2.val ∧ tripleD0' L f ∣ p.1.val ∧
                  tripleW0 L f ∣ p.1.val * p.2.val - h then (1 : ℝ) else 0 := by
        rw [Finset.sum_congr rfl fun p _ => prod_badAt_eq_sum_triples hLsub h p, Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
      have hRHS_exp :
          M_W * (∏ P ∈ L, hitProb K h P) =
            ∑ f ∈ L.pi (primeChoices h), (∏ P ∈ L.attach, choiceSign (f P.1 P.2)) *
              (M_W * ∏ P ∈ L.attach, choiceProb K P.1 (f P.1 P.2)) := by
        rw [prod_hitProb_eq_sum_pi h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [hLHS_exp, hRHS_exp, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hf_err : ∀ f ∈ L.pi (primeChoices h),
          |(∏ P ∈ L.attach, choiceSign (f P.1 P.2)) *
              (∑ p ∈ Ω, if tripleD0 L f ∣ p.2.val ∧ tripleD0' L f ∣ p.1.val ∧
                  tripleW0 L f ∣ p.1.val * p.2.val - h then (1 : ℝ) else 0) -
            (∏ P ∈ L.attach, choiceSign (f P.1 P.2)) *
              (M_W * ∏ P ∈ L.attach, choiceProb K P.1 (f P.1 P.2))| ≤
            2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap) := by
        intro f hf
        rw [← mul_sub, abs_mul]
        have hsgn : |∏ P ∈ L.attach, choiceSign (f P.1 P.2)| = 1 := by
          rw [Finset.abs_prod]
          exact Finset.prod_eq_one fun P _ => by unfold choiceSign; split_ifs <;> norm_num
        rw [hsgn, one_mul]
        let D₀ := tripleD0 L f
        let D₀' := tripleD0' L f
        let W₀ := tripleW0 L f
        let T₀ := D₀ * D₀'
        have hD₀m : D₀.Monic := tripleD0_monic hLsub f
        have hD₀'m : D₀'.Monic := tripleD0'_monic hLsub f
        have hW₀m : W₀.Monic := tripleW0_monic hLsub f
        have hW₀sq : Squarefree W₀ := tripleW0_squarefree hLsub f
        have hD₀deg : D₀.natDegree ≤ D_max := (tripleD0_natDegree_le hLsub f).trans hLdeg
        have hD₀'deg : D₀'.natDegree ≤ D_max := (tripleD0'_natDegree_le hLsub f).trans hLdeg
        have hW₀deg : W₀.natDegree ≤ D_max := (tripleW0_natDegree_le hLsub f).trans hLdeg
        have hW₀A₀ : IsCoprime W₀ A₀.val := tripleW0_isCoprime_of_smallAvoid hLsub f hA₀sm
        have hA₀W₀ : IsCoprime A₀.val W₀ := hW₀A₀.symm
        let R' := R₀ + W₀.natDegree
        let d_J := d₂ - D₀'.natDegree
        let c' := c₀ - D₀.natDegree
        let Q : OddTwin.M K R' := ⟨A₀.val * W₀, A₀.2.1.mul hW₀m,
          by rw [A₀.2.1.natDegree_mul hW₀m, A₀.2.2]⟩
        have hQsq : Squarefree Q.val := squarefree_mul_of_isCoprime hA₀sq hW₀sq hA₀W₀
        have hT₀A₀ : IsCoprime T₀ A₀.val := by
          refine IsCoprime.mul_left ?_ ?_
          · unfold D₀ tripleD0
            exact IsCoprime.prod_left fun P _ =>
              (mem_smallPrimes.mp (hLsub P.2)).2.1.coprime_iff_not_dvd.mpr (hA₀sm P.1 (hLsub P.2))
          · unfold D₀' tripleD0'
            exact IsCoprime.prod_left fun P _ =>
              (mem_smallPrimes.mp (hLsub P.2)).2.1.coprime_iff_not_dvd.mpr (hA₀sm P.1 (hLsub P.2))
        have hT₀Q : IsCoprime T₀ Q.val := hT₀A₀.mul_right (tripleW0_isCoprime_D0_mul_D0' hLsub f).symm
        have hhQ : IsCoprime h Q.val := hA₀h.symm.mul_right (tripleW0_isCoprime_h hLsub hf).symm
        -- Rewrite the inner `Ω` sum into the factored `(J', C')` congruence sum!
        have hfact_sum :
            (∑ p ∈ Ω, if D₀ ∣ p.2.val ∧ D₀' ∣ p.1.val ∧ W₀ ∣ p.1.val * p.2.val - h then (1 : ℝ) else 0) =
              ∑ J' : OddTwin.M K d_J, ∑ C' : OddTwin.M K c',
                if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0 := by
          have hL1 : (∑ p ∈ Ω, if D₀ ∣ p.2.val ∧ D₀' ∣ p.1.val ∧ W₀ ∣ p.1.val * p.2.val - h then (1 : ℝ) else 0) =
              ((Ω.filter (fun p => D₀ ∣ p.2.val ∧ D₀' ∣ p.1.val ∧ W₀ ∣ p.1.val * p.2.val - h)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hR1 : (∑ J' : OddTwin.M K d_J, ∑ C' : OddTwin.M K c',
                if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) =
              ((((Finset.univ : Finset (OddTwin.M K d_J × OddTwin.M K c')).filter
                  (fun p => Q.val ∣ T₀ * p.1.val * p.2.val - h)).card) : ℝ) := by
            have hprod : (∑ J' : OddTwin.M K d_J, ∑ C' : OddTwin.M K c',
                  if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) =
                ∑ p : OddTwin.M K d_J × OddTwin.M K c',
                  if Q.val ∣ T₀ * p.1.val * p.2.val - h then (1 : ℝ) else 0 :=
              (Fintype.sum_prod_type (fun p : OddTwin.M K d_J × OddTwin.M K c' =>
                if Q.val ∣ T₀ * p.1.val * p.2.val - h then (1 : ℝ) else 0)).symm
            rw [hprod, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hL1, hR1]; norm_cast
          refine Finset.card_bij
            (fun p hp =>
              have hD₀C : D₀ ∣ p.2.val := (mem_filter.mp hp).2.1
              have hD₀'J : D₀' ∣ p.1.val := (mem_filter.mp hp).2.2.1
              (⟨p.1.val / D₀',
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
                  have hlc : (D₀' * (p.1.val / D₀')).leadingCoeff = 1 := by rw [hm]; exact p.1.2.1.leadingCoeff
                  rw [Polynomial.leadingCoeff_mul, hD₀'m.leadingCoeff, one_mul] at hlc; exact hlc,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
                  have hne : p.1.val / D₀' ≠ 0 := fun hz => p.1.2.1.ne_zero (by rw [← hm, hz, mul_zero])
                  have hd := congrArg natDegree hm
                  rw [natDegree_mul hD₀'m.ne_zero hne, p.1.2.2] at hd; omega⟩,
               ⟨p.2.val / D₀,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
                  have hlc : (D₀ * (p.2.val / D₀)).leadingCoeff = 1 := by rw [hm]; exact p.2.2.1.leadingCoeff
                  rw [Polynomial.leadingCoeff_mul, hD₀m.leadingCoeff, one_mul] at hlc; exact hlc,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
                  have hne : p.2.val / D₀ ≠ 0 := fun hz => p.2.2.1.ne_zero (by rw [← hm, hz, mul_zero])
                  have hd := congrArg natDegree hm
                  rw [natDegree_mul hD₀m.ne_zero hne, p.2.2.2] at hd; omega⟩))
            ?_ ?_ ?_
          · intro ⟨J, C⟩ hp
            obtain ⟨hΩp, hD₀C, hD₀'J, hW₀p⟩ := mem_filter.mp hp
            have hA₀p : A₀.val ∣ J.val * C.val - h := (mem_filter.mp hΩp).2
            have hJmul := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
            have hCmul := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
            have hprod_eq : T₀ * (J.val / D₀') * (C.val / D₀) = J.val * C.val := by
              calc
                (D₀ * D₀') * (J.val / D₀') * (C.val / D₀) = (D₀' * (J.val / D₀')) * (D₀ * (C.val / D₀)) := by ring
                _ = J.val * C.val := by rw [hJmul, hCmul]
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            change A₀.val * W₀ ∣ T₀ * (J.val / D₀') * (C.val / D₀) - h
            rw [hprod_eq]
            exact hA₀W₀.mul_dvd hA₀p hW₀p
          · intro ⟨J₁, C₁⟩ h₁ ⟨J₂, C₂⟩ h₂ heq
            have hJeq := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (mem_filter.mp h₁).2.2.1
            have hJeq2 := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (mem_filter.mp h₂).2.2.1
            have hCeq := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (mem_filter.mp h₁).2.1
            have hCeq2 := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (mem_filter.mp h₂).2.1
            have hv1 : J₁.val / D₀' = J₂.val / D₀' := congrArg (fun p => p.1.val) heq
            have hv2 : C₁.val / D₀ = C₂.val / D₀ := congrArg (fun p => p.2.val) heq
            exact Prod.ext (Subtype.ext (by rw [← hJeq, ← hJeq2, hv1])) (Subtype.ext (by rw [← hCeq, ← hCeq2, hv2]))
          · intro ⟨J', C'⟩ hp
            have hQp : A₀.val * W₀ ∣ T₀ * J'.val * C'.val - h := (mem_filter.mp hp).2
            let J : OddTwin.M K d₂ := ⟨D₀' * J'.val, hD₀'m.mul J'.2.1,
              by rw [hD₀'m.natDegree_mul J'.2.1, J'.2.2]; omega⟩
            let C : OddTwin.M K c₀ := ⟨D₀ * C'.val, hD₀m.mul C'.2.1,
              by rw [hD₀m.natDegree_mul C'.2.1, C'.2.2]; omega⟩
            have hJC_eq : J.val * C.val = T₀ * J'.val * C'.val := by dsimp only [J, C, T₀]; ring
            refine ⟨(J, C), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hJC_eq ▸ (dvd_mul_right A₀.val W₀).trans hQp⟩,
              dvd_mul_right D₀ C'.val, dvd_mul_right D₀' J'.val, hJC_eq ▸ (dvd_mul_left W₀ A₀.val).trans hQp⟩, ?_⟩
            refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
            · exact mul_left_cancel₀ hD₀'m.ne_zero (EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (dvd_mul_right D₀' J'.val))
            · exact mul_left_cancel₀ hD₀m.ne_zero (EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (dvd_mul_right D₀ C'.val))
        -- Identify the main term with `M_W * ∏ P ∈ L.attach, choiceProb K P.1 (f P.1 P.2)`!
        have hmain_eq :
            q ^ ((d_J + c' : ℤ) - (R' : ℤ)) * (∏ P ∈ factorSet Q.val, (1 - (q ^ P.natDegree)⁻¹)) =
              M_W * ∏ P ∈ L.attach, choiceProb K P.1 (f P.1 P.2) := by
          obtain ⟨hfac_union, hfac_disj⟩ := factorSet_mul_disjoint A₀.2.1 hW₀m hA₀W₀
          have hfacQ : (∏ P ∈ factorSet Q.val, (1 - (q ^ P.natDegree)⁻¹)) =
              eulerA₀ * ∏ P ∈ factorSet W₀, (1 - (q ^ P.natDegree)⁻¹) := by
            change (∏ P ∈ factorSet (A₀.val * W₀), _) = _
            rw [hfac_union, Finset.prod_union hfac_disj]
          rw [hfacQ, prod_choiceProb_eq hLsub f]
          have hexp_eq : q ^ ((d_J + c' : ℤ) - (R' : ℤ)) =
              q ^ (n - R₀) * (q ^ (D₀.natDegree + D₀'.natDegree + W₀.natDegree))⁻¹ := by
            rw [← zpow_natCast q (n - R₀), ← zpow_natCast q (D₀.natDegree + D₀'.natDegree + W₀.natDegree),
              ← zpow_neg, ← zpow_add₀ hq_ne]
            congr 1; dsimp only [d_J, c', R', R₀, c₀]; omega
          rw [hexp_eq]; dsimp only [M_W]; ring
        rw [hfact_sum, ← hmain_eq]
        -- Apply `unsigned_congr_count_approx`!
        have hu := unsigned_congr_count_approx (F := K) (R' := R') (d_J := d_J) (c' := c')
          hψ (Q := Q) hQsq hT₀Q hhQ
        refine hu.trans ?_
        -- Bound every error term using `hdiv` and `gap`!
        have hR'_le_n : R' ≤ n := by dsimp only [R', R₀]; omega
        have htauQ : ((monicDivisors Q.val).card : ℝ) ≤ Cdiv * q ^ (ε₁ * (n : ℝ)) := by
          have h1 := hdiv Q.val Q.2.1.ne_zero
          rw [Q.2.2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hq_ge1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hR'_le_n) hε₁))
            (by positivity))
        have h2om : (2 : ℝ) ^ (factorSet Q.val).card ≤ Cdiv * q ^ (ε₁ * (n : ℝ)) :=
          (two_pow_card_factorSet_le_monicDivisors Q.2.1).trans htauQ
        have htau1 : ((monicDivisors Q.val).card : ℝ) ≤ Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by
          have hge1 : (1 : ℝ) ≤ Cdiv * q ^ (ε₁ * (n : ℝ)) :=
            one_le_mul_of_one_le_of_one_le hCdiv (Real.one_le_rpow hq_ge1 (by positivity))
          calc
            ((monicDivisors Q.val).card : ℝ) ≤ Cdiv * q ^ (ε₁ * (n : ℝ)) := htauQ
            _ ≤ (Cdiv * q ^ (ε₁ * (n : ℝ))) * (Cdiv * q ^ (ε₁ * (n : ℝ))) :=
                le_mul_of_one_le_right (by positivity) hge1
            _ = Cdiv ^ 2 * (q ^ (ε₁ * (n : ℝ)) * q ^ (ε₁ * (n : ℝ))) := by ring
            _ = Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by rw [← Real.rpow_add hq_pos]; congr 2; ring
        have hterm1 : ((monicDivisors Q.val).card : ℝ) * q ^ ((d_J : ℤ) - (R' : ℤ)) ≤
            Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap) := by
          have hpow : q ^ ((d_J : ℤ) - (R' : ℤ)) ≤ q ^ (n - R₀ - gap) := by
            rw [← zpow_natCast]
            exact zpow_le_zpow_right₀ hq_ge1 (by dsimp only [d_J, R', R₀]; omega)
          exact mul_le_mul htau1 hpow (by positivity) (by positivity)
        have hterm2 : (if d_J < R' then
              if c' < R' then
                (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) * Real.sqrt (q ^ R')
              else
                ((monicDivisors Q.val).card : ℝ) ^ 2 * q ^ (c' - R')
            else 0) ≤ Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap) := by
          split_ifs with hlt hc_lt
          · have hsq_le : Real.sqrt (q ^ R') ≤ q ^ (n - R₀ - gap) := by
              rw [Real.sqrt_le_left (by positivity), ← pow_mul]
              exact pow_le_pow_right₀ hq_ge1 (by dsimp only [R', R₀]; omega)
            have hprod : (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) ≤
                Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by
              calc
                (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ)
                  ≤ (Cdiv * q ^ (ε₁ * (n : ℝ))) * (Cdiv * q ^ (ε₁ * (n : ℝ))) :=
                    mul_le_mul h2om htauQ (Nat.cast_nonneg _) (by positivity)
                _ = Cdiv ^ 2 * (q ^ (ε₁ * (n : ℝ)) * q ^ (ε₁ * (n : ℝ))) := by ring
                _ = Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by rw [← Real.rpow_add hq_pos]; congr 2; ring
            exact mul_le_mul hprod hsq_le (Real.sqrt_nonneg _) (by positivity)
          · have hpow : q ^ (c' - R') ≤ q ^ (n - R₀ - gap) :=
              pow_le_pow_right₀ hq_ge1 (by dsimp only [c', R', R₀, c₀]; omega)
            have hsq : ((monicDivisors Q.val).card : ℝ) ^ 2 ≤ Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by
              calc
                ((monicDivisors Q.val).card : ℝ) ^ 2
                  ≤ (Cdiv * q ^ (ε₁ * (n : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htauQ 2
                _ = Cdiv ^ 2 * (q ^ (ε₁ * (n : ℝ)) * q ^ (ε₁ * (n : ℝ))) := by ring
                _ = Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) := by rw [← Real.rpow_add hq_pos]; congr 2; ring
            exact mul_le_mul hsq hpow (by positivity) (by positivity)
          · positivity
        linarith
      calc
        ∑ f ∈ L.pi (primeChoices h), _
          ≤ ∑ _f ∈ L.pi (primeChoices h), (2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap)) :=
            Finset.sum_le_sum hf_err
        _ = ((L.pi (primeChoices h)).card : ℝ) * (2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap)) := by simp
        _ ≤ q ^ (2 * D_max) * (2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - R₀ - gap)) :=
            mul_le_mul_of_nonneg_right (card_pi_primeChoices_le hLsub hLdeg hq h) (by positivity)
        _ = ε_abs := by dsimp only [ε_abs]; ring
    have hsieve := (dyadic_event_sieve_upper_tail hq hK hDmax Ω (badAt h) (hitProb K h) hu0 hu1 hu2 hMW0 hε_nn hAP).2
    have hprod_nn : 0 ≤ ∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P) :=
      Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hu1 P hP)
    have hmain_le : M_W * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) ≤
        q ^ (n - R₀) * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMW_le hprod_nn) (by positivity)
    linarith
  -- Sum over `A₀ ∈ A0Good K R₀ y h`!
  have hA0_rough : ((A0Good K R₀ y h).card : ℝ) ≤ 2 * Real.exp (2 * q) * q ^ R₀ / ((y : ℝ) + 1) := by
    have hsub : A0Good K R₀ y h ⊆
        (Finset.univ : Finset (OddTwin.M K R₀)).filter (fun A => ∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ A.val) :=
      fun A hA => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2.2.1⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((A0Good K R₀ y h).card : ℝ) ≤ _).trans
      (card_rough_monic_le hq hR₀_y)
  have hA0_triv : ((A0Good K R₀ y h).card : ℝ) ≤ q ^ R₀ := by
    have h1 : (A0Good K R₀ y h).card ≤ Fintype.card (OddTwin.M K R₀) := Finset.card_le_univ _
    rw [OddTwin.card_M K R₀] at h1; dsimp only [q]; exact_mod_cast h1
  have hhit_le : (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) ≤
      (Real.exp (2 * q) / ((y : ℝ) + 1)) * dswDensity K y h := by
    rw [prod_one_sub_hitProb_eq]
    have hd_nn : 0 ≤ dswDensity K y h := by
      rw [dswDensity_eq_smallPrimes]
      refine Finset.prod_nonneg fun P hP => ?_
      have hPd := (mem_smallPrimes.mp hP).2.1.natDegree_pos
      have hq3_local : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
      have hqP3 : (3 : ℝ) ≤ q ^ P.natDegree :=
        hq3_local.trans (by simpa only [pow_one] using pow_le_pow_right₀ hq_ge1 hPd)
      have hnum : (if P ∣ h then 1 else 2 : ℝ) ≤ 2 := by split_ifs <;> norm_num
      have hdiv : (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree ≤ 2 / 3 :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqP3)
      linarith
    exact mul_le_mul_of_nonneg_right (prod_one_sub_inv_le hq y) hd_nn
  have hprod_nn : 0 ≤ ∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P) :=
    Finset.prod_nonneg fun P hP => sub_nonneg.mpr (hitProb_bounds hq hP).2.1
  calc
    (∑ A₀ ∈ A0Good K R₀ y h, _)
      ≤ ∑ _A₀ ∈ A0Good K R₀ y h,
          (q ^ (n - R₀) * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) +
            2 * ((y : ℝ) + 1) * q ^ D_max * ε_abs) := Finset.sum_le_sum hA0_bound
    _ = ((A0Good K R₀ y h).card : ℝ) *
          (q ^ (n - R₀) * (∏ P ∈ smallPrimes (F := K) y, (1 - hitProb K h P)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)) +
        ((A0Good K R₀ y h).card : ℝ) * (2 * ((y : ℝ) + 1) * q ^ D_max * ε_abs) := by simp [mul_add]
    _ ≤ (2 * Real.exp (2 * q) * q ^ R₀ / ((y : ℝ) + 1)) *
          (q ^ (n - R₀) * ((Real.exp (2 * q) / ((y : ℝ) + 1)) * dswDensity K y h) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve)) +
        q ^ R₀ * (2 * ((y : ℝ) + 1) * q ^ D_max * ε_abs) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hA0_rough
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhit_le (by positivity)) (by positivity))
              (by positivity) (by positivity)
          · exact mul_le_mul_of_nonneg_right hA0_triv (by positivity)
    _ = 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) := by
          congr 1
          · have hexp4 : Real.exp (2 * q) * Real.exp (2 * q) = Real.exp (4 * q) := by
              rw [← Real.exp_add]; congr 1; ring
            have hqn : q ^ R₀ * q ^ (n - R₀) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hR₀_le_n]
            calc
              2 * Real.exp (2 * q) * q ^ R₀ / ((y : ℝ) + 1) *
                  (q ^ (n - R₀) * (Real.exp (2 * q) / ((y : ℝ) + 1) * dswDensity K y h) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve))
                = 2 * (Real.exp (2 * q) * Real.exp (2 * q)) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) *
                    (q ^ R₀ * q ^ (n - R₀)) * dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                  have hy1 : (y : ℝ) + 1 ≠ 0 := by positivity
                  field_simp [hy1]
              _ = 2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 := by
                    rw [hexp4, hqn]
          · have hpow : q ^ R₀ * q ^ D_max * q ^ (2 * D_max) * q ^ (n - R₀ - gap) =
                q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← zpow_natCast]
              congr 1; omega
            dsimp only [ε_abs]
            calc
              q ^ R₀ * (2 * ((y : ℝ) + 1) * q ^ D_max * (2 * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (2 * D_max) * q ^ (n - R₀ - gap)))
                = 4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) *
                    (q ^ R₀ * q ^ D_max * q ^ (2 * D_max) * q ^ (n - R₀ - gap)) := by ring
              _ = 4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) := by
                    rw [hpow]

/-! ## Section 3: Fixed-Degree Signed Upper-Sieve Bound -/

set_option maxHeartbeats 1200000 in
theorem fixed_deg_signed_upper_bound {ε₀ : ℝ} (hε₀ : 0 < ε₀) (K_hb : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (hq : 3 ≤ Fintype.card K) {ψ : AddChar K ℂ} (_hψ : ψ ≠ 1)
        {n y d₁ d₂ K_sieve D_max Δ S_cut : ℕ}
        (_hd₁ : d₁ ≤ n) (_hd₂ : d₂ ≤ n)
        (_hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
        (_hD_d₁ : D_max ≤ d₁) (_hD_d₂ : D_max ≤ d₂) (_hD_c₀ : D_max ≤ n - d₂)
        (_hΔ100 : 100 ≤ Δ) (_hSΔ : 4 * S_cut + 100 ≤ Δ) (_hSc : S_cut + D_max ≤ n - d₂)
        (_hM1 : 2 * n + 5 * D_max + Δ ≤ 2 * d₁ + 3 * d₂)
        (_hM2 : 3 * n + 9 * D_max + Δ ≤ 4 * d₁ + 3 * d₂)
        (_hM3 : 5 * n + 19 * D_max + Δ ≤ 9 * d₁ + 2 * d₂)
        (_hM4 : 3 * d₁ + Δ ≤ n + 2 * d₂)
        (_hΔ_c₀ : Δ + D_max ≤ n - d₂)
        (_hK_hb : n < K_hb * ((Δ - 4 * S_cut) / 12))
        {a : K} (_ha : a ≠ 0) {h : K[X]} (_hh : h - Polynomial.C (1 - a) * X ^ n ∈ dswV K n),
        let R₀ := n - d₁
        let c₀ := n - d₂
        ‖∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            if A₀.val ∣ J.val * C.val - h then
              ((OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)) *
                (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ)
            else 0‖ ≤
          C * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * (Fintype.card K : ℝ) ^ (ε₀ * (n : ℝ)) *
            (Fintype.card K : ℝ) ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
  obtain ⟨Csig, hCsig, hsig⟩ := signed_triple_congr_bound (F := K) hε₀ K_hb
  refine ⟨2 * Csig, by positivity, ?_⟩
  intro hq ψ hψ n y d₁ d₂ K_sieve D_max Δ S_cut hd₁ hd₂ hDmax hD_d₁ hD_d₂ hD_c₀
    hΔ100 hSΔ hSc hM1 hM2 hM3 hM4 hΔ_c₀ hK_hb a ha h hh
  dsimp only
  let R₀ := n - d₁
  let c₀ := n - d₂
  let q : ℝ := Fintype.card K
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  have hq_ne : q ≠ 0 := hq_pos.ne'
  -- Package into a single `Finset` `Ω_all` so `Sieve.norm_sum_eventUpperInd_le` applies directly!
  let Ω_all : Finset (Σ _ : OddTwin.M K R₀, OddTwin.M K d₂ × OddTwin.M K c₀) :=
    (A0Good K R₀ y h).sigma fun A₀ =>
      (Finset.univ : Finset (OddTwin.M K d₂ × OddTwin.M K c₀)).filter (fun p => A₀.val ∣ p.1.val * p.2.val - h)
  let bad_all : (Σ _ : OddTwin.M K R₀, OddTwin.M K d₂ × OddTwin.M K c₀) → K[X] → Prop :=
    fun x P => badAt h x.2 P
  let c_all : (Σ _ : OddTwin.M K R₀, OddTwin.M K d₂ × OddTwin.M K c₀) → ℂ :=
    fun x => (OddTwin.moebius K x.1.val : ℂ) * (OddTwin.moebius K x.2.2.val : ℂ)
  have hΩ_eq :
      (∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h then
            ((OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)) *
              (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ)
          else 0) =
        ∑ x ∈ Ω_all, c_all x * (eventUpperInd (F := K) y K_sieve bad_all x : ℂ) := by
    dsimp only [Ω_all, bad_all, c_all]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun A₀ _ => ?_
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun C _ => ?_
    by_cases hA : A₀.val ∣ J.val * C.val - h
    · rw [if_pos hA, if_pos hA]; rfl
    · rw [if_neg hA, if_neg hA]
  rw [hΩ_eq]
  refine (norm_sum_eventUpperInd_le y K_sieve Ω_all bad_all c_all).trans ?_
  -- Bound each `L ∈ validUpperSubsets K y K_sieve`!
  have hL_bound : ∀ L ∈ validUpperSubsets K y K_sieve,
      ‖∑ x ∈ Ω_all, if ∀ P ∈ L, bad_all x P then c_all x else 0‖ ≤
        Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 2 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
    intro L hL
    have hLsub : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
    have hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max := (validUpperSubsets_natDegree_le hL).trans hDmax
    -- Expand `∀ P ∈ L, badAt h x.2 P` into `f ∈ L.pi (primeChoices h)`!
    have hexp_L :
        (∑ x ∈ Ω_all, if ∀ P ∈ L, bad_all x P then c_all x else 0) =
          ∑ f ∈ L.pi (primeChoices h),
            (∏ P ∈ L.attach, (choiceSign (f P.1 P.2) : ℂ)) *
              ∑ x ∈ Ω_all,
                if tripleD0 L f ∣ x.2.2.val ∧ tripleD0' L f ∣ x.2.1.val ∧
                    tripleW0 L f ∣ x.2.1.val * x.2.2.val - h
                then c_all x else 0 := by
      have hpt : ∀ x ∈ Ω_all,
          (if ∀ P ∈ L, bad_all x P then c_all x else 0) =
            ∑ f ∈ L.pi (primeChoices h),
              (∏ P ∈ L.attach, (choiceSign (f P.1 P.2) : ℂ)) *
                (if tripleD0 L f ∣ x.2.2.val ∧ tripleD0' L f ∣ x.2.1.val ∧
                    tripleW0 L f ∣ x.2.1.val * x.2.2.val - h
                 then c_all x else 0) := fun x _ => by
        have hR := congrArg (fun r : ℝ => (r : ℂ) * c_all x) (prod_badAt_eq_sum_triples hLsub h x.2)
        have hLHS : ((if ∀ P ∈ L, badAt h x.2 P then (1 : ℝ) else 0 : ℝ) : ℂ) * c_all x =
            if ∀ P ∈ L, bad_all x P then c_all x else 0 := by
          dsimp only [bad_all]; split_ifs <;> simp
        rw [hLHS] at hR
        rw [hR, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_prod]
        split_ifs <;> simp [mul_assoc]
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
    rw [hexp_L]
    refine (norm_sum_le _ _).trans ?_
    -- Bound each `f ∈ L.pi (primeChoices h)` using `hsig`!
    have hf_bound : ∀ f ∈ L.pi (primeChoices h),
        ‖(∏ P ∈ L.attach, (choiceSign (f P.1 P.2) : ℂ)) *
            ∑ x ∈ Ω_all,
              if tripleD0 L f ∣ x.2.2.val ∧ tripleD0' L f ∣ x.2.1.val ∧
                  tripleW0 L f ∣ x.2.1.val * x.2.2.val - h
              then c_all x else 0‖ ≤
          Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
      intro f hf
      rw [norm_mul]
      have hsgn : ‖∏ P ∈ L.attach, (choiceSign (f P.1 P.2) : ℂ)‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun P _ => by
          rw [Complex.norm_real]; unfold choiceSign; split_ifs <;> norm_num
      rw [hsgn, one_mul]
      let D₀ := tripleD0 L f
      let D₀' := tripleD0' L f
      let W₀ := tripleW0 L f
      let T₀ := D₀ * D₀'
      have hD₀m : D₀.Monic := tripleD0_monic hLsub f
      have hD₀'m : D₀'.Monic := tripleD0'_monic hLsub f
      have hW₀m : W₀.Monic := tripleW0_monic hLsub f
      have hD₀sq : Squarefree D₀ := tripleD0_squarefree hLsub f
      have hW₀sq : Squarefree W₀ := tripleW0_squarefree hLsub f
      have hD₀deg : D₀.natDegree ≤ D_max := (tripleD0_natDegree_le hLsub f).trans hLdeg
      have hD₀'deg : D₀'.natDegree ≤ D_max := (tripleD0'_natDegree_le hLsub f).trans hLdeg
      have hW₀deg : W₀.natDegree ≤ D_max := (tripleW0_natDegree_le hLsub f).trans hLdeg
      let R' := R₀ + W₀.natDegree
      let d_J := d₂ - D₀'.natDegree
      let c' := c₀ - D₀.natDegree
      -- Image `Q_set` of `A₀ ∈ A0Good` under `A₀ ↦ A₀ * W₀`.
      let toQ : OddTwin.M K R₀ → OddTwin.M K R' := fun A₀ =>
        ⟨A₀.val * W₀, A₀.2.1.mul hW₀m, by rw [A₀.2.1.natDegree_mul hW₀m, A₀.2.2]⟩
      let Q_set : Finset (OddTwin.M K R') := (A0Good K R₀ y h).image toQ
      let μ_wt : OddTwin.M K R' → ℂ := fun Q => (OddTwin.moebius K (Q.val / W₀) : ℂ)
      have htoQ_inj : Set.InjOn toQ (A0Good K R₀ y h : Set _) := fun A₁ _ A₂ _ heq =>
        Subtype.ext (mul_right_cancel₀ hW₀m.ne_zero (congrArg Subtype.val heq))
      have hμ_toQ : ∀ A₀ : OddTwin.M K R₀, μ_wt (toQ A₀) = (OddTwin.moebius K A₀.val : ℂ) := fun A₀ => by
        dsimp only [μ_wt, toQ]
        have hdiv_eq : A₀.val * W₀ / W₀ = A₀.val :=
          mul_right_cancel₀ hW₀m.ne_zero (by rw [mul_comm, EuclideanDomain.mul_div_cancel' hW₀m.ne_zero (dvd_mul_left W₀ A₀.val)])
        rw [hdiv_eq]
      -- Rewrite the `Ω_all` sum into `μ(D₀) * ∑ Q ∈ Q_set, μ_wt Q * ∑ C', ... * ∑ J', ...`!
      have hrew :
          (∑ x ∈ Ω_all, if D₀ ∣ x.2.2.val ∧ D₀' ∣ x.2.1.val ∧ W₀ ∣ x.2.1.val * x.2.2.val - h then c_all x else 0) =
            (OddTwin.moebius K D₀ : ℂ) *
              ∑ Q ∈ Q_set, μ_wt Q *
                ∑ C' : OddTwin.M K c', (if IsCoprime C'.val D₀ then (OddTwin.moebius K C'.val : ℂ) else 0) *
                  ∑ J' : OddTwin.M K d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0 := by
        dsimp only [Ω_all, c_all, Q_set]
        rw [Finset.sum_sigma, Finset.sum_image htoQ_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A₀ hA₀ => ?_
        obtain ⟨_, hA₀sq, hA₀sm, _⟩ := mem_filter.mp hA₀
        have hA₀W₀ : IsCoprime A₀.val W₀ := (tripleW0_isCoprime_of_smallAvoid hLsub f hA₀sm).symm
        rw [hμ_toQ A₀, mul_left_comm]
        -- Rewrite the inner sum over `(J, C)` via factoring `J = D₀' * J'`, `C = D₀ * C'`!
        have hinner :
            (∑ p ∈ (Finset.univ : Finset (OddTwin.M K d₂ × OddTwin.M K c₀)).filter
                  (fun p => A₀.val ∣ p.1.val * p.2.val - h),
                if D₀ ∣ p.2.val ∧ D₀' ∣ p.1.val ∧ W₀ ∣ p.1.val * p.2.val - h then
                  (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K p.2.val : ℂ)
                else 0) =
              (OddTwin.moebius K A₀.val : ℂ) * ((OddTwin.moebius K D₀ : ℂ) *
                ∑ C' : OddTwin.M K c', (if IsCoprime C'.val D₀ then (OddTwin.moebius K C'.val : ℂ) else 0) *
                  ∑ J' : OddTwin.M K d_J, if (toQ A₀).val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) := by
          rw [← Finset.sum_filter, Finset.filter_filter]
          -- Collapse RHS to a sum over `p' ∈ univ.filter (fun p' => Q ∣ T₀ * p'.1 * p'.2 - h)`.
          have hR_col :
              (OddTwin.moebius K A₀.val : ℂ) * ((OddTwin.moebius K D₀ : ℂ) *
                  ∑ C' : OddTwin.M K c', (if IsCoprime C'.val D₀ then (OddTwin.moebius K C'.val : ℂ) else 0) *
                    ∑ J' : OddTwin.M K d_J, if (toQ A₀).val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) =
                ∑ p' ∈ (Finset.univ : Finset (OddTwin.M K d_J × OddTwin.M K c')).filter
                    (fun p' => (toQ A₀).val ∣ T₀ * p'.1.val * p'.2.val - h),
                  (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K (D₀ * p'.2.val) : ℂ) := by
            rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun C' _ => ?_
            rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J' _ => ?_
            rw [moebius_mul_coprime_split hD₀sq]
            split_ifs <;> ring
          rw [hR_col]
          refine Finset.sum_bij
            (fun p hp =>
              have hD₀C : D₀ ∣ p.2.val := (mem_filter.mp hp).2.2.1
              have hD₀'J : D₀' ∣ p.1.val := (mem_filter.mp hp).2.2.2.1
              (⟨p.1.val / D₀',
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
                  have hlc : (D₀' * (p.1.val / D₀')).leadingCoeff = 1 := by rw [hm]; exact p.1.2.1.leadingCoeff
                  rw [Polynomial.leadingCoeff_mul, hD₀'m.leadingCoeff, one_mul] at hlc; exact hlc,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
                  have hne : p.1.val / D₀' ≠ 0 := fun hz => p.1.2.1.ne_zero (by rw [← hm, hz, mul_zero])
                  have hd := congrArg natDegree hm
                  rw [natDegree_mul hD₀'m.ne_zero hne, p.1.2.2] at hd; omega⟩,
               ⟨p.2.val / D₀,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
                  have hlc : (D₀ * (p.2.val / D₀)).leadingCoeff = 1 := by rw [hm]; exact p.2.2.1.leadingCoeff
                  rw [Polynomial.leadingCoeff_mul, hD₀m.leadingCoeff, one_mul] at hlc; exact hlc,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
                  have hne : p.2.val / D₀ ≠ 0 := fun hz => p.2.2.1.ne_zero (by rw [← hm, hz, mul_zero])
                  have hd := congrArg natDegree hm
                  rw [natDegree_mul hD₀m.ne_zero hne, p.2.2.2] at hd; omega⟩))
            ?_ ?_ ?_ ?_
          · intro ⟨J, C⟩ hp
            obtain ⟨_, hA₀p, hD₀C, hD₀'J, hW₀p⟩ := mem_filter.mp hp
            have hJmul := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
            have hCmul := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
            have hprod_eq : T₀ * (J.val / D₀') * (C.val / D₀) = J.val * C.val := by
              calc
                (D₀ * D₀') * (J.val / D₀') * (C.val / D₀) = (D₀' * (J.val / D₀')) * (D₀ * (C.val / D₀)) := by ring
                _ = J.val * C.val := by rw [hJmul, hCmul]
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            change A₀.val * W₀ ∣ T₀ * (J.val / D₀') * (C.val / D₀) - h
            rw [hprod_eq]
            exact hA₀W₀.mul_dvd hA₀p hW₀p
          · intro ⟨J₁, C₁⟩ h₁ ⟨J₂, C₂⟩ h₂ heq
            have hJeq := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (mem_filter.mp h₁).2.2.2.1
            have hJeq2 := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (mem_filter.mp h₂).2.2.2.1
            have hCeq := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (mem_filter.mp h₁).2.2.1
            have hCeq2 := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (mem_filter.mp h₂).2.2.1
            have hv1 : J₁.val / D₀' = J₂.val / D₀' := congrArg (fun p => p.1.val) heq
            have hv2 : C₁.val / D₀ = C₂.val / D₀ := congrArg (fun p => p.2.val) heq
            exact Prod.ext (Subtype.ext (by rw [← hJeq, ← hJeq2, hv1])) (Subtype.ext (by rw [← hCeq, ← hCeq2, hv2]))
          · intro ⟨J', C'⟩ hp
            have hQp : A₀.val * W₀ ∣ T₀ * J'.val * C'.val - h := (mem_filter.mp hp).2
            let J : OddTwin.M K d₂ := ⟨D₀' * J'.val, hD₀'m.mul J'.2.1,
              by rw [hD₀'m.natDegree_mul J'.2.1, J'.2.2]; omega⟩
            let C : OddTwin.M K c₀ := ⟨D₀ * C'.val, hD₀m.mul C'.2.1,
              by rw [hD₀m.natDegree_mul C'.2.1, C'.2.2]; omega⟩
            have hJC_eq : J.val * C.val = T₀ * J'.val * C'.val := by dsimp only [J, C, T₀]; ring
            refine ⟨(J, C), mem_filter.mpr ⟨mem_univ _, hJC_eq ▸ (dvd_mul_right A₀.val W₀).trans hQp,
              dvd_mul_right D₀ C'.val, dvd_mul_right D₀' J'.val, hJC_eq ▸ (dvd_mul_left W₀ A₀.val).trans hQp⟩, ?_⟩
            refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
            · exact mul_left_cancel₀ hD₀'m.ne_zero (EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (dvd_mul_right D₀' J'.val))
            · exact mul_left_cancel₀ hD₀m.ne_zero (EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (dvd_mul_right D₀ C'.val))
          · intro ⟨J, C⟩ hp
            have hD₀C : D₀ ∣ C.val := (mem_filter.mp hp).2.2.1
            show (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ) =
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K (D₀ * (C.val / D₀)) : ℂ)
            rw [EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C]
        exact hinner
      rw [hrew, norm_mul]
      have hmuD₀ : ‖(OddTwin.moebius K D₀ : ℂ)‖ ≤ 1 := by
        unfold OddTwin.moebius; rw [hD₀sq.moebius_eq]; simp
      refine (mul_le_mul_of_nonneg_right hmuD₀ (norm_nonneg _)).trans ?_
      rw [one_mul]
      -- Verify all hypotheses of `hsig` (`signed_triple_congr_bound`)!
      have hQsq : ∀ Q ∈ Q_set, Squarefree Q.val := fun Q hQ => by
        obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hQ
        obtain ⟨_, hA₀sq, hA₀sm, _⟩ := mem_filter.mp hA₀
        exact squarefree_mul_of_isCoprime hA₀sq hW₀sq (tripleW0_isCoprime_of_smallAvoid hLsub f hA₀sm).symm
      have hQT : ∀ Q ∈ Q_set, IsCoprime T₀ Q.val := fun Q hQ => by
        obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hQ
        obtain ⟨_, _, hA₀sm, _⟩ := mem_filter.mp hA₀
        have hT₀A₀ : IsCoprime T₀ A₀.val := by
          refine IsCoprime.mul_left ?_ ?_
          · unfold D₀ tripleD0
            exact IsCoprime.prod_left fun P _ =>
              (mem_smallPrimes.mp (hLsub P.2)).2.1.coprime_iff_not_dvd.mpr (hA₀sm P.1 (hLsub P.2))
          · unfold D₀' tripleD0'
            exact IsCoprime.prod_left fun P _ =>
              (mem_smallPrimes.mp (hLsub P.2)).2.1.coprime_iff_not_dvd.mpr (hA₀sm P.1 (hLsub P.2))
        exact hT₀A₀.mul_right (tripleW0_isCoprime_D0_mul_D0' hLsub f).symm
      have hQh : ∀ Q ∈ Q_set, IsCoprime h Q.val := fun Q hQ => by
        obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hQ
        obtain ⟨_, _, _, hA₀h⟩ := mem_filter.mp hA₀
        exact hA₀h.symm.mul_right (tripleW0_isCoprime_h hLsub hf).symm
      have hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1 := fun Q _ => by
        dsimp only [μ_wt]
        by_cases hsq : Squarefree (Q.val / W₀)
        · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
        · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
      have hne_deg : ∀ (J' : OddTwin.M K d_J) (C' : OddTwin.M K c'),
          T₀ * J'.val * C'.val - h ≠ 0 ∧ (T₀ * J'.val * C'.val - h).natDegree ≤ n := fun J' C' => by
        have hG : T₀ * J'.val * C'.val ∈ OddTwin.M K n := by
          have heq : T₀ * J'.val * C'.val = (D₀' * J'.val) * (D₀ * C'.val) := by dsimp only [T₀]; ring
          rw [heq]
          refine ⟨(hD₀'m.mul J'.2.1).mul (hD₀m.mul C'.2.1), ?_⟩
          rw [(hD₀'m.mul J'.2.1).natDegree_mul (hD₀m.mul C'.2.1),
            hD₀'m.natDegree_mul J'.2.1, hD₀m.natDegree_mul C'.2.1, J'.2.2, C'.2.2]
          dsimp only [d_J, c', c₀]; omega
        have hsub := sub_h_ne_zero_and_deg ha hh hG
        exact ⟨hsub.1, hsub.2.le⟩
      have hbd := hsig (R' := R') (d_J := d_J) (c' := c') (Δ := Δ) (S_cut := S_cut) (n_deg := n)
        hΔ100 hSΔ (by dsimp only [c', c₀]; omega) (by dsimp only [R', R₀]; omega)
        (by dsimp only [d_J]; omega) (by dsimp only [c', c₀]; omega)
        (fun hlt => by
          refine ⟨by dsimp only [R', d_J, R₀]; omega, by dsimp only [c', R', d_J, R₀, c₀]; omega,
            by dsimp only [c', R', d_J, R₀, c₀]; omega, by dsimp only [c', R', R₀, c₀]; omega, fun s hs => ?_⟩
          have hL_ge : (Δ - 4 * S_cut) / 12 ≤
              Int.toNat (max (((c' - s : ℕ) : ℤ) - R') (2 * ((R' - d_J : ℕ) : ℤ) + R' - (c' - s : ℕ))) + (Δ - 4 * S_cut) / 12 :=
            Nat.le_add_left _ _
          have hmul : K_hb * ((Δ - 4 * S_cut) / 12) ≤
              K_hb * (Int.toNat (max (((c' - s : ℕ) : ℤ) - R') (2 * ((R' - d_J : ℕ) : ℤ) + R' - (c' - s : ℕ))) + (Δ - 4 * S_cut) / 12) :=
            Nat.mul_le_mul_left K_hb hL_ge
          have hcs_le : c' - s ≤ n := by dsimp only [c', c₀]; omega
          omega)
        (fun _ => by dsimp only [c', c₀]; omega)
        hψ hD₀m (by omega) hQsq hQT hQh hμ hne_deg
      refine hbd.trans ?_
      have hpow_le : q ^ ((d_J + c' : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) ≤
          q ^ ((n : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
        zpow_le_zpow_right₀ hq_ge1 (by dsimp only [d_J, c', c₀]; omega)
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc
      ∑ f ∈ L.pi (primeChoices h), ‖_‖
        ≤ ∑ _f ∈ L.pi (primeChoices h),
            (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
              q ^ ((n : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := Finset.sum_le_sum hf_bound
      _ = ((L.pi (primeChoices h)).card : ℝ) *
            (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
              q ^ ((n : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := by simp
      _ ≤ q ^ (2 * D_max) *
            (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
              q ^ ((n : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) :=
          mul_le_mul_of_nonneg_right (card_pi_primeChoices_le hLsub hLdeg hq h) (by positivity)
      _ = Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 2 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
          have hpow : q ^ (2 * D_max) * q ^ ((n : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) =
              q ^ ((n + 2 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
            rw [← zpow_natCast q (2 * D_max), ← zpow_add₀ hq_ne]; congr 1; omega
          calc
            q ^ (2 * D_max) * (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
                q ^ ((n : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)))
              = Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
                  (q ^ (2 * D_max) * q ^ ((n : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := by ring
            _ = _ := by rw [hpow]
  -- Sum over `L ∈ validUpperSubsets K y K_sieve` (`≤ 2 * q^D_max` subsets)!
  have hcard_L : ((validUpperSubsets K y K_sieve).card : ℝ) ≤ 2 * q ^ D_max := by
    have hsub : validUpperSubsets K y K_sieve ⊆
        (smallPrimes (F := K) y).powerset.filter (fun L => (∏ P ∈ L, P).natDegree ≤ D_max) :=
      fun L hL => mem_filter.mpr ⟨mem_powerset.mpr (mem_validUpperSubsets.mp hL).1,
        (validUpperSubsets_natDegree_le hL).trans hDmax⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((validUpperSubsets K y K_sieve).card : ℝ) ≤ _).trans
      card_smallPrimes_subsets_deg_le
  calc
    ∑ L ∈ validUpperSubsets K y K_sieve, ‖_‖
      ≤ ∑ _L ∈ validUpperSubsets K y K_sieve,
          (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 2 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := Finset.sum_le_sum hL_bound
    _ = ((validUpperSubsets K y K_sieve).card : ℝ) *
          (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 2 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := by simp
    _ ≤ (2 * q ^ D_max) *
          (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 2 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) :=
        mul_le_mul_of_nonneg_right hcard_L (by positivity)
    _ = 2 * Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
        have hpow : q ^ D_max * q ^ ((n + 2 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) =
            q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
          rw [← zpow_natCast q D_max, ← zpow_add₀ hq_ne]; congr 1; omega
        calc
          2 * q ^ D_max * (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
              q ^ ((n + 2 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)))
            = 2 * Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
                (q ^ D_max * q ^ ((n + 2 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := by ring
          _ = _ := by rw [hpow]

/-! ## Section 4: Proposition 2.6 Four-Margin Rectangle Theorem -/

set_option maxHeartbeats 2400000 in
/-- **Proposition 2.6 (Four-Margin Constant-Weight Rectangle Bound)**:
Main unconditional theorem matching the exact target statement of
`L-goldbach-dsw-four-margin-reflection-rectangle`. -/
theorem prop26_four_margin_rectangle (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    (u U v W : ℝ)
    (hu : 17 / 50 ≤ u) (huU : u < U) (hUv : U ≤ v) (hvW : v < W) (hW : W ≤ 11 / 20)
    (h1 : 2 * v + 3 * u > 2) (h2 : 4 * v + 3 * u > 3) (h3 : 9 * v + 2 * u > 5)
    (h4 : 1 - 3 * W + 2 * u > 0)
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
  -- Step 0: Basic field facts (`3 ≤ q` and nontrivial `ψ`).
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
  -- Step 1: Margin parameter `δ ∈ (0, 1/10]` and fixed analytic constants!
  let δ : ℝ := min (1 / 10 : ℝ)
    (min (min (2 * v + 3 * u - 2) (4 * v + 3 * u - 3)) (min (9 * v + 2 * u - 5) (1 - 3 * W + 2 * u)))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (by norm_num) (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  have hδ_le10 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ1 : δ ≤ 2 * v + 3 * u - 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ 4 * v + 3 * u - 3 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ ≤ 9 * v + 2 * u - 5 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ 1 - 3 * W + 2 * u := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let K_hb : ℕ := Nat.ceil (120 / δ) + 2
  let ε₀ : ℝ := δ / 1600
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨Csig, hCsig, hsig_main⟩ := fixed_deg_signed_upper_bound (K := K) hε₀_pos K_hb
  -- Step 2: Choose `k > 0` so that for all `0 < κ < k`, `K_sieve := max 10 ⌊1 / √κ⌋₊` gives:
  -- (a) sieve tail main factor ≤ ε / 4, and (b) `4 * √κ + 10 * κ < min (δ / 10000) (1 / 2000)`.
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
  -- Step 3: Get divisor constant `Cdiv` for `ε₁ := min (κ / 8) (1 / 4000)`!
  let ε₁ : ℝ := min (κ / 8) (1 / 4000 : ℝ)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  obtain ⟨Cdiv0, _, hdiv0⟩ := card_monicDivisors_le_rpow (F := K) hε₁_pos
  let Cdiv : ℝ := max 1 Cdiv0
  have hCdiv : 1 ≤ Cdiv := le_max_left _ _
  have hdiv : ∀ f : K[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * q ^ (ε₁ * (f.natDegree : ℝ)) :=
    fun f hf => (hdiv0 f hf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  -- Step 4: Exponentially decaying error thresholds (`Piece 1`, `Piece 2b`, `Piece 3`)!
  let η_target : ℝ := (ε / 4) * (1 / 3 : ℝ) ^ (Fintype.card K + 3)
  have hη_pos : 0 < η_target := by positivity
  -- Piece 1: `(n+1)^8 * 4 * Cdiv^2 * q * q^(-(κ/2) * n) ≤ η_target`
  obtain ⟨N1, hN1⟩ := poly_mul_q_neg_le_eventually hq3 (A := 4 * Cdiv ^ 2 * q) (by positivity)
    (c := κ / 2) (by positivity) 8 hη_pos
  -- Piece 2b: `4 * Cdiv^2 * (n+1)^8 * q^(-(1/800) * n) ≤ η_target`
  obtain ⟨N2, hN2⟩ := poly_mul_q_neg_le_eventually hq3 (A := 4 * Cdiv ^ 2 * q) (by positivity)
    (c := (1 / 800 : ℝ)) (by norm_num) 8 hη_pos
  -- Piece 3: `Csig * (n+1)^(2*K_hb + 8) * q^(-(δ/800) * n) ≤ η_target`
  obtain ⟨N3, hN3⟩ := poly_mul_q_neg_le_eventually hq3 (A := Csig * q) (by positivity)
    (c := δ / 800) (by positivity) (2 * K_hb + 8) hη_pos
  -- Large `N_lin` ensuring all linear degree/margin inequalities hold!
  let N_lin : ℕ := max (max (Nat.ceil (40000 * (q + 10) / δ)) (Nat.ceil (20000 / κ)))
    (max (40000 * (Fintype.card K + 10)) 10000)
  let N_tot : ℕ := max (max N1 N2) (max N3 N_lin)
  refine ⟨N_tot, fun n hn => ?_⟩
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
  -- Step 5: Rewrite target sum into `(d₁, d₂)` slices!
  rw [target_sum_eq_deg_slices ha hh]
  let D1 := (Finset.range (n + 1)).filter (fun d : ℕ => v * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ W * (n : ℝ))
  let D2 := (Finset.range (n + 1)).filter (fun d : ℕ => u * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ U * (n : ℝ))
  -- Lower bound on the RHS target!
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
  -- Parameters for the fixed-degree bounds (`D_max`, `gap`, `Δ`, `S_cut`).
  let D_max : ℕ := Fintype.card K + (4 * K_sieve + 6) * y
  let gap : ℕ := n / 400
  let Δ : ℕ := ⌊(δ / 2) * (n : ℝ)⌋₊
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
  have hΔ_le : (Δ : ℝ) ≤ (δ / 2) * (n : ℝ) := Nat.floor_le (by positivity)
  have hΔ_ge : (δ / 2) * (n : ℝ) - 1 < (Δ : ℝ) := Nat.sub_one_lt_floor _
  have hS_le : (S_cut : ℝ) ≤ (δ / 16) * (n : ℝ) := Nat.floor_le (by positivity)
  have hS_ge : (δ / 16) * (n : ℝ) - 1 < (S_cut : ℝ) := Nat.sub_one_lt_floor _
  have hΔ100 : 100 ≤ Δ := by
    have : (100 : ℝ) ≤ (Δ : ℝ) := by linarith
    exact_mod_cast this
  have hSΔ : 4 * S_cut + 100 ≤ Δ := by
    have : (4 * (S_cut : ℝ) + 100) ≤ (Δ : ℝ) := by linarith
    exact_mod_cast this
  have hK_hb_ok : n < K_hb * ((Δ - 4 * S_cut) / 12) := by
    have hdiff_ge : (δ / 5) * (n : ℝ) ≤ ((Δ - 4 * S_cut : ℕ) : ℝ) := by
      have h1 : (δ / 4) * (n : ℝ) - 1 ≤ (Δ : ℝ) - 4 * (S_cut : ℝ) := by linarith
      have h2 : ((Δ - 4 * S_cut : ℕ) : ℝ) = (Δ : ℝ) - 4 * (S_cut : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [h2]; linarith
    have hdiv12 : (δ / 70) * (n : ℝ) ≤ (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) := by
      have hnat : ((Δ - 4 * S_cut) / 12) * 12 + 11 ≥ Δ - 4 * S_cut := by omega
      have hR : (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) * 12 + 11 ≥ ((Δ - 4 * S_cut : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hK_ge : 120 / δ ≤ (K_hb : ℝ) := by
      have h1 : 120 / δ ≤ (Nat.ceil (120 / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (120 / δ) : ℝ) ≤ (K_hb : ℝ) := by exact_mod_cast (show Nat.ceil (120 / δ) ≤ K_hb by omega)
      linarith
    have hprod : (n : ℝ) < (K_hb : ℝ) * (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) := by
      have h1 : (120 / δ) * ((δ / 70) * (n : ℝ)) = (12 / 7 : ℝ) * (n : ℝ) := by field_simp [hδ_pos.ne']; ring
      have h2 : (120 / δ) * ((δ / 70) * (n : ℝ)) ≤ (K_hb : ℝ) * (((Δ - 4 * S_cut) / 12 : ℕ) : ℝ) :=
        mul_le_mul hK_ge hdiv12 (by positivity) (by positivity)
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      linarith
    exact_mod_cast hprod
  -- Bound each slice `(d₁, d₂) ∈ D1 × D2`!
  have hslice_bd : ∀ d₁ ∈ D1, ∀ d₂ ∈ D2,
      ‖((if 2 * d₁ = n then (1 / 2 : ℂ) else 1) * (if 2 * d₂ = n then (1 / 2 : ℂ) else 1)) *
          ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
            if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
              (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)
            else 0‖ ≤
        ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) +
        2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) +
        Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) := by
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
    -- Piece 1: `drop_squareful_error`!
    have hP1 : ‖S_orig - S_good‖ ≤ ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) :=
      drop_squareful_error hd₁_le hd₂_le ha hh_ne hh hCdiv hε₁_pos.le hdiv
    -- Piece 2: `‖S_good - S_upper‖ ≤ unsigned tail`!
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
          · rw [if_pos ⟨hA, hno⟩, if_pos hA, if_pos hA, if_pos hno, Complex.ofReal_sub, Complex.ofReal_one]; ring
          · rw [if_neg (fun hc => hno hc.2), if_pos hA, if_pos hA, if_neg hno, Complex.ofReal_sub, Complex.ofReal_zero]; ring
        · rw [if_neg (fun hc => hA hc.1), if_neg hA, if_neg hA, sub_zero]
      rw [hdiff_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => ?_)))
      by_cases hA : A₀.val ∣ J.val * C.val - h
      · rw [if_pos hA, if_pos hA, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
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
      · rw [if_neg hA, if_neg hA, norm_zero]
    -- Verify linear hypotheses for `fixed_deg_unsigned_tail_bound` and `hsig_main`!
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
    -- Piece 3: `fixed_deg_signed_upper_bound`!
    have hδn_10 : δ * (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ_le10 hn_nn
    have hδn_1 : δ * (n : ℝ) ≤ (2 * v + 3 * u - 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ1 hn_nn
    have hδn_2 : δ * (n : ℝ) ≤ (4 * v + 3 * u - 3) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ2 hn_nn
    have hδn_3 : δ * (n : ℝ) ≤ (9 * v + 2 * u - 5) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ3 hn_nn
    have hδn_4 : δ * (n : ℝ) ≤ (1 - 3 * W + 2 * u) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ4 hn_nn
    have hSc : S_cut + D_max ≤ n - d₂ := by
      have hcast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
      have : (S_cut : ℝ) + (D_max : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) := by linarith [hS_le, hDmax_4k, hd₂_R.2, hδn_10]
      exact_mod_cast (show ((S_cut + D_max : ℕ) : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) by push_cast; linarith)
    have hM1 : 2 * n + 5 * D_max + Δ ≤ 2 * d₁ + 3 * d₂ := by
      have : 2 * (n : ℝ) + 5 * (D_max : ℝ) + (Δ : ℝ) ≤ 2 * (d₁ : ℝ) + 3 * (d₂ : ℝ) := by
        linarith [hDmax_δ, hΔ_le, hd₁v, hd₂u, hδn_1]
      exact_mod_cast (show ((2 * n + 5 * D_max + Δ : ℕ) : ℝ) ≤ ((2 * d₁ + 3 * d₂ : ℕ) : ℝ) by push_cast; linarith)
    have hM2 : 3 * n + 9 * D_max + Δ ≤ 4 * d₁ + 3 * d₂ := by
      have : 3 * (n : ℝ) + 9 * (D_max : ℝ) + (Δ : ℝ) ≤ 4 * (d₁ : ℝ) + 3 * (d₂ : ℝ) := by
        linarith [hDmax_δ, hΔ_le, hd₁v, hd₂u, hδn_2]
      exact_mod_cast (show ((3 * n + 9 * D_max + Δ : ℕ) : ℝ) ≤ ((4 * d₁ + 3 * d₂ : ℕ) : ℝ) by push_cast; linarith)
    have hM3 : 5 * n + 19 * D_max + Δ ≤ 9 * d₁ + 2 * d₂ := by
      have : 5 * (n : ℝ) + 19 * (D_max : ℝ) + (Δ : ℝ) ≤ 9 * (d₁ : ℝ) + 2 * (d₂ : ℝ) := by
        linarith [hDmax_δ, hΔ_le, hd₁v, hd₂u, hδn_3]
      exact_mod_cast (show ((5 * n + 19 * D_max + Δ : ℕ) : ℝ) ≤ ((9 * d₁ + 2 * d₂ : ℕ) : ℝ) by push_cast; linarith)
    have hM4 : 3 * d₁ + Δ ≤ n + 2 * d₂ := by
      have : 3 * (d₁ : ℝ) + (Δ : ℝ) ≤ (n : ℝ) + 2 * (d₂ : ℝ) := by
        linarith [hΔ_le, hd₁W, hd₂u, hδn_4]
      exact_mod_cast (show ((3 * d₁ + Δ : ℕ) : ℝ) ≤ ((n + 2 * d₂ : ℕ) : ℝ) by push_cast; linarith)
    have hΔ_c₀ : Δ + D_max ≤ n - d₂ := by
      have hcast : ((n - d₂ : ℕ) : ℝ) = (n : ℝ) - (d₂ : ℝ) := Nat.cast_sub hd₂_le
      have : (Δ : ℝ) + (D_max : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) := by linarith [hΔ_le, hDmax_4k, hd₂_R.2, hδn_10]
      exact_mod_cast (show ((Δ + D_max : ℕ) : ℝ) ≤ ((n - d₂ : ℕ) : ℝ) by push_cast; linarith)
    have hP3 : ‖S_upper‖ ≤
        Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) :=
      hsig_main hq hψ hd₁_le hd₂_le (le_refl _) hD_d₁ hD_d₂ hD_c₀ hΔ100 hSΔ hSc hM1 hM2 hM3 hM4 hΔ_c₀ hK_hb_ok ha hh
    linarith
  -- Step 6: Sum over `(d₁, d₂) ∈ D1 × D2` (`|D1| * |D2| ≤ (n + 1)^2`) and bound each of the 4 quarters by `ε / 4`!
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
    Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
      q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))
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
  -- Quarter 1: squareful drop ≤ `ε / 4 * RHS`!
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
  -- Quarter 2: sieve tail ≤ `ε / 4 * RHS`!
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
  -- Quarter 3: unsigned AP error ≤ `ε / 4 * RHS`!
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
  -- Quarter 4: signed upper-sieve sum ≤ `ε / 4 * RHS`!
  have hQ4 : ((n : ℝ) + 1) ^ 2 *
        (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) ≤
      (ε / 4) * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
    refine le_trans ?_ hRHS_lb
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 5)]
    have hpow : q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) ≤
        q ^ n * (q * q ^ (-((δ / 800) * (n : ℝ)))) := by
      have h1 : q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ)) =
          q ^ (ε₀ * (n : ℝ) + (((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ) : ℤ) : ℝ)) := by
        rw [← Real.rpow_intCast q _, ← Real.rpow_add hq_pos]
      have h2 : q ^ n * (q * q ^ (-((δ / 800) * (n : ℝ)))) = q ^ ((n : ℝ) + (1 + -((δ / 800) * (n : ℝ)))) := by
        have hq1 : q * q ^ (-((δ / 800) * (n : ℝ))) = q ^ (1 + -((δ / 800) * (n : ℝ))) := by
          rw [show q * q ^ (-((δ / 800) * (n : ℝ))) = q ^ (1 : ℝ) * q ^ (-((δ / 800) * (n : ℝ))) by rw [Real.rpow_one],
            ← Real.rpow_add hq_pos]
        rw [hq1, ← Real.rpow_natCast q n, ← Real.rpow_add hq_pos]
      rw [h1, h2]
      refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
      have hmin_ge : (δ / 400) * (n : ℝ) - 1 ≤ ((min S_cut ((Δ - 4 * S_cut) / 96) : ℕ) : ℝ) := by
        rw [Nat.cast_min]
        refine le_min (by linarith) ?_
        have hnat : ((Δ - 4 * S_cut) / 96) * 96 + 95 ≥ Δ - 4 * S_cut := by omega
        have hR : (((Δ - 4 * S_cut) / 96 : ℕ) : ℝ) * 96 + 95 ≥ ((Δ - 4 * S_cut : ℕ) : ℝ) := by exact_mod_cast hnat
        have hcast : ((Δ - 4 * S_cut : ℕ) : ℝ) = (Δ : ℝ) - 4 * (S_cut : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [hcast] at hR
        linarith only [hR, hΔ_ge, hS_le, hδn_ge, hq3]
      have hmin_int : ((min (S_cut : ℤ) (((Δ : ℤ) - 4 * (S_cut : ℤ)) / 96) : ℤ) : ℝ) =
          ((min S_cut ((Δ - 4 * S_cut) / 96) : ℕ) : ℝ) := by
        have hZ : min (S_cut : ℤ) (((Δ : ℤ) - 4 * (S_cut : ℤ)) / 96) =
            ((min S_cut ((Δ - 4 * S_cut) / 96) : ℕ) : ℤ) := by omega
        rw [hZ, Int.cast_natCast]
      rw [Int.cast_sub, hmin_int, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      dsimp only [ε₀]
      linarith only [hDmax_δ, hmin_ge, hδn_ge, hq3]
    have hdecay := hN3 n hn_N3
    calc
      ((n : ℝ) + 1) ^ 2 *
          (Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) * ((n : ℝ) + 1) ^ 5
        = Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 8) *
            (q ^ (ε₀ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (min S_cut ((Δ - 4 * S_cut) / 96) : ℤ))) := by
              rw [show 2 * K_hb + 8 = 2 + (2 * K_hb + 1) + 5 by omega, pow_add, pow_add]; ring
      _ ≤ Csig * ((n : ℝ) + 1) ^ (2 * K_hb + 8) * (q ^ n * (q * q ^ (-((δ / 800) * (n : ℝ))))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (Csig * q * ((n : ℝ) + 1) ^ (2 * K_hb + 8) * q ^ (-((δ / 800) * (n : ℝ)))) * q ^ n := by ring
      _ ≤ η_target * q ^ n := mul_le_mul_of_nonneg_right hdecay (by positivity)
  -- Combine all 4 quarters!
  have hsum_split : ((n : ℝ) + 1) ^ 2 * B_slice ≤
      ε * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by
    dsimp only [B_slice]
    rw [mul_add, mul_add, mul_add]
    have h4 : 4 * (ε / 4 * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2) =
        ε * q ^ n * ((y : ℝ) + 1) ^ 2 * dswDensity K y h / (n : ℝ) ^ 2 := by ring
    linarith only [hQ1, hQ2, hQ3, hQ4, h4]
  exact hsum_le.trans hsum_split

end

end Conjectures.Goldbach.DswProp26Bridge02

