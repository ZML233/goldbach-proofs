import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge01
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Triple
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Average
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge02
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.MeanSlices

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge01
in the Goldbach proof library (Apache-2.0).
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
The original file credits the MIT License. The coefficient on the first
divisor is now an arbitrary complex weight of norm at most one.
-/

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge

namespace FruitG1Affine.MeanSieve

variable {K : Type} [Field K] [Fintype K]

set_option maxHeartbeats 1800000 in
/-- Squareful error for a bounded coefficient on the first divisor. -/
theorem drop_squareful_error (w : K[X] → ℂ) (hw : ∀ A, ‖w A‖ ≤ 1)
    {n y d₁ d₂ : ℕ} (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
    {a : K} (ha : a ≠ 0) {h : K[X]} (hh_ne : h ≠ 0) (hh : h - C (1 - a) * X ^ n ∈ dswV K n)
    {Cdiv ε₁ : ℝ} (hCdiv : 1 ≤ Cdiv)
    (hdiv : ∀ f : K[X], f ≠ 0 → ((monicDivisors f).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (f.natDegree : ℝ))) :
    let R₀ := n - d₁
    let c₀ := n - d₂
    ‖(∑ A₀ : OddTwin.M K R₀, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
          w A₀.val * (OddTwin.moebius K C.val : ℂ)
        else 0) -
      (∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
          w A₀.val * (OddTwin.moebius K C.val : ℂ)
        else 0)‖ ≤
      ((n : ℝ) + 4) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) *
        (Fintype.card K : ℝ) ^ (n - y) := by
  dsimp only
  let R₀ := n - d₁
  let c₀ := n - d₂
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hq_pos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  -- First note: for every `(A₀, J, C)`, the left predicate IMPLIES the right predicate, and the difference
  -- is supported on triples where `A₀ ∣ J*C - h`, `smallAvoid y ((J*C-h)*(J*C))`, and `¬ Squarefree ((J*C-h)*(J*C))`!
  have himp : ∀ (A₀ : OddTwin.M K R₀) (J : OddTwin.M K d₂) (C : OddTwin.M K c₀),
      A₀.val ∣ J.val * C.val - h → dswRough K y ((J.val * C.val - h) * (J.val * C.val)) →
        A₀ ∈ A0Good K R₀ y h ∧ ∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P := by
    intro A₀ J C hAdvd hrough
    obtain ⟨hsq, hno⟩ := dswRough_iff.mp hrough
    have hA_dvd_prod : A₀.val ∣ (J.val * C.val - h) * (J.val * C.val) := hAdvd.trans (dvd_mul_right _ _)
    refine ⟨mem_filter.mpr ⟨mem_univ _, hsq.squarefree_of_dvd hA_dvd_prod,
      fun P hP hPA => hno P hP (hPA.trans hA_dvd_prod), ?_⟩, ?_⟩
    · by_contra hnc
      have hg_nu : ¬ IsUnit (EuclideanDomain.gcd A₀.val h) := by
        rintro ⟨u, hu⟩
        apply hnc
        refine ⟨EuclideanDomain.gcdA A₀.val h * (u⁻¹ : K[X]ˣ), EuclideanDomain.gcdB A₀.val h * (u⁻¹ : K[X]ˣ), ?_⟩
        calc
          EuclideanDomain.gcdA A₀.val h * ↑u⁻¹ * A₀.val + EuclideanDomain.gcdB A₀.val h * ↑u⁻¹ * h
            = (A₀.val * EuclideanDomain.gcdA A₀.val h + h * EuclideanDomain.gcdB A₀.val h) * ↑u⁻¹ := by ring
          _ = EuclideanDomain.gcd A₀.val h * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
          _ = ↑u * ↑u⁻¹ := by rw [hu]
          _ = 1 := u.mul_inv
      have hg_ne : EuclideanDomain.gcd A₀.val h ≠ 0 := fun h0 =>
        A₀.2.1.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left A₀.val h))
      obtain ⟨P, hPi, hPg⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne
      have hPA : P ∣ A₀.val := hPg.trans (EuclideanDomain.gcd_dvd_left A₀.val h)
      have hPh : P ∣ h := hPg.trans (EuclideanDomain.gcd_dvd_right A₀.val h)
      have hP_sub : P ∣ J.val * C.val - h := hPA.trans hAdvd
      have hP_JC : P ∣ J.val * C.val := by
        have : J.val * C.val = (J.val * C.val - h) + h := by ring
        rw [this]; exact dvd_add hP_sub hPh
      have hP2 : P * P ∣ (J.val * C.val - h) * (J.val * C.val) := mul_dvd_mul hP_sub hP_JC
      exact hPi.not_isUnit (hsq P hP2)
    · intro P hP hbad
      rcases hbad with hPC | hPJ | ⟨_, hPsub⟩
      · exact hno P hP (hPC.trans ((dvd_mul_left C.val J.val).trans (dvd_mul_left _ _)))
      · exact hno P hP (hPJ.trans ((dvd_mul_right J.val C.val).trans (dvd_mul_left _ _)))
      · exact hno P hP (hPsub.trans (dvd_mul_right _ _))
  have hsmall_of_nobad : ∀ (J : OddTwin.M K d₂) (C : OddTwin.M K c₀),
      (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) →
        smallAvoid K y ((J.val * C.val - h) * (J.val * C.val)) := by
    intro J C hno P hP hdvd
    have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smallPrimes.mp hP).2.1
    rcases hPp.dvd_or_dvd hdvd with hsub | hJC
    · by_cases hPh : P ∣ h
      · have hPJC : P ∣ J.val * C.val := by
          have : J.val * C.val = (J.val * C.val - h) + h := by ring
          rw [this]; exact dvd_add hsub hPh
        rcases hPp.dvd_or_dvd hPJC with hPJ | hPC
        · exact hno P hP (Or.inr (Or.inl hPJ))
        · exact hno P hP (Or.inl hPC)
      · exact hno P hP (Or.inr (Or.inr ⟨hPh, hsub⟩))
    · rcases hPp.dvd_or_dvd hJC with hPJ | hPC
      · exact hno P hP (Or.inr (Or.inl hPJ))
      · exact hno P hP (Or.inl hPC)
  -- Express difference as sum over `BadSet` of `(A₀, J, C)` with `A₀ ∣ J*C - h`, `smallAvoid y ((J*C - h)*(J*C))`,
  -- and `¬ Squarefree ((J*C - h)*(J*C))`.
  let BadTriples := (Finset.univ : Finset (OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀)).filter fun t =>
    t.1.val ∣ t.2.1.val * t.2.2.val - h ∧
    smallAvoid K y ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val)) ∧
    ¬ Squarefree ((t.2.1.val * t.2.2.val - h) * (t.2.1.val * t.2.2.val))
  have hdiff_le :
      ‖(∑ A₀ : OddTwin.M K R₀, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
            w A₀.val * (OddTwin.moebius K C.val : ℂ)
          else 0) -
        (∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
            w A₀.val * (OddTwin.moebius K C.val : ℂ)
          else 0)‖ ≤ (BadTriples.card : ℝ) := by
    have hA0_sum : (∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
            w A₀.val * (OddTwin.moebius K C.val : ℂ)
          else 0) =
        ∑ A₀ : OddTwin.M K R₀,
          if Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h then
            ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
              if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
                w A₀.val * (OddTwin.moebius K C.val : ℂ)
              else 0
          else 0 := by
      unfold A0Good; rw [Finset.sum_filter]
    rw [hA0_sum, ← Finset.sum_sub_distrib]
    have hcard_eq : (∑ A₀ : OddTwin.M K R₀, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
        if (A₀, J, C) ∈ BadTriples then (1 : ℝ) else 0) = (BadTriples.card : ℝ) := by
      have hrw : (∑ t : OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀, if t ∈ BadTriples then (1 : ℝ) else 0) =
          (BadTriples.card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← hrw, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun A₀ _ => ?_)).trans_eq hcard_eq
    have hsub_in :
        (∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
              w A₀.val * (OddTwin.moebius K C.val : ℂ) else 0) -
          (if Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h then
            ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
              if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
                w A₀.val * (OddTwin.moebius K C.val : ℂ) else 0 else 0) =
          ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            ((if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
                w A₀.val * (OddTwin.moebius K C.val : ℂ) else 0) -
              (if A₀ ∈ A0Good K R₀ y h ∧ A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
                w A₀.val * (OddTwin.moebius K C.val : ℂ) else 0)) := by
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      by_cases hAg : Squarefree A₀.val ∧ smallAvoid K y A₀.val ∧ IsCoprime A₀.val h
      · have hAm : A₀ ∈ A0Good K R₀ y h := mem_filter.mpr ⟨mem_univ _, hAg⟩
        rw [ite_eq_left hAg]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun C _ => by simp [hAm]
      · have hAm : A₀ ∉ A0Good K R₀ y h := fun h => hAg (mem_filter.mp h).2
        rw [ite_eq_right hAg]
        exact (Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun C _ => by simp [hAm]).symm
    rw [hsub_in]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => ?_))
    by_cases h1 : A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val))
    · have h2 := himp A₀ J C h1.1 h1.2
      rw [ite_eq_left h1, ite_eq_left ⟨h2.1, h1.1, h2.2⟩, sub_self, norm_zero]
      split_ifs <;> norm_num
    · rw [ite_eq_right h1, zero_sub, norm_neg]
      by_cases h2 : A₀ ∈ A0Good K R₀ y h ∧ A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P)
      · rw [ite_eq_left h2]
        have hsm := hsmall_of_nobad J C h2.2.2
        have hnsq : ¬ Squarefree ((J.val * C.val - h) * (J.val * C.val)) := fun hsq =>
          h1 ⟨h2.2.1, dswRough_iff.mpr ⟨hsq, hsm⟩⟩
        have hmem : (A₀, J, C) ∈ BadTriples := mem_filter.mpr ⟨mem_univ _, h2.2.1, hsm, hnsq⟩
        rw [ite_eq_left hmem, norm_mul]
        have hmuA := hw A₀.val
        have hmuC : ‖(OddTwin.moebius K C.val : ℂ)‖ ≤ 1 := by
          by_cases hsq : Squarefree C.val
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
        exact (mul_le_mul hmuA hmuC (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
      · rw [ite_eq_right h2, norm_zero]; split_ifs <;> norm_num
  -- Bound `BadTriples.card` by fiberwise projection `t ↦ G := t.2.1.val * t.2.2.val ∈ OddTwin.M K n`!
  let BadG : Finset (OddTwin.M K n) := (Finset.univ : Finset (OddTwin.M K n)).filter fun G =>
    smallAvoid K y ((G.val - h) * G.val) ∧ ¬ Squarefree ((G.val - h) * G.val)
  -- Each fiber over `G ∈ BadG` has `≤ τ(G - h) * τ(G) ≤ Cdiv^2 * q^(2 ε₁ n)` triples `(A₀, J, C)`!
  have hfiber : ∀ G ∈ BadG,
      ((BadTriples.filter (fun t => t.2.1.val * t.2.2.val = G.val)).card : ℝ) ≤
        Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) := by
    intro G _
    obtain ⟨hGsub_ne, hGsub_deg⟩ := sub_h_ne_zero_and_deg ha hh G.2
    let S := BadTriples.filter (fun t => t.2.1.val * t.2.2.val = G.val)
    let T := monicDivisors (G.val - h) ×ˢ monicDivisors G.val
    have hmaps : Set.MapsTo (fun t : OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀ => (t.1.val, t.2.1.val))
        (S : Set _) (T : Set _) := by
      intro t ht
      obtain ⟨hbt, hJC⟩ := mem_filter.mp ht
      have hAdvd : t.1.val ∣ G.val - h := hJC ▸ (mem_filter.mp hbt).2.1
      have hJdvd : t.2.1.val ∣ G.val := hJC ▸ dvd_mul_right t.2.1.val t.2.2.val
      exact mem_product.mpr ⟨(mem_monicDivisors_iff hGsub_ne).mpr ⟨t.1.2.1, hAdvd⟩,
        (mem_monicDivisors_iff G.2.1.ne_zero).mpr ⟨t.2.1.2.1, hJdvd⟩⟩
    have hinj : Set.InjOn (fun t : OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀ => (t.1.val, t.2.1.val))
        (S : Set _) := by
      intro t₁ h₁ t₂ h₂ heq
      have hA : t₁.1 = t₂.1 := Subtype.ext (congrArg Prod.fst heq)
      have hJ : t₁.2.1 = t₂.2.1 := Subtype.ext (congrArg Prod.snd heq)
      have hJC1 : t₁.2.1.val * t₁.2.2.val = G.val := (mem_filter.mp h₁).2
      have hJC2 : t₂.2.1.val * t₂.2.2.val = G.val := (mem_filter.mp h₂).2
      have hC : t₁.2.2 = t₂.2.2 := Subtype.ext (mul_left_cancel₀ t₁.2.1.2.1.ne_zero (by rw [hJC1, ← hJC2, hJ]))
      exact Prod.ext hA (Prod.ext hJ hC)
    have hcard : S.card ≤ (monicDivisors (G.val - h)).card * (monicDivisors G.val).card :=
      (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (Finset.card_product _ _)
    have h1 : ((monicDivisors (G.val - h)).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ)) := by
      simpa only [hGsub_deg] using hdiv (G.val - h) hGsub_ne
    have h2 : ((monicDivisors G.val).card : ℝ) ≤ Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ)) := by
      simpa only [G.2.2] using hdiv G.val G.2.1.ne_zero
    calc
      (S.card : ℝ) ≤ ((monicDivisors (G.val - h)).card : ℝ) * ((monicDivisors G.val).card : ℝ) := by exact_mod_cast hcard
      _ ≤ (Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ))) * (Cdiv * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ))) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = Cdiv ^ 2 * ((Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ)) * (Fintype.card K : ℝ) ^ (ε₁ * (n : ℝ))) := by ring
      _ = Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) := by
          rw [← Real.rpow_add hq_pos]; congr 2; ring
  -- Bound `BadG.card ≤ (n + 4) * q^(n - y)`!
  have hBadG_card : (BadG.card : ℝ) ≤ ((n : ℝ) + 4) * (Fintype.card K : ℝ) ^ (n - y) := by
    -- Every `G ∈ BadG` has a monic irreducible `P` of degree `d > y` such that:
    -- (1) `P^2 ∣ G` (`d ≤ n/2`), or (2) `P^2 ∣ G - h` (`d ≤ n/2`), or (3) `P ∣ h ∧ P ∣ G` (`P ∈ factorSet h`, `d ≤ n`).
    let B1 := (Finset.Icc (y + 1) (n / 2)).biUnion fun d =>
      (primesAtDegree K d).biUnion fun P => (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)
    let B2 := (Finset.Icc (y + 1) (n / 2)).biUnion fun d =>
      (primesAtDegree K d).biUnion fun P => (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val - h)
    let B3 := ((factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n)).biUnion fun P =>
      (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ∣ G.val)
    have hsub : BadG ⊆ B1 ∪ B2 ∪ B3 := by
      intro G hG
      obtain ⟨_, hsm, hnsq⟩ := mem_filter.mp hG
      obtain ⟨hGsub_ne, hGsub_deg⟩ := sub_h_ne_zero_and_deg ha hh G.2
      have hprod_ne : (G.val - h) * G.val ≠ 0 := mul_ne_zero hGsub_ne G.2.1.ne_zero
      -- `¬ Squarefree` in a UFD implies `∃ P` monic irreducible with `P * P ∣ (G - h) * G`!
      have hexP : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ^ 2 ∣ (G.val - h) * G.val := by
        rw [squarefree_iff_nodup_normalizedFactors hprod_ne] at hnsq
        -- `¬ Nodup` gives an element `P` with count ≥ 2 in `normalizedFactors`!
        have hex : ∃ P, 2 ≤ (normalizedFactors ((G.val - h) * G.val)).count P := by
          by_contra hall; push Not at hall
          apply hnsq
          rw [Multiset.nodup_iff_count_le_one]
          intro P; have := hall P; omega
        obtain ⟨P, hP2⟩ := hex
        have hPmem : P ∈ normalizedFactors ((G.val - h) * G.val) := Multiset.count_pos.mp (by omega)
        have hPinfo := (Polynomial.mem_normalizedFactors_iff hprod_ne).mp hPmem
        have hP2_dvd : P ^ 2 ∣ (G.val - h) * G.val := by
          have hsub_m : Multiset.replicate 2 P ≤ normalizedFactors ((G.val - h) * G.val) :=
            Multiset.le_iff_count.mpr fun q => by
              rw [Multiset.count_replicate]; split_ifs with hq
              · subst hq; exact hP2
              · exact Nat.zero_le _
          have hpd := Multiset.prod_dvd_prod_of_le hsub_m
          rw [Multiset.prod_replicate] at hpd
          exact hpd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hprod_ne).dvd
        exact ⟨P, hPinfo.2.1, hPinfo.1, hP2_dvd⟩
      obtain ⟨P, hPm, hPi, hP2⟩ := hexP
      have hP_gt : y < P.natDegree := by
        by_contra hle; push Not at hle
        exact hsm P (mem_smallPrimes.mpr ⟨hPm, hPi, hle⟩) ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2)
      have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
      -- Check if `P^2 ∣ G`, `P^2 ∣ G - h`, or `P ∣ G ∧ P ∣ G - h`!
      by_cases h1 : P ^ 2 ∣ G.val
      · have hd : P.natDegree ≤ n / 2 := by
          have := Polynomial.natDegree_le_of_dvd h1 G.2.1.ne_zero
          rw [Polynomial.natDegree_pow, G.2.2] at this; omega
        exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨P.natDegree, mem_Icc.mpr ⟨by omega, hd⟩,
          mem_biUnion.mpr ⟨P, mem_primesAtDegree_iff.mpr ⟨hPm, rfl, hPi⟩, mem_filter.mpr ⟨mem_univ _, h1⟩⟩⟩))
      · by_cases h2 : P ^ 2 ∣ G.val - h
        · have hd : P.natDegree ≤ n / 2 := by
            have := Polynomial.natDegree_le_of_dvd h2 hGsub_ne
            rw [Polynomial.natDegree_pow, hGsub_deg] at this; omega
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨P.natDegree, mem_Icc.mpr ⟨by omega, hd⟩,
            mem_biUnion.mpr ⟨P, mem_primesAtDegree_iff.mpr ⟨hPm, rfl, hPi⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩))
        · -- Otherwise `P` divides BOTH `G - h` and `G`, so `P ∣ h`!
          have hP_both : P ∣ G.val - h ∧ P ∣ G.val := by
            have hP1 : P ∣ (G.val - h) * G.val := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2
            rcases hPp.dvd_or_dvd hP1 with hA | hB
            · refine ⟨hA, ?_⟩
              obtain ⟨q, hq⟩ := hA
              have hP_qG : P ∣ q * G.val := by
                obtain ⟨r, hr⟩ := hP2
                refine ⟨r, mul_left_cancel₀ hPm.ne_zero ?_⟩
                calc P * (q * G.val) = (P * q) * G.val := by ring
                  _ = (G.val - h) * G.val := by rw [← hq]
                  _ = P ^ 2 * r := hr
                  _ = P * (P * r) := by ring
              rcases hPp.dvd_or_dvd hP_qG with hPq | hPG
              · exfalso; apply h2; obtain ⟨s, hs⟩ := hPq; exact ⟨s, by rw [hq, hs]; ring⟩
              · exact hPG
            · refine ⟨?_, hB⟩
              obtain ⟨q, hq⟩ := hB
              have hP_qA : P ∣ (G.val - h) * q := by
                obtain ⟨r, hr⟩ := hP2
                refine ⟨r, mul_left_cancel₀ hPm.ne_zero ?_⟩
                calc P * ((G.val - h) * q) = (G.val - h) * (P * q) := by ring
                  _ = (G.val - h) * G.val := by rw [← hq]
                  _ = P ^ 2 * r := hr
                  _ = P * (P * r) := by ring
              rcases hPp.dvd_or_dvd hP_qA with hPA | hPq
              · exact hPA
              · exfalso; apply h1; obtain ⟨s, hs⟩ := hPq; exact ⟨s, by rw [hq, hs]; ring⟩
          have hPh : P ∣ h := by
            have : h = G.val - (G.val - h) := by ring
            rw [this]; exact dvd_sub hP_both.2 hP_both.1
          have hPd_le : P.natDegree ≤ n := by
            have := Polynomial.natDegree_le_of_dvd hP_both.2 G.2.1.ne_zero; rwa [G.2.2] at this
          exact mem_union_right _ (mem_biUnion.mpr ⟨P, mem_filter.mpr
            ⟨(mem_factorSet hh_ne).mpr ⟨hPi, hPm, hPh⟩, hP_gt, hPd_le⟩, mem_filter.mpr ⟨mem_univ _, hP_both.2⟩⟩)
    -- Bound `B1.card`, `B2.card`, `B3.card`!
    have hq2 : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
    have hB1 : (B1.card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ (n - y) := by
      have h1 : B1.card ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K) ^ (n - d) := by
        calc
          B1.card ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2),
              ((primesAtDegree K d).biUnion fun P => (Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), ∑ P ∈ primesAtDegree K d,
              ((Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K) ^ (n - d) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : 0 < d := by have := (mem_Icc.mp hd).1; omega
            have hd_half : 2 * d ≤ n := by have := (mem_Icc.mp hd).2; omega
            have hpt : ∀ P ∈ primesAtDegree K d,
                ((Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ^ 2 ∣ G.val)).card =
                  (Fintype.card K) ^ (n - 2 * d) := fun P hP => by
              obtain ⟨hPm, hPd, _⟩ := mem_primesAtDegree_iff.mp hP
              have hP2m : (P ^ 2).Monic := hPm.pow 2
              have hP2d : (P ^ 2).natDegree = 2 * d := by rw [Polynomial.natDegree_pow, hPd]
              rw [card_M_dvd_eq hP2m (by omega), hP2d]
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
            have hpi : (primesAtDegree K d).card ≤ (Fintype.card K) ^ d := by
              have hsub_M : primesAtDegree K d ⊆ (Finset.univ : Finset (OddTwin.M K d)).image Subtype.val :=
                Finset.filter_subset _ _
              calc
                (primesAtDegree K d).card ≤ ((Finset.univ : Finset (OddTwin.M K d)).image Subtype.val).card :=
                  Finset.card_le_card hsub_M
                _ ≤ (Finset.univ : Finset (OddTwin.M K d)).card := Finset.card_image_le
                _ = (Fintype.card K) ^ d := by rw [Finset.card_univ, OddTwin.card_M K d]
            calc
              (primesAtDegree K d).card * (Fintype.card K) ^ (n - 2 * d)
                ≤ (Fintype.card K) ^ d * (Fintype.card K) ^ (n - 2 * d) := Nat.mul_le_mul_right _ hpi
              _ = (Fintype.card K) ^ (n - d) := by rw [← pow_add]; congr 1; omega
      have hgeom : (∑ d ∈ Finset.Icc (y + 1) (n / 2), ((Fintype.card K : ℝ) ^ (n - d))) ≤
          2 * (Fintype.card K : ℝ) ^ (n - y) := by
        have hstep : ∀ d ∈ Finset.Icc (y + 1) (n / 2),
            (Fintype.card K : ℝ) ^ (n - d) ≤ (Fintype.card K : ℝ) ^ (n - y) * ((1 / 2 : ℝ) ^ (d - y)) := fun d hd => by
          have hdy : y < d := by have := (mem_Icc.mp hd).1; omega
          have hdn : d ≤ n := by have := (mem_Icc.mp hd).2; omega
          have hq_pow : (2 : ℝ) ^ (d - y) ≤ (Fintype.card K : ℝ) ^ (d - y) := pow_le_pow_left₀ (by norm_num) hq2 _
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          calc
            (Fintype.card K : ℝ) ^ (n - d) * (2 : ℝ) ^ (d - y)
              ≤ (Fintype.card K : ℝ) ^ (n - d) * (Fintype.card K : ℝ) ^ (d - y) :=
                mul_le_mul_of_nonneg_left hq_pow (by positivity)
            _ = (Fintype.card K : ℝ) ^ (n - y) := by rw [← pow_add]; congr 1; omega
        calc
          ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K : ℝ) ^ (n - d)
            ≤ ∑ d ∈ Finset.Icc (y + 1) (n / 2), (Fintype.card K : ℝ) ^ (n - y) * (1 / 2 : ℝ) ^ (d - y) :=
              Finset.sum_le_sum hstep
          _ = (Fintype.card K : ℝ) ^ (n - y) * ∑ d ∈ Finset.Icc (y + 1) (n / 2), (1 / 2 : ℝ) ^ (d - y) :=
              (Finset.mul_sum ..).symm
          _ ≤ (Fintype.card K : ℝ) ^ (n - y) * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hbij : (∑ d ∈ Finset.Icc (y + 1) (n / 2), (1 / 2 : ℝ) ^ (d - y)) ≤
                  ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by
                have hinj : (Finset.Icc (y + 1) (n / 2)).image (fun d => d - y) ⊆ Finset.range (n + 1) := by
                  intro k hk; obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
                  have := (mem_Icc.mp hd).2; exact mem_range.mpr (by omega)
                have heq : (∑ d ∈ Finset.Icc (y + 1) (n / 2), (1 / 2 : ℝ) ^ (d - y)) =
                    ∑ k ∈ (Finset.Icc (y + 1) (n / 2)).image (fun d => d - y), (1 / 2 : ℝ) ^ k := by
                  rw [Finset.sum_image]
                  intro d₁ h₁ d₂ h₂ h
                  simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂
                  dsimp only at h
                  omega
                rw [heq]
                exact Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => by positivity
              exact hbij
          _ ≤ (Fintype.card K : ℝ) ^ (n - y) * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
              have hrew : ((1 / 2 : ℝ) ^ (n + 1) - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
              linarith
          _ = 2 * (Fintype.card K : ℝ) ^ (n - y) := mul_comm _ _
      exact (by exact_mod_cast h1 : (B1.card : ℝ) ≤ _).trans hgeom
    have hB2 : (B2.card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ (n - y) := by
      -- Biject `G ↦ F := C a⁻¹ * (G - h)` on `OddTwin.M K n`, which maps `B2` onto `B1`!
      have hcard_eq : B2.card = B1.card := by
        refine Finset.card_bij (fun G _ => ⟨C a⁻¹ * (G.val - h), inv_affine_mem_M ha hh G.2⟩) ?_ ?_ ?_
        · intro G hG
          obtain ⟨d, hd, hG1⟩ := mem_biUnion.mp hG
          obtain ⟨P, hP, hfilt⟩ := mem_biUnion.mp hG1
          have hP2 : P ^ 2 ∣ G.val - h := (mem_filter.mp hfilt).2
          exact mem_biUnion.mpr ⟨d, hd, mem_biUnion.mpr ⟨P, hP, mem_filter.mpr ⟨mem_univ _, dvd_mul_of_dvd_right hP2 _⟩⟩⟩
        · intro G₁ _ G₂ _ heq
          have hval : C a⁻¹ * (G₁.val - h) = C a⁻¹ * (G₂.val - h) := congrArg Subtype.val heq
          have hsub : G₁.val - h = G₂.val - h := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero ha)) hval
          exact Subtype.ext (by linear_combination hsub)
        · intro F hF
          obtain ⟨d, hd, hF1⟩ := mem_biUnion.mp hF
          obtain ⟨P, hP, hfilt⟩ := mem_biUnion.mp hF1
          have hP2 : P ^ 2 ∣ F.val := (mem_filter.mp hfilt).2
          refine ⟨⟨C a * F.val + h, affine_mem_M hh F.2⟩,
            mem_biUnion.mpr ⟨d, hd, mem_biUnion.mpr ⟨P, hP, mem_filter.mpr ⟨mem_univ _, by
              rw [add_sub_cancel_right]; exact dvd_mul_of_dvd_right hP2 _⟩⟩⟩, Subtype.ext ?_⟩
          show C a⁻¹ * (C a * F.val + h - h) = F.val
          rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      rw [hcard_eq]; exact hB1
    have hB3 : (B3.card : ℝ) ≤ (n : ℝ) * (Fintype.card K : ℝ) ^ (n - y) := by
      have hfac_card : ((factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n)).card ≤ n := by
        -- Actually `h.natDegree ≤ n` (since `h - C (1-a) X^n ∈ V K n`), so `(factorSet h).card ≤ h.natDegree ≤ n`!
        have hh_deg : h.natDegree ≤ n := by
          have hhV : (h - C (1 - a) * X ^ n).degree < (n : WithBot ℕ) := Polynomial.mem_degreeLT.mp (mem_dswV_iff.mp hh)
          have hdeg_le : h.degree ≤ (n : WithBot ℕ) := by
            have : h = (h - C (1 - a) * X ^ n) + C (1 - a) * X ^ n := by ring
            rw [this]
            refine (Polynomial.degree_add_le _ _).trans (max_le hhV.le ?_)
            exact (Polynomial.degree_C_mul_X_pow_le n (1 - a))
          exact Polynomial.natDegree_le_of_degree_le hdeg_le
        have hsum_deg : (∑ P ∈ factorSet h, P.natDegree) ≤ h.natDegree := by
          have hprod_dvd : (∏ P ∈ factorSet h, P) ∣ h := by
            have hsub_m : (factorSet h).val ≤ normalizedFactors h := by
              unfold factorSet; rw [Multiset.toFinset_val]; exact Multiset.dedup_le _
            have hpd := Multiset.prod_dvd_prod_of_le hsub_m
            rw [show (∏ P ∈ factorSet h, P) = (factorSet h).val.prod by simp [Finset.prod_val]]
            exact hpd.trans (UniqueFactorizationMonoid.prod_normalizedFactors hh_ne).dvd
          have hmon : ∀ P ∈ factorSet h, P.Monic := fun P hP => ((mem_factorSet hh_ne).mp hP).2.1
          rw [← Polynomial.natDegree_prod_of_monic _ _ hmon]
          exact Polynomial.natDegree_le_of_dvd hprod_dvd hh_ne
        have hcard_le_sum : (factorSet h).card ≤ ∑ P ∈ factorSet h, P.natDegree := by
          calc
            (factorSet h).card = ∑ _P ∈ factorSet h, 1 := by simp
            _ ≤ ∑ P ∈ factorSet h, P.natDegree := Finset.sum_le_sum fun P hP =>
                ((mem_factorSet hh_ne).mp hP).1.natDegree_pos
        exact (Finset.card_filter_le _ _).trans (hcard_le_sum.trans (hsum_deg.trans hh_deg))
      have h1 : B3.card ≤ ((factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n)).card *
          (Fintype.card K) ^ (n - y) := by
        calc
          B3.card ≤ ∑ P ∈ (factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n),
              ((Finset.univ : Finset (OddTwin.M K n)).filter (fun G => P ∣ G.val)).card := Finset.card_biUnion_le
          _ ≤ ∑ _P ∈ (factorSet h).filter (fun P => y < P.natDegree ∧ P.natDegree ≤ n),
              (Fintype.card K) ^ (n - y) := by
            refine Finset.sum_le_sum fun P hP => ?_
            obtain ⟨hPf, hPgt, hPle⟩ := mem_filter.mp hP
            have hPm := ((mem_factorSet hh_ne).mp hPf).2.1
            rw [card_M_dvd_eq hPm hPle]
            exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
          _ = _ := by simp
      have h2 : B3.card ≤ n * (Fintype.card K) ^ (n - y) := h1.trans (Nat.mul_le_mul_right _ hfac_card)
      exact_mod_cast h2
    have hcard_tot : BadG.card ≤ B1.card + B2.card + B3.card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hR : (BadG.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by exact_mod_cast hcard_tot
    linarith
  -- Sum fiber bounds over `G ∈ BadG`!
  have hBadT_card : (BadTriples.card : ℝ) ≤
      ((n : ℝ) + 4) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) * (Fintype.card K : ℝ) ^ (n - y) := by
    let proj : OddTwin.M K R₀ × OddTwin.M K d₂ × OddTwin.M K c₀ → OddTwin.M K n := fun t =>
      ⟨t.2.1.val * t.2.2.val, t.2.1.2.1.mul t.2.2.2.1,
        by rw [t.2.1.2.1.natDegree_mul t.2.2.2.1, t.2.1.2.2, t.2.2.2.2]; omega⟩
    have hmaps : ∀ t ∈ BadTriples, proj t ∈ BadG := fun t ht => by
      obtain ⟨_, _, hsm, hnsq⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_univ _, hsm, hnsq⟩
    have hpart : (BadTriples.card : ℝ) = ∑ G ∈ BadG, ((BadTriples.filter (fun t => proj t = G)).card : ℝ) := by
      have hnat : BadTriples.card = ∑ G ∈ BadG, (BadTriples.filter (fun t => proj t = G)).card := by
        rw [← Finset.card_biUnion (fun G₁ _ G₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
        congr 1; ext t; simp only [mem_biUnion, mem_filter]
        exact ⟨fun ht => ⟨proj t, hmaps t ht, ht, rfl⟩, fun ⟨_, _, ht, _⟩ => ht⟩
      exact_mod_cast hnat
    rw [hpart]
    calc
      ∑ G ∈ BadG, ((BadTriples.filter (fun t => proj t = G)).card : ℝ)
        ≤ ∑ _G ∈ BadG, Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) := by
          refine Finset.sum_le_sum fun G hG => ?_
          have hfeq : BadTriples.filter (fun t => proj t = G) = BadTriples.filter (fun t => t.2.1.val * t.2.2.val = G.val) := by
            ext t; simp [proj, Subtype.ext_iff]
          rw [hfeq]; exact hfiber G hG
      _ = (BadG.card : ℝ) * (Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ))) := by simp
      _ ≤ (((n : ℝ) + 4) * (Fintype.card K : ℝ) ^ (n - y)) * (Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hBadG_card (by positivity)
      _ = ((n : ℝ) + 4) * Cdiv ^ 2 * (Fintype.card K : ℝ) ^ (2 * ε₁ * (n : ℝ)) * (Fintype.card K : ℝ) ^ (n - y) := by ring
  exact hdiff_le.trans hBadT_card

end FruitG1Affine.MeanSieve
end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from FruitG1Affine.Triple and the Goldbach proof library module
Conjectures.Goldbach.DswFourMarginReflectionRectangle.SignedMain.
Original file credits Changlong Du and Contributors, copyright (c) 2026,
under the MIT License. Here the short estimate applies to the full weighted
sum over moduli. The convolution identity and the large-factor bound are reused.
-/

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Triple

namespace FruitG1Affine.MeanSieve

private theorem norm_sum_const_le {ι : Type*} {S : Finset ι} {f : ι → ℂ}
    (A : ℝ) (ha : ∀ i ∈ S, ‖f i‖ ≤ A) :
    ‖∑ i ∈ S, f i‖ ≤ (S.card : ℝ) * A := by
  calc
    _ ≤ ∑ _i ∈ S, A := norm_sum_le_of_le S ha
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

section

variable {F : Type*} [Field F] [Fintype F]

set_option maxHeartbeats 1500000 in
/-- Finite bound with separate divisor and smooth-count budgets A and B. -/
theorem signed_triple_mass_bound {R' d_J c' S_cut n_deg : ℕ}
    {D₀ T₀ h : F[X]} (hD₀ : D₀ ≠ 0)
    {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ}
    (hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1)
    (hne_deg : ∀ (J' : M F d_J) (C' : M F c'),
      T₀ * J'.val * C'.val - h ≠ 0 ∧ (T₀ * J'.val * C'.val - h).natDegree ≤ n_deg)
    {A B U : ℝ} (hA : 1 ≤ A)
    (hdiv : ∀ P : F[X], P ≠ 0 → P.natDegree ≤ n_deg → ((monicDivisors P).card : ℝ) ≤ A)
    (hsm : ∀ s ≤ c', (smoothCount D₀ s : ℝ) ≤ B)
    (hU : 0 ≤ U)
    (hsmall : ∀ s ≤ S_cut, ∀ K : F[X], K.Monic → K.natDegree = s → K ∣ D₀ ^ K.natDegree →
      ‖∑ Q ∈ Q_set, μ_wt Q * shortSum d_J (c' - s) T₀ K h Q.val‖ ≤
        U * (Fintype.card F : ℝ) ^ (d_J + (c' - s))) :
    ‖∑ Q ∈ Q_set, μ_wt Q *
        ∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
          ∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0‖ ≤
      ((c' : ℝ) + 1) * (B * A) * (Fintype.card F : ℝ) ^ (d_J + c') *
        (U + (Fintype.card F : ℝ) ^ (-(S_cut : ℝ))) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 ≤ q := (show 1 < q from Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))).le
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  let V := q ^ (d_J + c') * (U + q ^ (-(S_cut : ℝ)))
  have hV : 0 ≤ V := by
    unfold V
    positivity
  rw [signed_triple_eq d_J c' hD₀ T₀ h Q_set μ_wt]
  refine (norm_sum_const_le (B * (A * V)) ?_).trans_eq ?_
  · intro s hs
    have hsc : s ≤ c' := Nat.le_of_lt_succ (mem_range.mp hs)
    refine (norm_sum_const_le (A * V) ?_).trans
      (mul_le_mul_of_nonneg_right (hsm s hsc) (mul_nonneg hA0 hV))
    intro K hK
    by_cases hs_cut : s ≤ S_cut
    · have hpow := smooth_dvd_pow (mem_filter.mp hK).2
      refine (hsmall s hs_cut K.val K.2.1 K.2.2 hpow).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_left hV hA)
      unfold V
      rw [mul_comm U]
      exact mul_le_mul (pow_le_pow_right₀ hq1 (show d_J + (c' - s) ≤ d_J + c' by omega))
        (le_add_of_nonneg_right (Real.rpow_nonneg hq.le _)) hU (pow_nonneg hq.le _)
    · refine (large_factor_bound hsc K hμ hne_deg hdiv).trans (mul_le_mul_of_nonneg_left ?_ hA0)
      calc
        q ^ (d_J + (c' - s)) ≤ q ^ (d_J + c') * q ^ (-(S_cut : ℝ)) := by
          rw [Real.rpow_neg hq.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos hq S_cut), ← pow_add]
          exact pow_le_pow_right₀ hq1 (by omega)
        _ ≤ V := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hU) (pow_nonneg hq.le _)
  · rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    dsimp only [V, q]
    ring

end

set_option maxHeartbeats 1500000 in
/-- The estimate also accepts pointwise input via FruitG1Affine.Triple.small_factor_bound. -/
theorem signed_triple_congr_bound {F : Type*} [Field F] [Fintype F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∃ b : ℕ, 0 < C ∧
      ∀ {R' d_J c' S_cut n_deg : ℕ},
        d_J + c' ≤ n_deg →
        ∀ {D₀ T₀ h : F[X]}, D₀.Monic → D₀.natDegree ≤ n_deg →
        ∀ {Q_set : Finset (M F R')} {μ_wt : M F R' → ℂ},
          (∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1) →
          (∀ (J' : M F d_J) (C' : M F c'),
            T₀ * J'.val * C'.val - h ≠ 0 ∧ (T₀ * J'.val * C'.val - h).natDegree ≤ n_deg) →
          ∀ {U : ℝ}, 0 ≤ U →
          (∀ s ≤ S_cut, ∀ K : F[X], K.Monic → K.natDegree = s → K ∣ D₀ ^ K.natDegree →
            ‖∑ Q ∈ Q_set, μ_wt Q * shortSum d_J (c' - s) T₀ K h Q.val‖ ≤
              U * (Fintype.card F : ℝ) ^ (d_J + (c' - s))) →
          ‖∑ Q ∈ Q_set, μ_wt Q *
              ∑ C' : M F c', (if IsCoprime C'.val D₀ then (OddTwin.moebius F C'.val : ℂ) else 0) *
                ∑ J' : M F d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0‖ ≤
            C * ((n_deg : ℝ) + 1) ^ b *
              (Fintype.card F : ℝ) ^ (ε * (n_deg : ℝ)) *
              (Fintype.card F : ℝ) ^ (d_J + c') *
              (U + (Fintype.card F : ℝ) ^ (-(S_cut : ℝ))) := by
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by
    unfold δ
    positivity
  obtain ⟨Csm, hCsm, hsm⟩ := smoothCount_le_rpow (F := F) hδ
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := card_monicDivisors_le_rpow (F := F) hδ
  refine ⟨Csm * (Cdiv + 1), 1, by positivity, ?_⟩
  intro R' d_J c' S_cut n_deg hn D₀ T₀ h hD₀ hDdeg Q_set μ_wt hμ hne_deg U hU hsmall
  let q : ℝ := Fintype.card F
  have hq1 : 1 ≤ q := (show 1 < q from Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))).le
  have hq : 0 < q := zero_lt_one.trans_le hq1
  let A := (Cdiv + 1) * q ^ (δ * (n_deg : ℝ))
  let B := Csm * q ^ (δ * (2 * (n_deg : ℝ)))
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hCdiv.le)
    (Real.one_le_rpow hq1 (by positivity))
  have hA' (P : F[X]) (hP : P ≠ 0) (hp : P.natDegree ≤ n_deg) :
      ((monicDivisors P).card : ℝ) ≤ A := by
    refine (hdiv P hP).trans ?_
    unfold A
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_le_rpow_of_exponent_le hq1
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) hδ.le))
      (Real.rpow_nonneg hq.le _) (by positivity)
  have hB' (s : ℕ) (hs : s ≤ c') : (smoothCount D₀ s : ℝ) ≤ B := by
    have hdeg : ((s + D₀.natDegree : ℕ) : ℝ) ≤ 2 * (n_deg : ℝ) := by
      exact_mod_cast (show s + D₀.natDegree ≤ 2 * n_deg by omega)
    exact (hsm D₀ hD₀.ne_zero s).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left hdeg hδ.le)) hCsm.le)
  have hBA : B * A = Csm * (Cdiv + 1) * q ^ (ε * (n_deg : ℝ)) := by
    dsimp only [B, A]
    have hexp : δ * (2 * (n_deg : ℝ)) + δ * (n_deg : ℝ) = ε * (n_deg : ℝ) := by
      unfold δ
      ring
    rw [mul_mul_mul_comm, ← Real.rpow_add hq, hexp]
  have hfinite := FruitG1Affine.MeanSieve.signed_triple_mass_bound hD₀.ne_zero hμ hne_deg hA hA' hB' hU hsmall
  refine hfinite.trans ?_
  rw [hBA, pow_one]
  have hcn : (c' : ℝ) + 1 ≤ (n_deg : ℝ) + 1 := by
    exact_mod_cast (show c' + 1 ≤ n_deg + 1 by omega)
  rw [← mul_assoc ((c' : ℝ) + 1), mul_comm ((c' : ℝ) + 1)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left hcn (by positivity)

end FruitG1Affine.MeanSieve
end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from FruitG1Affine.Signed and the Goldbach proof library module
Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge02.
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
The original file credits the MIT License. The first coefficient may be
any bounded weight. The smooth multiplier stays inside the average and
the modulus map is inverted before applying the short-product estimate.
-/

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Bridge

namespace FruitG1Affine.MeanSieve

section

variable {K : Type} [Field K]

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

private theorem moebius_mul_coprime_split {D₀ C' : K[X]} (hD₀sq : Squarefree D₀) :
    (OddTwin.moebius K (D₀ * C') : ℂ) =
      (OddTwin.moebius K D₀ : ℂ) * (if IsCoprime C' D₀ then (OddTwin.moebius K C' : ℂ) else 0) := by
  by_cases hcop : IsCoprime C' D₀
  · rw [ite_eq_left hcop]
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
  · rw [ite_eq_right hcop, mul_zero]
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

end

set_option maxHeartbeats 2000000 in
/-- Fixed-degree upper sieve with a short-product average over the first divisor. -/
theorem fixed_deg_signed_upper_bound {K : Type} [Field K] [Fintype K]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C : ℝ, ∃ b : ℕ, 0 < C ∧
      ∀ (_ : 3 ≤ Fintype.card K) {n y d₁ d₂ K_sieve D_max S_cut : ℕ},
        d₂ ≤ n →
        Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max →
        D_max ≤ d₂ → S_cut + D_max ≤ n - d₂ →
        ∀ {a : K}, a ≠ 0 → ∀ {h : K[X]}, h - Polynomial.C (1 - a) * X ^ n ∈ dswV K n →
        ∀ (w : K[X] → ℂ), (∀ A, ‖w A‖ ≤ 1) →
        ∀ {U : ℝ}, 0 ≤ U →
        (∀ d c : ℕ, d ≤ d₂ → d₂ ≤ d + D_max →
          ∀ W T : K[X], W.Monic → T.Monic →
            W.natDegree ≤ D_max → T.natDegree ≤ 2 * D_max + S_cut →
            T.natDegree + d + c = n → Squarefree W → IsCoprime h W → IsCoprime T W →
            (∀ A ∈ A0Good K (n - d₁) y h, IsCoprime T A.val ∧ IsCoprime W A.val) →
            ‖∑ A ∈ A0Good K (n - d₁) y h, w A.val *
                FruitG1Affine.Reduction.productSum d c (A.val * W) T h‖ ≤
              U * (Fintype.card K : ℝ) ^ (d + c)) →
        let R₀ := n - d₁
        let c₀ := n - d₂
        ‖∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            if A₀.val ∣ J.val * C.val - h then
              (w A₀.val * (OddTwin.moebius K C.val : ℂ)) *
                (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ)
            else 0‖ ≤
          C * ((n : ℝ) + 1) ^ b * (Fintype.card K : ℝ) ^ (ε₀ * (n : ℝ)) *
            (Fintype.card K : ℝ) ^ (n + 3 * D_max) *
            (U + (Fintype.card K : ℝ) ^ (-(S_cut : ℝ))) := by
  obtain ⟨Csig, b, hCsig, hsig⟩ :=
    FruitG1Affine.MeanSieve.signed_triple_congr_bound (F := K) hε₀
  refine ⟨2 * Csig, b, by positivity, ?_⟩
  intro hq n y d₁ d₂ K_sieve D_max S_cut hd₂ hDmax hD_d₂ hSc a ha h hh w hw U hU hshort
  dsimp only
  let R₀ := n - d₁
  let c₀ := n - d₂
  let q : ℝ := Fintype.card K
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  let B := Csig * ((n : ℝ) + 1) ^ b * q ^ (ε₀ * (n : ℝ)) * q ^ n *
    (U + q ^ (-(S_cut : ℝ)))
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  -- Put the congruence into the summation domain before expanding the upper sieve.
  let Ω_all : Finset (Σ _ : OddTwin.M K R₀, OddTwin.M K d₂ × OddTwin.M K c₀) :=
    (A0Good K R₀ y h).sigma fun A₀ =>
      (Finset.univ : Finset (OddTwin.M K d₂ × OddTwin.M K c₀)).filter (fun p => A₀.val ∣ p.1.val * p.2.val - h)
  let bad_all : (Σ _ : OddTwin.M K R₀, OddTwin.M K d₂ × OddTwin.M K c₀) → K[X] → Prop :=
    fun x P => badAt h x.2 P
  let c_all : (Σ _ : OddTwin.M K R₀, OddTwin.M K d₂ × OddTwin.M K c₀) → ℂ :=
    fun x => w x.1.val * (OddTwin.moebius K x.2.2.val : ℂ)
  have hΩ_eq :
      (∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h then
            (w A₀.val * (OddTwin.moebius K C.val : ℂ)) *
              (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ)
          else 0) =
        ∑ x ∈ Ω_all, c_all x * (eventUpperInd (F := K) y K_sieve bad_all x : ℂ) := by
    dsimp only [Ω_all, bad_all, c_all]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun A₀ _ => ?_
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun C _ => ?_
    by_cases hA : A₀.val ∣ J.val * C.val - h
    · rw [ite_eq_left hA, ite_eq_left hA]; rfl
    · rw [ite_eq_right hA, ite_eq_right hA]
  rw [hΩ_eq]
  refine (norm_sum_eventUpperInd_le y K_sieve Ω_all bad_all c_all).trans ?_
  have hL_bound : ∀ L ∈ validUpperSubsets K y K_sieve,
      ‖∑ x ∈ Ω_all, if ∀ P ∈ L, bad_all x P then c_all x else 0‖ ≤
        q ^ (2 * D_max) * B := by
    intro L hL
    have hLsub : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
    have hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max := (validUpperSubsets_natDegree_le hL).trans hDmax
    -- Expand the four choices for each small prime.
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
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
    rw [hexp_L]
    refine (norm_sum_le _ _).trans ?_
    have hf_bound : ∀ f ∈ L.pi (primeChoices h),
        ‖(∏ P ∈ L.attach, (choiceSign (f P.1 P.2) : ℂ)) *
            ∑ x ∈ Ω_all,
              if tripleD0 L f ∣ x.2.2.val ∧ tripleD0' L f ∣ x.2.1.val ∧
                  tripleW0 L f ∣ x.2.1.val * x.2.2.val - h
              then c_all x else 0‖ ≤ B := by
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
      have hd_range : d_J ≤ d₂ ∧ d₂ ≤ d_J + D_max := by
        dsimp only [d_J]
        omega
      have hSc' : S_cut ≤ c' := by
        dsimp only [c', c₀]
        omega
      have hT₀m : T₀.Monic := hD₀m.mul hD₀'m
      have hT₀deg : T₀.natDegree = D₀.natDegree + D₀'.natDegree :=
        hD₀m.natDegree_mul hD₀'m
      have htotal : T₀.natDegree + d_J + c' = n := by
        dsimp only [d_J, c', c₀]
        omega
      have hdim : d_J + c' ≤ n := by omega
      -- Image `Q_set` of `A₀ ∈ A0Good` under `A₀ ↦ A₀ * W₀`.
      let toQ : OddTwin.M K R₀ → OddTwin.M K R' := fun A₀ =>
        ⟨A₀.val * W₀, A₀.2.1.mul hW₀m, by rw [A₀.2.1.natDegree_mul hW₀m, A₀.2.2]⟩
      let Q_set : Finset (OddTwin.M K R') := (A0Good K R₀ y h).image toQ
      let μ_wt : OddTwin.M K R' → ℂ := fun Q => w (Q.val / W₀)
      have htoQ_inj : Set.InjOn toQ (A0Good K R₀ y h : Set _) := fun A₁ _ A₂ _ heq =>
        Subtype.ext (mul_right_cancel₀ hW₀m.ne_zero (congrArg Subtype.val heq))
      have hμ_toQ : ∀ A₀ : OddTwin.M K R₀, μ_wt (toQ A₀) = w A₀.val := fun A₀ => by
        dsimp only [μ_wt, toQ]
        have hdiv_eq : A₀.val * W₀ / W₀ = A₀.val :=
          mul_right_cancel₀ hW₀m.ne_zero (by rw [mul_comm, EuclideanDomain.mul_div_cancel' hW₀m.ne_zero (dvd_mul_left W₀ A₀.val)])
        rw [hdiv_eq]
      -- Combine the two congruences modulo A₀ and W₀, and extract the forced divisors.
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
        have hinner :
            (∑ p ∈ (Finset.univ : Finset (OddTwin.M K d₂ × OddTwin.M K c₀)).filter
                  (fun p => A₀.val ∣ p.1.val * p.2.val - h),
                if D₀ ∣ p.2.val ∧ D₀' ∣ p.1.val ∧ W₀ ∣ p.1.val * p.2.val - h then
                  w A₀.val * (OddTwin.moebius K p.2.val : ℂ)
                else 0) =
              w A₀.val * ((OddTwin.moebius K D₀ : ℂ) *
                ∑ C' : OddTwin.M K c', (if IsCoprime C'.val D₀ then (OddTwin.moebius K C'.val : ℂ) else 0) *
                  ∑ J' : OddTwin.M K d_J, if (toQ A₀).val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) := by
          rw [← Finset.sum_filter, Finset.filter_filter]
          -- Collapse RHS to a sum over `p' ∈ univ.filter (fun p' => Q ∣ T₀ * p'.1 * p'.2 - h)`.
          have hR_col :
              w A₀.val * ((OddTwin.moebius K D₀ : ℂ) *
                  ∑ C' : OddTwin.M K c', (if IsCoprime C'.val D₀ then (OddTwin.moebius K C'.val : ℂ) else 0) *
                    ∑ J' : OddTwin.M K d_J, if (toQ A₀).val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) =
                ∑ p' ∈ (Finset.univ : Finset (OddTwin.M K d_J × OddTwin.M K c')).filter
                    (fun p' => (toQ A₀).val ∣ T₀ * p'.1.val * p'.2.val - h),
                  w A₀.val * (OddTwin.moebius K (D₀ * p'.2.val) : ℂ) := by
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
            show w A₀.val * (OddTwin.moebius K C.val : ℂ) =
                w A₀.val * (OddTwin.moebius K (D₀ * (C.val / D₀)) : ℂ)
            rw [EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C]
        exact hinner
      rw [hrew, norm_mul]
      have hmuD₀ : ‖(OddTwin.moebius K D₀ : ℂ)‖ ≤ 1 := by
        unfold OddTwin.moebius; rw [hD₀sq.moebius_eq]; simp
      refine (mul_le_mul_of_nonneg_right hmuD₀ (norm_nonneg _)).trans ?_
      rw [one_mul]
      have hTA : ∀ A₀ ∈ A0Good K R₀ y h, IsCoprime T₀ A₀.val ∧ IsCoprime W₀ A₀.val := by
        intro A₀ hA₀
        obtain ⟨_, _, hA₀sm, _⟩ := mem_filter.mp hA₀
        refine ⟨?_, tripleW0_isCoprime_of_smallAvoid hLsub f hA₀sm⟩
        refine IsCoprime.mul_left ?_ ?_
        · unfold D₀ tripleD0
          exact IsCoprime.prod_left fun P _ =>
            (mem_smallPrimes.mp (hLsub P.2)).2.1.coprime_iff_not_dvd.mpr (hA₀sm P.1 (hLsub P.2))
        · unfold D₀' tripleD0'
          exact IsCoprime.prod_left fun P _ =>
            (mem_smallPrimes.mp (hLsub P.2)).2.1.coprime_iff_not_dvd.mpr (hA₀sm P.1 (hLsub P.2))
      have hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1 := fun Q _ => hw (Q.val / W₀)
      have hne_deg : ∀ (J' : OddTwin.M K d_J) (C' : OddTwin.M K c'),
          T₀ * J'.val * C'.val - h ≠ 0 ∧ (T₀ * J'.val * C'.val - h).natDegree ≤ n := fun J' C' => by
        have hG : T₀ * J'.val * C'.val ∈ OddTwin.M K n := by
          refine ⟨(hT₀m.mul J'.2.1).mul C'.2.1, ?_⟩
          rw [(hT₀m.mul J'.2.1).natDegree_mul C'.2.1, hT₀m.natDegree_mul J'.2.1,
            J'.2.2, C'.2.2, htotal]
        have hsub := sub_h_ne_zero_and_deg ha hh hG
        exact ⟨hsub.1, hsub.2.le⟩
      refine (hsig (R' := R') (d_J := d_J) (c' := c') (S_cut := S_cut) (n_deg := n)
        hdim (D₀ := D₀) (T₀ := T₀) (h := h) hD₀m
        (hD₀deg.trans (hD_d₂.trans hd₂)) (Q_set := Q_set) (μ_wt := μ_wt)
        hμ hne_deg hU ?_).trans ?_
      · intro s hs L' hL'm hL'deg hL'dvd
        have hcop : ∀ G : K[X], IsCoprime T₀ G → IsCoprime (T₀ * L') G := by
          intro G hTG
          have hDG : IsCoprime D₀ G := hTG.of_mul_left_left
          have hpow : IsCoprime (D₀ ^ L'.natDegree) G := hDG.pow_left
          exact hTG.mul_left (hpow.of_isCoprime_of_dvd_left hL'dvd)
        have hdeg : (T₀ * L').natDegree = T₀.natDegree + s := by
          rw [hT₀m.natDegree_mul hL'm, hL'deg]
        have hbound : (T₀ * L').natDegree ≤ 2 * D_max + S_cut := by omega
        have heq : (T₀ * L').natDegree + d_J + (c' - s) = n := by omega
        have hTW : IsCoprime (T₀ * L') W₀ :=
          hcop W₀ (tripleW0_isCoprime_D0_mul_D0' hLsub f).symm
        have hmean := hshort d_J (c' - s) hd_range.1 hd_range.2 W₀ (T₀ * L')
          hW₀m (hT₀m.mul hL'm) hW₀deg hbound heq hW₀sq
          (tripleW0_isCoprime_h hLsub hf).symm hTW
          (fun A hA => ⟨hcop A.val (hTA A hA).1, (hTA A hA).2⟩)
        -- Reindex the whole sum, preserving cancellation across the moduli.
        dsimp only [Q_set]
        rw [Finset.sum_image htoQ_inj]
        simp_rw [hμ_toQ]
        exact hmean
      · dsimp only [B]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_ge1 hdim) (by positivity)
    calc
      ∑ f ∈ L.pi (primeChoices h), ‖_‖
          ≤ ∑ _f ∈ L.pi (primeChoices h), B := Finset.sum_le_sum hf_bound
      _ = ((L.pi (primeChoices h)).card : ℝ) * B := by simp
      _ ≤ q ^ (2 * D_max) * B :=
        mul_le_mul_of_nonneg_right (card_pi_primeChoices_le hLsub hLdeg hq h) hB
  -- Count the subsets by degree of their squarefree products.
  have hcard_L : ((validUpperSubsets K y K_sieve).card : ℝ) ≤ 2 * q ^ D_max := by
    have hsub : validUpperSubsets K y K_sieve ⊆
        (smallPrimes (F := K) y).powerset.filter (fun L => (∏ P ∈ L, P).natDegree ≤ D_max) :=
      fun L hL => mem_filter.mpr ⟨mem_powerset.mpr (mem_validUpperSubsets.mp hL).1,
        (validUpperSubsets_natDegree_le hL).trans hDmax⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((validUpperSubsets K y K_sieve).card : ℝ) ≤ _).trans
      card_smallPrimes_subsets_deg_le
  calc
    ∑ L ∈ validUpperSubsets K y K_sieve, ‖_‖
        ≤ ∑ _L ∈ validUpperSubsets K y K_sieve, q ^ (2 * D_max) * B :=
      Finset.sum_le_sum hL_bound
    _ = ((validUpperSubsets K y K_sieve).card : ℝ) * (q ^ (2 * D_max) * B) := by simp
    _ ≤ (2 * q ^ D_max) * (q ^ (2 * D_max) * B) :=
      mul_le_mul_of_nonneg_right hcard_L (by positivity)
    _ = 2 * Csig * ((n : ℝ) + 1) ^ b * q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) *
          (U + q ^ (-(S_cut : ℝ))) := by
      have hpow : q ^ (n + 3 * D_max) = q ^ n * q ^ (2 * D_max) * q ^ D_max := by
        rw [← pow_add, ← pow_add, show n + 2 * D_max + D_max = n + 3 * D_max by omega]
      rw [hpow]
      dsimp only [B]
      ring


end FruitG1Affine.MeanSieve
end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from FruitG1Affine.Emp and Conjectures.TwinPrimes.OddtwinFourMarginCell.Emp
in the Goldbach proof library (Apache-2.0). The first mark uses the parity
cut. The sieve error is valid for arbitrary bounded weights. The short bound
keeps the sum over the first divisor inside the norm throughout.
-/

namespace FruitG1Affine.MeanSieve

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough OddTwin.Char3ReflectionEngine
open OddTwin.Char3Prop26Closure OddtwinFourMarginCellProof
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge Conjectures.Goldbach.DswProp26Bridge02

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

private lemma box_degree_bound {q γ κ ρ : ℝ} {n y K_sieve D_max : ℕ}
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

private lemma box_event_error {K : Type} [Field K] [Fintype K]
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
    (hκ : 0 < κ) (hy_ge : κ * (n : ℝ) - 1 < (y : ℝ)) (hy_le_n : y ≤ n)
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
    linarith only [hε1, hy_ge, mul_nonneg hκ.le hn_posR.le]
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

private lemma box_signed_term {n B D_max S_cut : ℕ} {ρ θ q ε₀ Csig η : ℝ}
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
    (hd₁v : 17 / 50 * (n : ℝ) ≤ (d₁ : ℝ)) (hd₁W : (d₁ : ℝ) ≤ 19 / 40 * (n : ℝ))
    (hd₂u : 17 / 50 * (n : ℝ) ≤ (d₂ : ℝ)) (hd₂U : (d₂ : ℝ) ≤ 19 / 40 * (n : ℝ)) :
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

set_option maxHeartbeats 4000000 in
theorem emp_bound (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p] (hp : 3 ≤ p)
    {r a b l e : ℝ} (ha : 17/50 ≤ a) (hab : a < b) (hb : b ≤ 19/40)
    (hl : 37/100 ≤ l) (hle : l < e) (he : e ≤ 19/40)
    (hr : FruitG1Affine.Average.MeanReady K r a b l e) {ε : ℝ} (hε : 0 < ε) :
    ∃ k_e : ℝ, 0 < k_e ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k_e →
      ∀ᶠ n : ℕ in Filter.atTop,
        let y := ⌊κ * (n : ℝ)⌋₊
        ∀ (s : Kˣ) (h : K[X]), h ≠ 0 → h - C (1 - (s : K)) * X ^ n ∈ dswV K n →
          ‖∑ F ∈ dswM K n,
            let G := C (s : K) * F + h
            if dswRough K y (F * G) then
              ((FruitG1Affine.Average.evenMark r n l e ((normalizedFactors F).map Polynomial.natDegree) : ℝ) : ℂ) *
              ((ZcBox n a b (1/3) ((normalizedFactors G).map Polynomial.natDegree) : ℝ) : ℂ)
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
  obtain ⟨θ, hθ, hready⟩ := hr
  let ρ : ℝ := min θ 1
  have hρ_pos : 0 < ρ := lt_min hθ zero_lt_one
  have hρθ : ρ ≤ θ := min_le_left _ _
  have hρ_one : ρ ≤ 1 := min_le_right _ _
  let ε₀ : ℝ := ρ / 1600
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨Csig, B, hCsig, hsig_main⟩ :=
    FruitG1Affine.MeanSieve.fixed_deg_signed_upper_bound (K := K) hε₀_pos
  let C_tail : ℝ := 32 * Real.exp (4 * q) * (2 : ℝ) ^ 19 * (4 * (Nat.factorial 9 : ℝ))
  let M_tail : ℕ := Nat.ceil (4 * C_tail / ε) + 12
  let γ : ℝ := ρ / 10000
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
  obtain ⟨N3, hN3⟩ := poly_mul_q_neg_le_eventually hq3 (A := 2 * Csig * q) (by positivity)
    (c := ρ / 32) (by positivity) (B + 7) hη_pos
  filter_upwards [Filter.eventually_ge_atTop N1, Filter.eventually_ge_atTop N2,
    Filter.eventually_ge_atTop N3,
    Filter.eventually_ge_atTop (40000 * (Fintype.card K + 10)),
    Filter.eventually_ge_atTop (Nat.ceil (40000 * (q + 10) / ρ)), hready]
    with n hn_N1 hn_N2 hn_N3 hn_q hn_lin hready_n
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_q
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ρq : 40000 * (q + 10) / ρ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_lin)
  have hρn_ge : 40000 * (q + 10) ≤ ρ * (n : ℝ) := by
    exact ((div_le_iff₀ hρ_pos).mp hn_ρq).trans_eq (mul_comm _ _)
  dsimp only
  let y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
  have hy_ge : κ * (n : ℝ) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
  have hy_le_n : y ≤ n := by
    have h1 : κ * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith only [hκ_le1])
    exact Nat.cast_le.mp (hy_le.trans h1)
  have hyn : (y : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hy_le_n) le_rfl
  intro s h hh_ne hh
  have hgood : FruitG1Affine.Reduction.Good n s h := ⟨hh_ne, mem_dswV_iff.mp hh⟩
  have hbi : e < 1 / 2 := by linarith only [he]
  have hbj : b < 1 / 2 := by linarith only [hb]
  rw [FruitG1Affine.MeanSlices.weighted_sum_eq_deg_slices r hbi hbj s.ne_zero hh]
  have hw : ∀ A : K[X], ‖FruitG1Affine.Average.evenWeight r n A‖ ≤ 1 :=
    FruitG1Affine.Average.norm_evenWeight_le r n
  let Dbox := (Finset.range (n + 1)).filter (fun r : ℕ => ((r : ℝ) / n) ∈ Set.Ico l e)
  let Ebox := (Finset.range (n + 1)).filter (fun r : ℕ => ((r : ℝ) / n) ∈ Set.Ico a b)
  have hdens_lb : (1 / 3 : ℝ) ^ (Fintype.card K + 3) / ((y : ℝ) + 1) ^ 3 ≤ dswDensity K y h := by
    rw [dswDensity_eq_smallPrimes]; exact density_lower_bound hq y h
  have hdens_nn : 0 ≤ dswDensity K y h := le_trans (by positivity) hdens_lb
  have hRHS_lb := box_density_scale hε hq_pos (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (Fintype.card K + 3))
    hn_posR hyn hdens_lb
  let D_max : ℕ := Fintype.card K + (4 * K_sieve + 6) * y
  let gap : ℕ := n / 400
  let S_cut : ℕ := ⌊(ρ / 16) * (n : ℝ)⌋₊
  have hcast : (D_max : ℝ) = q + (4 * (K_sieve : ℝ) + 6) * (y : ℝ) := by
    simp only [D_max, q, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hγ1 : γ ≤ 1 / 2000 := by
    dsimp only [γ]
    linarith only [hρ_one]
  have hDmax_ρ := box_degree_bound (γ := γ) (ρ := ρ) rfl hγ_pos hγ1
    hκ_pos hκ_γ hK_le_inv hρn_ge hy_le hcast
  have hDmax_4k : (D_max : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) :=
    hDmax_ρ.trans (mul_le_mul_of_nonneg_right (by linarith only [hρ_one]) hn_posR.le)
  have hS_le : (S_cut : ℝ) ≤ (ρ / 16) * (n : ℝ) := Nat.floor_le (by positivity)
  have hS_ge : (ρ / 16) * (n : ℝ) - 1 < (S_cut : ℝ) := Nat.sub_one_lt_floor _
  have hρn : 0 ≤ ρ * (n : ℝ) := by positivity
  have hS_small : (S_cut : ℝ) ≤ 1 / 16 * (n : ℝ) :=
    hS_le.trans (mul_le_mul_of_nonneg_right (by linarith only [hρ_one]) hn_posR.le)
  -- Both forced divisors and the short convolution factor fit in the same window.
  have hwindow : 2 * (D_max : ℝ) + S_cut ≤ θ * (n : ℝ) := by
    linarith only [hDmax_ρ, hS_le, hρn, mul_le_mul_of_nonneg_right hρθ hn_posR.le]
  have hDθ : (D_max : ℝ) ≤ θ * (n : ℝ) := by
    linarith only [hwindow, Nat.cast_nonneg (α := ℝ) D_max, Nat.cast_nonneg (α := ℝ) S_cut]
  have hSθ : (S_cut : ℝ) ≤ θ * (n : ℝ) := by
    linarith only [hwindow, Nat.cast_nonneg (α := ℝ) D_max]
  have hyθ : (y : ℝ) ≤ θ * (n : ℝ) := by
    have hyD : y ≤ D_max :=
      (Nat.le_mul_of_pos_left y (show 0 < 4 * K_sieve + 6 by omega)).trans (Nat.le_add_left _ _)
    exact (Nat.cast_le.mpr hyD).trans hDθ
  let B_slice : ℝ :=
    ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) +
    2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
    4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) +
    Csig * ((n : ℝ) + 1) ^ B * q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) *
      (q ^ (-θ * (n : ℝ)) + q ^ (-(S_cut : ℝ)))
  have hB_nn : 0 ≤ B_slice := by positivity
  have hslice_bd : ∀ d₁ ∈ Dbox, ∀ d₂ ∈ Ebox,
      ‖((((d₁ : ℝ) / n - 1/3 : ℝ) : ℂ) * (((d₂ : ℝ) / n - 1/3 : ℝ) : ℂ)) *
          ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
            if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
              FruitG1Affine.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ)
            else 0‖ ≤ B_slice := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨hd₁r, hd₁lo, hd₁hi⟩ := mem_filter.mp hd₁
    obtain ⟨hd₂r, hd₂lo, hd₂hi⟩ := mem_filter.mp hd₂
    have hd₁_le : d₁ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd₁r)
    have hd₂_le : d₂ ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd₂r)
    have hd₁v : 17 / 50 * (n : ℝ) ≤ (d₁ : ℝ) :=
      (le_div_iff₀ hn_posR).mp (by linarith only [hl, hd₁lo])
    have hd₁W : (d₁ : ℝ) ≤ 19 / 40 * (n : ℝ) :=
      (div_le_iff₀ hn_posR).mp (hd₁hi.le.trans he)
    have hd₂u : 17 / 50 * (n : ℝ) ≤ (d₂ : ℝ) :=
      (le_div_iff₀ hn_posR).mp (ha.trans hd₂lo)
    have hd₂U : (d₂ : ℝ) ≤ 19 / 40 * (n : ℝ) :=
      (div_le_iff₀ hn_posR).mp (hd₂hi.le.trans hb)
    rw [norm_mul]
    have hw_le1 : ‖((((d₁ : ℝ) / n - 1/3 : ℝ) : ℂ) * (((d₂ : ℝ) / n - 1/3 : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |(d₁ : ℝ) / n - 1/3| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [hl, hd₁lo, hd₁hi, hbi]
      have h2 : |(d₂ : ℝ) / n - 1/3| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith only [ha, hd₂lo, hd₂hi, hbj]
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    refine (mul_le_mul_of_nonneg_right hw_le1 (norm_nonneg _)).trans ?_
    rw [one_mul]
    let R₀ := n - d₁
    let c₀ := n - d₂
    let S_orig : ℂ := ∑ A₀ : OddTwin.M K R₀, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
        FruitG1Affine.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ) else 0
    let S_good : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h ∧ (∀ P ∈ smallPrimes (F := K) y, ¬ badAt h (J, C) P) then
        FruitG1Affine.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ) else 0
    let S_upper : ℂ := ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
      if A₀.val ∣ J.val * C.val - h then
        (FruitG1Affine.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ)) *
          (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ) else 0
    have htri : ‖S_orig‖ ≤ ‖S_orig - S_good‖ + ‖S_good - S_upper‖ + ‖S_upper‖ := by
      have h1 : S_orig = (S_orig - S_good) + (S_good - S_upper) + S_upper := by
        rw [add_assoc, sub_add_cancel, sub_add_cancel]
      conv_lhs => rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hP1 : ‖S_orig - S_good‖ ≤ ((n : ℝ) + 4) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ (n - y) :=
      FruitG1Affine.MeanSieve.drop_squareful_error (FruitG1Affine.Average.evenWeight r n) hw
        hd₁_le hd₂_le s.ne_zero hh_ne hh hCdiv hdiv
    have hP2_le : ‖S_good - S_upper‖ ≤
        ∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h then
            eventUpperInd (F := K) y K_sieve (badAt h) (J, C) - eventAvoidInd (F := K) y (badAt h) (J, C)
          else 0 :=
      box_event_error (FruitG1Affine.Average.evenWeight r n) hw h R₀ d₂ c₀ y K_sieve
    obtain ⟨hR₀_y, hD_d₁, hD_d₂, hD_c₀, hgap_c₀, hgap_d₂, hgap_R₀, hgap_half⟩ :=
      box_slice_gaps hn_q hn_posR hκ_le1 hy_le hDmax_4k hd₁_le hd₂_le hd₁v hd₁W hd₂u hd₂U
    have hP2 : ‖S_good - S_upper‖ ≤
        2 * Real.exp (4 * q) * ((2 : ℝ) ^ 19 / (4 : ℝ) ^ K_sieve) * q ^ n * dswDensity K y h / ((y : ℝ) + 1) ^ 2 +
        4 * ((y : ℝ) + 1) * Cdiv ^ 2 * q ^ (2 * ε₁ * (n : ℝ)) * q ^ ((n + 3 * D_max : ℤ) - (gap : ℤ)) :=
      hP2_le.trans (fixed_deg_unsigned_tail_bound hq hψ hd₁_le hd₂_le hK10 (le_refl _) hR₀_y
        hD_d₂ hD_c₀ hD_d₁ hgap_c₀ hgap_d₂ hgap_R₀ hgap_half hCdiv hε₁_pos.le hdiv)
    have hSc : S_cut + D_max ≤ n - d₂ := by
      have hsum : (S_cut : ℝ) + D_max + d₂ ≤ (n : ℝ) := by
        linarith only [hS_small, hDmax_4k, hd₂U, hn_posR]
      have hnat : S_cut + D_max + d₂ ≤ n := by exact_mod_cast hsum
      omega
    have hP3 : ‖S_upper‖ ≤
        Csig * ((n : ℝ) + 1) ^ B * q ^ (ε₀ * (n : ℝ)) * q ^ (n + 3 * D_max) *
          (q ^ (-θ * (n : ℝ)) + q ^ (-(S_cut : ℝ))) := by
      refine hsig_main hq (y := y) (d₁ := d₁) (K_sieve := K_sieve) (D_max := D_max)
        hd₂_le (le_refl _) hD_d₂ hSc s.ne_zero hh (FruitG1Affine.Average.evenWeight r n) hw
        (U := q ^ (-θ * (n : ℝ))) (by positivity) ?_
      intro d c hd hd₂d W T hWm hTm hWdeg hTdeg hsum hWsq hhW hTW hA
      have hd' : (d₂ : ℝ) ≤ (d : ℝ) + θ * n := by
        have hcastd : (d₂ : ℝ) ≤ (d : ℝ) + D_max := by exact_mod_cast hd₂d
        exact hcastd.trans (add_le_add le_rfl hDθ)
      have hWθ : (W.natDegree : ℝ) ≤ θ * n := (Nat.cast_le.mpr hWdeg).trans hDθ
      have hTθ : (T.natDegree : ℝ) ≤ θ * n := by
        have hcastT : (T.natDegree : ℝ) ≤ 2 * (D_max : ℝ) + S_cut := by exact_mod_cast hTdeg
        exact hcastT.trans hwindow
      exact hready_n s h hgood d₁ d₂ ⟨hd₁lo, hd₁hi⟩ ⟨hd₂lo, hd₂hi⟩
        y d c hyθ hd hd' W T hWm hTm (hWdeg.trans (hD_d₂.trans hd₂_le)) hWθ hTθ
        hsum hWsq hhW hTW hA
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
          ((((d₁ : ℝ) / n - 1/3 : ℝ) : ℂ) * (((d₂ : ℝ) / n - 1/3 : ℝ) : ℂ)) *
            ∑ A₀ : OddTwin.M K (n - d₁), ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K (n - d₂),
              if A₀.val ∣ J.val * C.val - h ∧ dswRough K y ((J.val * C.val - h) * (J.val * C.val)) then
                FruitG1Affine.Average.evenWeight r n A₀.val * (OddTwin.moebius K C.val : ℂ)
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
  have hQ1 := (box_squareful_term (ε₁ := ε₁) hq_ge1 hn_posR hκ_pos hy_ge hy_le_n
    (min_le_left _ _) (hN1 n hn_N1)).trans hRHS_lb
  have hQ2 := box_sieve_term hq_pos hdens_nn hn_pos hκ_pos hy_ge h4K_tail
  have hQ3 := (box_gap_term (gap := gap) (ε₁ := ε₁) hq_ge1 hyn hDmax_4k rfl
    (min_le_right _ _) (hN2 n hn_N2)).trans hRHS_lb
  have hQ4 := (box_signed_term (ε₀ := ε₀) (ρ := ρ) (B := B) hq_ge1 hCsig rfl
    hDmax_ρ hS_ge hSθ (hN3 n hn_N3)).trans hRHS_lb
  exact hsum_le.trans (box_four_terms hQ1 hQ2 hQ3 hQ4)

end FruitG1Affine.MeanSieve
end
