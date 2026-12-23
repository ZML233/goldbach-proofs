import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge01
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Triple

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge02
in the Goldbach proof library (Apache-2.0).
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
The original file credits the MIT License.
Here the fixed-degree upper sieve keeps the short products of Section 5,
with uniform bound U and a separate tail. The degree conditions and the
application of the triple sum estimate have been changed accordingly.
-/

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Bridge

namespace FruitG1Affine.Signed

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
/-- Fixed-degree signed upper sieve with a uniform short-product estimate. -/
theorem fixed_deg_signed_upper_bound {K : Type} [Field K] [Fintype K]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C : ℝ, ∃ b : ℕ, 0 < C ∧
      ∀ (_ : 3 ≤ Fintype.card K) {n y d₁ d₂ K_sieve D_max S_cut : ℕ},
        d₁ ≤ n → d₂ ≤ n →
        Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max →
        D_max ≤ d₂ → S_cut + D_max ≤ n - d₂ → 3 * D_max + S_cut ≤ d₁ →
        ∀ {a : K}, a ≠ 0 → ∀ {h : K[X]}, h - Polynomial.C (1 - a) * X ^ n ∈ dswV K n →
        ∀ {U : ℝ}, 0 ≤ U →
        (∀ N d m : ℕ, N ≤ n → n ≤ N + 2 * D_max + S_cut →
          d ≤ d₂ → d₂ ≤ d + D_max → n - d₁ ≤ m → m ≤ n - d₁ + D_max →
          ∀ Q T L : K[X], Q.Monic → Squarefree Q → Q.natDegree = m →
            IsCoprime (T * L) Q → IsCoprime h Q →
            ‖∑ C'' : OddTwin.M K (N - d), (OddTwin.moebius K C''.val : ℂ) *
                ∑ J' : OddTwin.M K d,
                  if Q ∣ (T * L) * (J'.val * C''.val) - h then (1 : ℂ) else 0‖ ≤
              U * (Fintype.card K : ℝ) ^ (N - m)) →
        let R₀ := n - d₁
        let c₀ := n - d₂
        ‖∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            if A₀.val ∣ J.val * C.val - h then
              ((OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)) *
                (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ)
            else 0‖ ≤
          C * ((n : ℝ) + 1) ^ b * (Fintype.card K : ℝ) ^ (ε₀ * (n : ℝ)) *
            (Fintype.card K : ℝ) ^ (n + 3 * D_max) *
            (U + (Fintype.card K : ℝ) ^ (-(S_cut : ℝ))) := by
  obtain ⟨Csig, b, hCsig, hsig⟩ :=
    FruitG1Affine.Triple.signed_triple_congr_bound (F := K) hε₀
  refine ⟨2 * Csig, b, by positivity, ?_⟩
  intro hq n y d₁ d₂ K_sieve D_max S_cut hd₁ hd₂ hDmax hD_d₂ hSc hroom a ha h hh U hU hshort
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
      have hm_range : n - d₁ ≤ R' ∧ R' ≤ n - d₁ + D_max := by
        dsimp only [R', R₀]
        omega
      have hSc' : S_cut ≤ c' := by
        dsimp only [c', c₀]
        omega
      have hdim : d_J + c' ≤ n ∧ n ≤ d_J + c' + 2 * D_max := by
        dsimp only [d_J, c', c₀]
        omega
      have hR' : R' + S_cut ≤ d_J + c' := by omega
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
      -- The modulus is squarefree and coprime to both T₀ and h.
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
      refine (hsig (R' := R') (d_J := d_J) (c' := c') (S_cut := S_cut) (n_deg := n)
        hSc' hR' hdim.1 (D₀ := D₀) (T₀ := T₀) (h := h) hD₀m
        (hD₀deg.trans (hD_d₂.trans hd₂)) (Q_set := Q_set) (μ_wt := μ_wt)
        hμ hne_deg hU ?_).trans ?_
      · intro s hs L' _ _ hL'dvd Q hQ
        -- Every prime of the extracted factor divides D₀, hence avoids Q.
        have hTQ : IsCoprime (D₀ * D₀') Q.val := hQT Q hQ
        have hpow : IsCoprime (D₀ ^ L'.natDegree) Q.val := hTQ.of_mul_left_left.pow_left
        have hTLQ : IsCoprime (T₀ * L') Q.val :=
          hTQ.mul_left (hpow.of_isCoprime_of_dvd_left hL'dvd)
        have hN : d_J + (c' - s) ≤ n := by omega
        have hnear : n ≤ d_J + (c' - s) + 2 * D_max + S_cut := by omega
        have hsum := hshort (d_J + (c' - s)) d_J R' hN hnear hd_range.1 hd_range.2
          hm_range.1 hm_range.2 Q.val T₀ L' Q.2.1 (hQsq Q hQ) Q.2.2 hTLQ (hQh Q hQ)
        rw [Nat.add_sub_cancel_left] at hsum
        exact hsum
      · dsimp only [B]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_ge1 hdim.1) (by positivity)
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

end FruitG1Affine.Signed
end
