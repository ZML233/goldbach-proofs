import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure03
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure04
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final09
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

namespace Conjectures.Goldbach.DswProp26Analytic

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ## Section 1: Nontrivial Additive Character and Exact Congruence Helpers -/

/-- Every finite field of characteristic `p` admits a nontrivial additive character `ψ : AddChar F ℂ`. -/
theorem exists_nontrivial_addChar (p : ℕ) [CharP F p] :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  exact ⟨canonicalChar F p, AddChar.traceChar_ne_one _⟩

/-- Number of monic degree-`d` polynomials divisible by a monic polynomial `Q` of degree `≤ d`. -/
theorem card_M_dvd_eq {d : ℕ} {Q : F[X]} (hQm : Q.Monic) (hQd : Q.natDegree ≤ d) :
    ((Finset.univ : Finset (M F d)).filter (fun A => Q ∣ A.val)).card =
      (Fintype.card F) ^ (d - Q.natDegree) := by
  have hbij : ((Finset.univ : Finset (M F d)).filter (fun A => Q ∣ A.val)).card =
      (Finset.univ : Finset (M F (d - Q.natDegree))).card := by
    refine Finset.card_bij (fun A hA => ⟨A.val / Q, ?_, ?_⟩) ?_ ?_ ?_
    · have hQA := (mem_filter.mp hA).2
      have hmul := EuclideanDomain.mul_div_cancel' hQm.ne_zero hQA
      have hlc : (Q * (A.val / Q)).leadingCoeff = 1 := by rw [hmul]; exact A.2.1.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hQm.leadingCoeff, one_mul] at hlc
      exact hlc
    · have hQA := (mem_filter.mp hA).2
      have hmul := EuclideanDomain.mul_div_cancel' hQm.ne_zero hQA
      have hne : A.val / Q ≠ 0 := fun hz => A.2.1.ne_zero (by rw [← hmul, hz, mul_zero])
      have hd := congrArg natDegree hmul
      rw [natDegree_mul hQm.ne_zero hne, A.2.2] at hd
      omega
    · intro _ _; exact mem_univ _
    · intro A₁ h₁ A₂ h₂ heq
      have h1 := EuclideanDomain.mul_div_cancel' hQm.ne_zero (mem_filter.mp h₁).2
      have h2 := EuclideanDomain.mul_div_cancel' hQm.ne_zero (mem_filter.mp h₂).2
      have hval : A₁.val / Q = A₂.val / Q := congrArg Subtype.val heq
      exact Subtype.ext (by rw [← h1, ← h2, hval])
    · intro B _
      have hprodm : (Q * B.val).Monic := hQm.mul B.2.1
      have hprodd : (Q * B.val).natDegree = d := by
        rw [hQm.natDegree_mul B.2.1, B.2.2]; omega
      refine ⟨⟨Q * B.val, hprodm, hprodd⟩, mem_filter.mpr ⟨mem_univ _, dvd_mul_right Q B.val⟩, ?_⟩
      exact Subtype.ext (mul_left_cancel₀ hQm.ne_zero
        (EuclideanDomain.mul_div_cancel' hQm.ne_zero (dvd_mul_right Q B.val)))
  rw [hbij, Finset.card_univ, card_M]

/-- Exact Euler product expansion over squarefree monic divisors. -/
theorem euler_prod_eq_sum_moebius {M : F[X]} (hMm : M.Monic) (hMsq : Squarefree M) :
    (∏ P ∈ factorSet M, (1 - ((Fintype.card F : ℝ) ^ P.natDegree)⁻¹)) =
      ∑ d ∈ monicDivisors M, (OddTwin.moebius F d : ℝ) * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹ := by
  have hfs : ∀ P ∈ factorSet M, P.Monic ∧ Irreducible P := fun P hP => by
    have h := (mem_factorSet hMm.ne_zero).mp hP; exact ⟨h.2.1, h.1⟩
  have hrw : (∏ P ∈ factorSet M, (1 - ((Fintype.card F : ℝ) ^ P.natDegree)⁻¹)) =
      ∏ P ∈ factorSet M, (1 + (-((Fintype.card F : ℝ) ^ P.natDegree)⁻¹)) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [hrw, Finset.prod_one_add]
  have hsqM : monicDivisors M = squarefreeMonicDivisors M := by
    ext d; rw [mem_monicDivisors_iff hMm.ne_zero, mem_squarefreeMonicDivisors hMsq]
  rw [hsqM]
  have hnf : ∀ S ⊆ factorSet M, normalizedFactors (factorProduct S) = S.val := fun S hS => by
    induction S using Finset.cons_induction with
    | empty => simp [factorProduct]
    | cons a s has ih =>
      have ha := hfs a (hS (mem_cons_self a s))
      have hs : s ⊆ factorSet M := fun P hP => hS (mem_cons_of_mem hP)
      have hsm : (factorProduct s).Monic := monic_prod_of_monic _ _ fun P hP => (hfs P (hs hP)).1
      rw [show factorProduct (cons a s has) = a * factorProduct s by unfold factorProduct; rw [Finset.prod_cons],
        normalizedFactors_mul ha.1.ne_zero hsm.ne_zero,
        normalizedFactors_irreducible ha.2, ha.1.normalize_eq_self, ih hs,
        Finset.cons_val, Multiset.singleton_add]
  refine Finset.sum_bij (fun S _ => factorProduct S) ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_image.mpr ⟨S, hS, rfl⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hv : S₁.val = S₂.val := by
      rw [← hnf S₁ (mem_powerset.mp hS₁), ← hnf S₂ (mem_powerset.mp hS₂), heq]
    exact Finset.val_injective hv
  · intro d hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    exact ⟨S, hS, rfl⟩
  · intro S hS
    have hSs := mem_powerset.mp hS
    have hmonS : ∀ P ∈ S, P.Monic := fun P hP => (hfs P (hSs hP)).1
    have hdegS : (factorProduct S).natDegree = ∑ P ∈ S, P.natDegree :=
      Polynomial.natDegree_prod_of_monic _ _ hmonS
    have hnfS : normalizedFactors (factorProduct S) = S.val := hnf S hSs
    have hsqS : Squarefree (factorProduct S) := by
      have hmS : (factorProduct S).Monic := monic_prod_of_monic _ _ hmonS
      rw [squarefree_iff_nodup_normalizedFactors hmS.ne_zero, hnfS]
      exact S.nodup
    have hmuS : (OddTwin.moebius F (factorProduct S) : ℝ) = (-1 : ℝ) ^ S.card := by
      have hm : OddTwin.moebius F (factorProduct S) = (-1 : ℤ) ^ S.card := by
        unfold OddTwin.moebius
        rw [hsqS.moebius_eq]
        have hcard : (UniqueFactorizationMonoid.factors (factorProduct S)).card = S.card := by
          simpa only [normalizedFactors, Multiset.card_map, Finset.card_def] using congrArg Multiset.card hnfS
        rw [hcard]
      rw [hm]; push_cast; rfl
    rw [Finset.prod_neg, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hdegS, hmuS]

/-- Coprime monic polynomial count approximation for ANY squarefree monic `M` and ANY degree `c'`:
error is at most `τ(M)`. -/
theorem card_M_coprime_approx {Q : F[X]} (hMm : Q.Monic) (hMsq : Squarefree Q) (c' : ℕ) :
    |(∑ C : M F c', if IsCoprime C.val Q then (1 : ℝ) else 0) -
        (Fintype.card F : ℝ) ^ c' * ∏ P ∈ factorSet Q, (1 - ((Fintype.card F : ℝ) ^ P.natDegree)⁻¹)| ≤
      ((monicDivisors Q).card : ℝ) := by
  have hmob : ∀ C : M F c', (if IsCoprime C.val Q then (1 : ℝ) else 0) =
      ∑ d ∈ monicDivisors Q, if d ∣ C.val then (OddTwin.moebius F d : ℝ) else 0 := fun C => by
    let g := normalize (EuclideanDomain.gcd C.val Q)
    have hgm : g.Monic := Polynomial.monic_normalize (fun hz => hMm.ne_zero
      (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right C.val Q)))
    have hsub : (monicDivisors Q).filter (fun d => d ∣ C.val) = monicDivisors g := by
      ext d
      rw [mem_filter, mem_monicDivisors_iff hMm.ne_zero, mem_monicDivisors_iff hgm.ne_zero]
      constructor
      · rintro ⟨⟨hdm, hdM⟩, hdC⟩
        exact ⟨hdm, (normalize_associated _).dvd_iff_dvd_right.mpr (EuclideanDomain.dvd_gcd hdC hdM)⟩
      · rintro ⟨hdm, hdg⟩
        have hd_gcd : d ∣ EuclideanDomain.gcd C.val Q := (normalize_associated _).dvd_iff_dvd_right.mp hdg
        exact ⟨⟨hdm, hd_gcd.trans (EuclideanDomain.gcd_dvd_right C.val Q)⟩,
          hd_gcd.trans (EuclideanDomain.gcd_dvd_left C.val Q)⟩
    rw [← Finset.sum_filter, hsub, sum_monicDivisors_moebius (R := ℝ) hgm]
    have hiff : IsCoprime C.val Q ↔ g = 1 := by
      constructor
      · intro hcop
        have hgu : IsUnit (EuclideanDomain.gcd C.val Q) := by
          obtain ⟨u, v, huv⟩ := hcop
          refine isUnit_of_dvd_one ?_
          rw [← huv]
          exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left C.val Q) u)
            (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right C.val Q) v)
        exact Polynomial.eq_of_monic_of_associated hgm monic_one (associated_one_iff_isUnit.mpr ((normalize_associated _).isUnit_iff.mpr hgu))
      · intro hg1
        have hgu1 : IsUnit g := hg1 ▸ isUnit_one
        have hgu : IsUnit (EuclideanDomain.gcd C.val Q) :=
          (normalize_associated _).isUnit_iff.mp hgu1
        obtain ⟨u, hu⟩ := hgu
        have hbez := EuclideanDomain.gcd_eq_gcd_ab C.val Q
        refine ⟨EuclideanDomain.gcdA C.val Q * (u⁻¹ : F[X]ˣ).val,
          EuclideanDomain.gcdB C.val Q * (u⁻¹ : F[X]ˣ).val, ?_⟩
        calc
          EuclideanDomain.gcdA C.val Q * (u⁻¹ : F[X]ˣ).val * C.val +
              EuclideanDomain.gcdB C.val Q * (u⁻¹ : F[X]ˣ).val * Q
            = (C.val * EuclideanDomain.gcdA C.val Q + Q * EuclideanDomain.gcdB C.val Q) * (u⁻¹ : F[X]ˣ).val := by ring
          _ = EuclideanDomain.gcd C.val Q * (u⁻¹ : F[X]ˣ).val := by rw [← hbez]
          _ = 1 := by rw [← hu, Units.mul_inv]
    by_cases hc : IsCoprime C.val Q
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
  have hLHS : (∑ C : M F c', if IsCoprime C.val Q then (1 : ℝ) else 0) =
      ∑ d ∈ monicDivisors Q, (OddTwin.moebius F d : ℝ) *
        (if d.natDegree ≤ c' then (Fintype.card F : ℝ) ^ (c' - d.natDegree) else 0) := by
    calc
      (∑ C : M F c', if IsCoprime C.val Q then (1 : ℝ) else 0)
        = ∑ C : M F c', ∑ d ∈ monicDivisors Q, if d ∣ C.val then (OddTwin.moebius F d : ℝ) else 0 :=
          Finset.sum_congr rfl fun C _ => hmob C
      _ = ∑ d ∈ monicDivisors Q, ∑ C : M F c', if d ∣ C.val then (OddTwin.moebius F d : ℝ) else 0 := Finset.sum_comm
      _ = ∑ d ∈ monicDivisors Q, (OddTwin.moebius F d : ℝ) *
            (if d.natDegree ≤ c' then (Fintype.card F : ℝ) ^ (c' - d.natDegree) else 0) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdm := ((mem_monicDivisors_iff hMm.ne_zero).mp hd).1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          by_cases hle : d.natDegree ≤ c'
          · rw [if_pos hle, card_M_dvd_eq hdm hle]; norm_cast
          · rw [if_neg hle]
            have hemp : (Finset.univ : Finset (M F c')).filter (fun C => d ∣ C.val) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro C _ hdC
              have := Polynomial.natDegree_le_of_dvd hdC C.2.1.ne_zero
              rw [C.2.2] at this; omega
            rw [hemp, Finset.card_empty, Nat.cast_zero]
  rw [hLHS, euler_prod_eq_sum_moebius hMm hMsq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ d ∈ monicDivisors Q,
        |(OddTwin.moebius F d : ℝ) * (if d.natDegree ≤ c' then (Fintype.card F : ℝ) ^ (c' - d.natDegree) else 0) -
          (Fintype.card F : ℝ) ^ c' * ((OddTwin.moebius F d : ℝ) * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹)|
      ≤ ∑ _d ∈ monicDivisors Q, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hmu : |(OddTwin.moebius F d : ℝ)| ≤ 1 := by
          by_cases hsq : Squarefree d
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
        have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        by_cases hle : d.natDegree ≤ c'
        · rw [if_pos hle]
          have hpow : (Fintype.card F : ℝ) ^ c' * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹ =
              (Fintype.card F : ℝ) ^ (c' - d.natDegree) := by
            rw [← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hle]
          have hzero : (OddTwin.moebius F d : ℝ) * (Fintype.card F : ℝ) ^ (c' - d.natDegree) -
              (Fintype.card F : ℝ) ^ c' * ((OddTwin.moebius F d : ℝ) * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹) = 0 := by
            rw [mul_left_comm, hpow]; ring
          rw [hzero, abs_zero]; norm_num
        · rw [if_neg hle, mul_zero, zero_sub, abs_neg]
          have hle1 : (Fintype.card F : ℝ) ^ c' * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := F)) (by omega)
          calc
            |(Fintype.card F : ℝ) ^ c' * ((OddTwin.moebius F d : ℝ) * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹)|
              = |(OddTwin.moebius F d : ℝ)| * ((Fintype.card F : ℝ) ^ c' * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹) := by
                have hnn : 0 ≤ (Fintype.card F : ℝ) ^ c' * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹ := by positivity
                rw [show (Fintype.card F : ℝ) ^ c' * ((OddTwin.moebius F d : ℝ) * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹) =
                    (OddTwin.moebius F d : ℝ) * ((Fintype.card F : ℝ) ^ c' * ((Fintype.card F : ℝ) ^ d.natDegree)⁻¹) by ring,
                  abs_mul, abs_of_nonneg hnn]
            _ ≤ 1 * 1 := mul_le_mul hmu hle1 (by positivity) (by norm_num)
            _ = 1 := one_mul 1
    _ = ((monicDivisors Q).card : ℝ) := by simp

/-- Exact count of `J' ∈ M F d_J` satisfying `Q ∣ A * J' - w` when `R' ≤ d_J` and `(A, Q) = 1`:
there are exactly `q^(d_J - R')` solutions. -/
theorem card_M_congr_of_le {R' d_J : ℕ} (hRd : R' ≤ d_J)
    {Q : F[X]} (hM : Q ∈ M F R') {A w : F[X]} (hAM : IsCoprime A Q) :
    ((Finset.univ : Finset (M F d_J)).filter (fun J' => Q ∣ A * J'.val - w)).card =
      (Fintype.card F) ^ (d_J - R') := by
  have hMm : Q.Monic := hM.1
  have hMd : Q.natDegree = R' := hM.2
  let r₀ : F[X] := (w * polyModInv Q A) %ₘ Q
  have hr₀_dvd : Q ∣ A * r₀ - w := by
    have hinv := dvd_mul_polyModInv_sub_one hAM
    have hmod : Q ∣ r₀ - w * polyModInv Q A := by
      have hdiv := Polynomial.modByMonic_add_div (w * polyModInv Q A) Q
      refine ⟨-(w * polyModInv Q A /ₘ Q), ?_⟩
      dsimp only [r₀]; linear_combination hdiv
    have h1 : Q ∣ A * (r₀ - w * polyModInv Q A) := dvd_mul_of_dvd_right hmod A
    have h2 : Q ∣ w * (A * polyModInv Q A - 1) := dvd_mul_of_dvd_right hinv w
    have h3 : A * r₀ - w = A * (r₀ - w * polyModInv Q A) + w * (A * polyModInv Q A - 1) := by ring
    rw [h3]; exact dvd_add h1 h2
  have hiff : ∀ J' : M F d_J, Q ∣ A * J'.val - w ↔ Q ∣ J'.val - r₀ := fun J' => by
    constructor
    · intro hJ
      have hsub : Q ∣ A * (J'.val - r₀) := by
        have : A * (J'.val - r₀) = (A * J'.val - w) - (A * r₀ - w) := by ring
        rw [this]; exact dvd_sub hJ hr₀_dvd
      exact hAM.symm.dvd_of_dvd_mul_left hsub
    · intro hJ
      have : A * J'.val - w = A * (J'.val - r₀) + (A * r₀ - w) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hJ A) hr₀_dvd
  have hr₀_deg : r₀.degree < (d_J : WithBot ℕ) := by
    have hlt : r₀.degree < Q.degree := Polynomial.degree_modByMonic_lt _ hMm
    rw [Polynomial.degree_eq_natDegree hMm.ne_zero, hMd] at hlt
    exact hlt.trans_le (by exact_mod_cast hRd)
  have hbij : ((Finset.univ : Finset (M F d_J)).filter (fun J' => Q ∣ A * J'.val - w)).card =
      (Finset.univ : Finset (M F (d_J - R'))).card := by
    refine Finset.card_bij (fun J' hJ' => ⟨(J'.val - r₀) / Q, ?_, ?_⟩) ?_ ?_ ?_
    · have hMJ : Q ∣ J'.val - r₀ := (hiff J').mp (mem_filter.mp hJ').2
      have hmul := EuclideanDomain.mul_div_cancel' hMm.ne_zero hMJ
      have hJsub_m : (J'.val - r₀).Monic := by
        have hlt : r₀.degree < J'.val.degree := by
          rw [Polynomial.degree_eq_natDegree J'.2.1.ne_zero, J'.2.2]; exact hr₀_deg
        exact J'.2.1.sub_of_left hlt
      have hlc : (Q * ((J'.val - r₀) / Q)).leadingCoeff = 1 := by rw [hmul]; exact hJsub_m.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hMm.leadingCoeff, one_mul] at hlc
      exact hlc
    · have hMJ : Q ∣ J'.val - r₀ := (hiff J').mp (mem_filter.mp hJ').2
      have hmul := EuclideanDomain.mul_div_cancel' hMm.ne_zero hMJ
      have hJsub_m : (J'.val - r₀).Monic := by
        have hlt : r₀.degree < J'.val.degree := by
          rw [Polynomial.degree_eq_natDegree J'.2.1.ne_zero, J'.2.2]; exact hr₀_deg
        exact J'.2.1.sub_of_left hlt
      have hJsub_d : (J'.val - r₀).natDegree = d_J := by
        have hlt : r₀.degree < J'.val.degree := by
          rw [Polynomial.degree_eq_natDegree J'.2.1.ne_zero, J'.2.2]; exact hr₀_deg
        have hd := Polynomial.degree_sub_eq_left_of_degree_lt hlt
        rw [Polynomial.degree_eq_natDegree hJsub_m.ne_zero, Polynomial.degree_eq_natDegree J'.2.1.ne_zero,
          J'.2.2] at hd
        exact WithBot.coe_injective hd
      have hne : (J'.val - r₀) / Q ≠ 0 := fun hz => hJsub_m.ne_zero (by rw [← hmul, hz, mul_zero])
      have hd := congrArg natDegree hmul
      rw [natDegree_mul hMm.ne_zero hne, hMd, hJsub_d] at hd
      omega
    · intro _ _; exact mem_univ _
    · intro J₁ h₁ J₂ h₂ heq
      have h1 := EuclideanDomain.mul_div_cancel' hMm.ne_zero ((hiff J₁).mp (mem_filter.mp h₁).2)
      have h2 := EuclideanDomain.mul_div_cancel' hMm.ne_zero ((hiff J₂).mp (mem_filter.mp h₂).2)
      have hdiv_eq : (J₁.val - r₀) / Q = (J₂.val - r₀) / Q := congrArg Subtype.val heq
      have hval : J₁.val - r₀ = J₂.val - r₀ := by rw [← h1, ← h2, hdiv_eq]
      exact Subtype.ext (by linear_combination hval)
    · intro Kq _
      have hMQm : (Q * Kq.val).Monic := hMm.mul Kq.2.1
      have hMQd : (Q * Kq.val).natDegree = d_J := by
        rw [hMm.natDegree_mul Kq.2.1, hMd, Kq.2.2]; omega
      have hlt : r₀.degree < (Q * Kq.val).degree := by
        rw [Polynomial.degree_eq_natDegree hMQm.ne_zero, hMQd]; exact hr₀_deg
      have hm : (Q * Kq.val + r₀).Monic := hMQm.add_of_left hlt
      have hd : (Q * Kq.val + r₀).natDegree = d_J := by
        have he := Polynomial.degree_add_eq_left_of_degree_lt hlt
        rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.degree_eq_natDegree hMQm.ne_zero, hMQd] at he
        exact WithBot.coe_injective he
      refine ⟨⟨Q * Kq.val + r₀, hm, hd⟩, mem_filter.mpr ⟨mem_univ _, (hiff _).mpr
        (by rw [show Q * Kq.val + r₀ - r₀ = Q * Kq.val by ring]; exact dvd_mul_right Q Kq.val)⟩, ?_⟩
      exact Subtype.ext (by
        show (Q * Kq.val + r₀ - r₀) / Q = Kq.val
        rw [show Q * Kq.val + r₀ - r₀ = Q * Kq.val by ring]
        exact mul_left_cancel₀ hMm.ne_zero
          (EuclideanDomain.mul_div_cancel' hMm.ne_zero (dvd_mul_right Q Kq.val)))
  rw [hbij, Finset.card_univ, card_M]

/-- Exact single-column identity when `0 < H ≤ R'` and `(w, Q) = 1`:
`(∑ J' : M F (R' - H), if Q ∣ A * J' - w then 1 else 0) - q^{-H} * 1_{(A, Q)=1}`
equals `q^{-H} * 1_{(A, Q)=1} * ∑_{0 ≠ t ∈ V F H} ψ(-t_{H-1}) * e_M(w * t * A⁻¹)`. -/
theorem ap_centered_single_eq_fourier {R' H : ℕ} (hH : 0 < H) (hHR : H ≤ R')
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {Q : M F R'} {w : F[X]} (hwM : IsCoprime w Q.val) (A : F[X]) :
    (∑ J' : M F (R' - H), if Q.val ∣ A * J'.val - w then (1 : ℂ) else 0) -
        ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime A Q.val then (1 : ℂ) else 0) =
      if IsCoprime A Q.val then
        ((Fintype.card F : ℂ) ^ H)⁻¹ *
          ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
            ψ (-(t.val.coeff (H - 1))) * residueChar F ψ Q.val ((w * t.val) * polyModInv Q.val A)
      else 0 := by
  by_cases hAM : IsCoprime A Q.val
  · rw [if_pos hAM, if_pos hAM]
    let x : F[X] := w * polyModInv Q.val A
    have hx_dvd : Q.val ∣ A * (x %ₘ Q.val) - w := by
      have hinv := dvd_mul_polyModInv_sub_one hAM
      have hmod : Q.val ∣ x %ₘ Q.val - x := by
        have hdiv := Polynomial.modByMonic_add_div x Q.val
        refine ⟨-(x /ₘ Q.val), ?_⟩; linear_combination hdiv
      have h3 : A * (x %ₘ Q.val) - w = A * (x %ₘ Q.val - x) + w * (A * polyModInv Q.val A - 1) := by
        dsimp only [x]; ring
      rw [h3]; exact dvd_add (dvd_mul_of_dvd_right hmod A) (dvd_mul_of_dvd_right hinv w)
    have hcount : (∑ J' : M F (R' - H), if Q.val ∣ A * J'.val - w then (1 : ℂ) else 0) =
        if x %ₘ Q.val ∈ M F (R' - H) then (1 : ℂ) else 0 := by
      have hiff : ∀ J' : M F (R' - H), Q.val ∣ A * J'.val - w ↔ J'.val = x %ₘ Q.val := fun J' => by
        constructor
        · intro hJ
          have hsub : Q.val ∣ A * (J'.val - x %ₘ Q.val) := by
            have : A * (J'.val - x %ₘ Q.val) = (A * J'.val - w) - (A * (x %ₘ Q.val) - w) := by ring
            rw [this]; exact dvd_sub hJ hx_dvd
          have hMdvd : Q.val ∣ J'.val - x %ₘ Q.val := hAM.symm.dvd_of_dvd_mul_left hsub
          have hdeg_lt : (J'.val - x %ₘ Q.val).degree < Q.val.degree := by
            refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ (Polynomial.degree_modByMonic_lt _ Q.2.1))
            rw [Polynomial.degree_eq_natDegree J'.2.1.ne_zero, J'.2.2,
              Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2]
            exact_mod_cast (show R' - H < R' by omega)
          have hz : J'.val - x %ₘ Q.val = 0 := by
            by_contra hne
            have := Polynomial.degree_le_of_dvd hMdvd hne
            exact not_lt_of_ge this hdeg_lt
          exact sub_eq_zero.mp hz
        · intro hEq; rw [hEq]; exact hx_dvd
      by_cases hmem : x %ₘ Q.val ∈ M F (R' - H)
      · rw [if_pos hmem]
        rw [Finset.sum_eq_single ⟨x %ₘ Q.val, hmem⟩]
        · rw [if_pos ((hiff _).mpr rfl)]
        · intro J' _ hne; rw [if_neg (fun h => hne (Subtype.ext ((hiff J').mp h)))]
        · intro h; exact absurd (mem_univ _) h
      · rw [if_neg hmem]
        exact Finset.sum_eq_zero fun J' _ => if_neg (fun h => hmem ((hiff J').mp h ▸ J'.2))
    rw [hcount]
    have horth := monic_box_orthogonality_of_nontrivial_char F ψ hψ (Q := Q.val) (x := x)
      (D := R') (d := R' - H) Q.2 (by omega)
    have hH_eq : R' - (R' - H) = H := by omega
    rw [hH_eq] at horth
    rw [horth]
    have hzero : (0 : V F H) ∈ (Finset.univ : Finset (V F H)) := mem_univ _
    have herase : (Finset.univ : Finset (V F H)).erase 0 =
        (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0) := by
      ext t; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]
      exact ⟨fun h hz => h (Subtype.ext hz), fun h hz => h (congrArg Subtype.val hz)⟩
    rw [← Finset.add_sum_erase _ _ hzero, herase]
    have ht0 : ψ (-((0 : V F H).val.coeff (H - 1))) * residueChar F ψ Q.val ((0 : V F H).val * x) = 1 := by
      change ψ (-(0 : F)) * residueChar F ψ Q.val (0 * x) = 1
      rw [neg_zero, zero_mul, ψ.map_zero_eq_one, residueChar_zero, one_mul]
    rw [ht0, mul_add, mul_one, add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    dsimp only [x]
    congr 1; ring
  · rw [if_neg hAM, if_neg hAM, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun J' _ => if_neg fun hdvd => hAM ?_
    -- If `Q ∣ A * J' - w`, then `IsCoprime w Q` implies `IsCoprime A Q`!
    obtain ⟨u, v, huv⟩ := hwM
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨u * J'.val, v - u * q, ?_⟩
    linear_combination huv + u * hq

/-! ## Section 2: Unified Type-I Bound (`k < R'` via Kloosterman, `R' ≤ k` via Ramanujan) -/

/-- For `k ≥ R'`, summing `residueChar F ψ Q (u * polyModInv Q B)` over `B ∈ M F k` coprime to `Q`
reduces to `q^(k - R') * ramanujanSum ψ Q u`, with norm `≤ τ(Q) * q^(k - R') * q^(deg gcd(Q, u))`. -/
theorem norm_sum_M_modInv_ge_le {R' k : ℕ} (hk : R' ≤ k)
    {Q : M F R'} {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (u : F[X]) :
    ‖∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q.val),
        residueChar F ψ Q.val (u * polyModInv Q.val B.val)‖ ≤
      ((monicDivisors Q.val).card : ℝ) * (Fintype.card F : ℝ) ^ (k - R') *
        (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q.val u).natDegree := by
  have hMm := Q.2.1
  have hMd := Q.2.2
  -- Biject `{B ∈ M F k : (B, Q)=1}` with `M F (k - R') × {r ∈ V F R' : (r, Q)=1}` via `B = Q * Kq + r`.
  let U := (Finset.univ : Finset (V F R')).filter (fun r => IsCoprime r.val Q.val)
  have hbij :
      (∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q.val),
          residueChar F ψ Q.val (u * polyModInv Q.val B.val)) =
        ∑ Kq : M F (k - R'), ∑ r ∈ U, residueChar F ψ Q.val (u * polyModInv Q.val r.val) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun B _ => (⟨B.val /ₘ Q.val, ?_, ?_⟩, ⟨B.val %ₘ Q.val, ?_⟩)) ?_ ?_ ?_ ?_
    · -- `(B /ₘ Q).Monic`
      have hdiv := Polynomial.modByMonic_add_div B.val Q.val
      have hlt : (B.val %ₘ Q.val).degree < B.val.degree := by
        refine (Polynomial.degree_modByMonic_lt _ hMm).trans_le ?_
        rw [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, hMd,
          Polynomial.degree_eq_natDegree B.2.1.ne_zero, B.2.2]
        exact_mod_cast hk
      have hsub_m : (Q.val * (B.val /ₘ Q.val)).Monic := by
        have : Q.val * (B.val /ₘ Q.val) = B.val - B.val %ₘ Q.val := by linear_combination hdiv
        rw [this]; exact B.2.1.sub_of_left hlt
      have hlc : (Q.val * (B.val /ₘ Q.val)).leadingCoeff = 1 := hsub_m.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hMm.leadingCoeff, one_mul] at hlc
      exact hlc
    · -- `(B /ₘ Q).natDegree = k - R'`
      rw [Polynomial.natDegree_divByMonic B.val hMm, B.2.2, hMd]
    · -- `B %ₘ Q ∈ V F R'`
      rw [Polynomial.mem_degreeLT]
      have hlt := Polynomial.degree_modByMonic_lt B.val hMm
      rwa [Polynomial.degree_eq_natDegree hMm.ne_zero, hMd] at hlt
    · -- maps into `univ ×ˢ U`
      intro B hB
      have hBM := (mem_filter.mp hB).2
      refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hdiv := Polynomial.modByMonic_add_div B.val Q.val
      obtain ⟨s, t, hst⟩ := hBM
      refine ⟨s, t + s * (B.val /ₘ Q.val), ?_⟩
      linear_combination hst + s * hdiv
    · -- injective
      intro B₁ _ B₂ _ heq
      have hq : B₁.val /ₘ Q.val = B₂.val /ₘ Q.val := congrArg (fun p => p.1.val) heq
      have hr : B₁.val %ₘ Q.val = B₂.val %ₘ Q.val := congrArg (fun p => p.2.val) heq
      have e1 := Polynomial.modByMonic_add_div B₁.val Q.val
      have e2 := Polynomial.modByMonic_add_div B₂.val Q.val
      exact Subtype.ext (by linear_combination -e1 + e2 + hr + Q.val * hq)
    · -- surjective
      intro ⟨Kq, r⟩ hQr
      have hrU := (mem_filter.mp (mem_product.mp hQr).2).2
      have hMQm : (Q.val * Kq.val).Monic := hMm.mul Kq.2.1
      have hMQd : (Q.val * Kq.val).natDegree = k := by
        rw [hMm.natDegree_mul Kq.2.1, hMd, Kq.2.2]; omega
      have hlt : r.val.degree < (Q.val * Kq.val).degree := by
        have hrlt := Polynomial.mem_degreeLT.mp r.2
        rw [Polynomial.degree_eq_natDegree hMQm.ne_zero, hMQd]
        exact hrlt.trans_le (by exact_mod_cast hk)
      have hm : (Q.val * Kq.val + r.val).Monic := hMQm.add_of_left hlt
      have hd : (Q.val * Kq.val + r.val).natDegree = k := by
        have he := Polynomial.degree_add_eq_left_of_degree_lt hlt
        rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.degree_eq_natDegree hMQm.ne_zero, hMQd] at he
        exact WithBot.coe_injective he
      have hcop : IsCoprime (Q.val * Kq.val + r.val) Q.val := by
        obtain ⟨s, t, hst⟩ := hrU
        refine ⟨s, t - s * Kq.val, ?_⟩; linear_combination hst
      refine ⟨⟨Q.val * Kq.val + r.val, hm, hd⟩, mem_filter.mpr ⟨mem_univ _, hcop⟩, ?_⟩
      have hrem : (Q.val * Kq.val + r.val) %ₘ Q.val = r.val := by
        have h0 : (Q.val * Kq.val) %ₘ Q.val = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hMm).mpr (dvd_mul_right Q.val Kq.val)
        rw [Polynomial.add_modByMonic, h0, zero_add, Polynomial.modByMonic_eq_self_iff hMm]
        have hrlt := Polynomial.mem_degreeLT.mp r.2
        rwa [Polynomial.degree_eq_natDegree hMm.ne_zero, hMd]
      have hquo : (Q.val * Kq.val + r.val) /ₘ Q.val = Kq.val := by
        have hdiv := Polynomial.modByMonic_add_div (Q.val * Kq.val + r.val) Q.val
        rw [hrem] at hdiv
        exact mul_left_cancel₀ hMm.ne_zero (by linear_combination hdiv)
      exact Prod.ext (Subtype.ext hquo) (Subtype.ext hrem)
    · -- value matches (`B ≡ B %ₘ Q mod Q`, so `polyModInv Q B ≡ polyModInv Q (B %ₘ Q) mod Q`)
      intro B hB
      have hBM := (mem_filter.mp hB).2
      have hdiv := Polynomial.modByMonic_add_div B.val Q.val
      have hrM : IsCoprime (B.val %ₘ Q.val) Q.val := by
        obtain ⟨s, t, hst⟩ := hBM
        refine ⟨s, t + s * (B.val /ₘ Q.val), ?_⟩; linear_combination hst + s * hdiv
      have hinv_congr : Q.val ∣ polyModInv Q.val B.val - polyModInv Q.val (B.val %ₘ Q.val) := by
        refine dvd_sub_polyModInv_of_mul_sub_one hrM ?_
        have h1 := dvd_mul_polyModInv_sub_one hBM
        have h2 : (B.val %ₘ Q.val) * polyModInv Q.val B.val - 1 =
            (B.val * polyModInv Q.val B.val - 1) - Q.val * ((B.val /ₘ Q.val) * polyModInv Q.val B.val) := by
          linear_combination hdiv * polyModInv Q.val B.val
        rw [h2]; exact dvd_sub h1 (dvd_mul_right Q.val _)
      exact OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hMm
        (by
          have : u * polyModInv Q.val B.val - u * polyModInv Q.val (B.val %ₘ Q.val) =
              u * (polyModInv Q.val B.val - polyModInv Q.val (B.val %ₘ Q.val)) := by ring
          rw [this]; exact dvd_mul_of_dvd_right hinv_congr u)
  rw [hbij, Finset.sum_const, Finset.card_univ, card_M, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast, Nat.cast_pow]
  rw [mul_comm ((monicDivisors Q.val).card : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Reindex `r ↦ (polyModInv Q r) %ₘ Q` on `U` to recognize `ramanujanSum ψ Q u`!
  have hram : (∑ r ∈ U, residueChar F ψ Q.val (u * polyModInv Q.val r.val)) = ramanujanSum ψ Q u := by
    unfold ramanujanSum
    refine Finset.sum_bij (fun r _ => ⟨(polyModInv Q.val r.val) %ₘ Q.val, by
      rw [Polynomial.mem_degreeLT]
      have hlt := Polynomial.degree_modByMonic_lt (polyModInv Q.val r.val) hMm
      rwa [Polynomial.degree_eq_natDegree hMm.ne_zero, hMd] at hlt⟩) ?_ ?_ ?_ ?_
    · intro r hr
      have hrM := (mem_filter.mp hr).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hinv := dvd_mul_polyModInv_sub_one hrM
      have hdiv := Polynomial.modByMonic_add_div (polyModInv Q.val r.val) Q.val
      obtain ⟨q, hq⟩ := hinv
      refine ⟨r.val, r.val * (polyModInv Q.val r.val /ₘ Q.val) - q, ?_⟩
      linear_combination r.val * hdiv + hq
    · intro r₁ h₁ r₂ h₂ heq
      have h1M := (mem_filter.mp h₁).2
      have h2M := (mem_filter.mp h₂).2
      have hmod : Q.val ∣ polyModInv Q.val r₁.val - polyModInv Q.val r₂.val := by
        have e1 := Polynomial.modByMonic_add_div (polyModInv Q.val r₁.val) Q.val
        have e2 := Polynomial.modByMonic_add_div (polyModInv Q.val r₂.val) Q.val
        have hval : (polyModInv Q.val r₁.val) %ₘ Q.val = (polyModInv Q.val r₂.val) %ₘ Q.val :=
          congrArg Subtype.val heq
        refine ⟨polyModInv Q.val r₁.val /ₘ Q.val - polyModInv Q.val r₂.val /ₘ Q.val, ?_⟩
        linear_combination -e1 + e2 + hval
      have hdiff : Q.val ∣ r₁.val - r₂.val := by
        have h1 := dvd_mul_polyModInv_sub_one h1M
        have h2 := dvd_mul_polyModInv_sub_one h2M
        have h3 : r₁.val - r₂.val =
            r₂.val * (r₁.val * polyModInv Q.val r₁.val - 1) -
            r₁.val * (r₂.val * polyModInv Q.val r₂.val - 1) -
            (r₁.val * r₂.val) * (polyModInv Q.val r₁.val - polyModInv Q.val r₂.val) := by ring
        rw [h3]
        exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h1 r₂.val) (dvd_mul_of_dvd_right h2 r₁.val))
          (dvd_mul_of_dvd_right hmod _)
      have hdeg_lt : (r₁.val - r₂.val).degree < Q.val.degree := by
        refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · rw [Polynomial.degree_eq_natDegree hMm.ne_zero, hMd]; exact Polynomial.mem_degreeLT.mp r₁.2
        · rw [Polynomial.degree_eq_natDegree hMm.ne_zero, hMd]; exact Polynomial.mem_degreeLT.mp r₂.2
      have hz : r₁.val - r₂.val = 0 := by
        by_contra hne
        exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdiff hne) hdeg_lt
      exact Subtype.ext (sub_eq_zero.mp hz)
    · intro x hx
      have hxM := (mem_filter.mp hx).2
      let r : V F R' := ⟨(polyModInv Q.val x.val) %ₘ Q.val, by
        rw [Polynomial.mem_degreeLT]
        have hlt := Polynomial.degree_modByMonic_lt (polyModInv Q.val x.val) hMm
        rwa [Polynomial.degree_eq_natDegree hMm.ne_zero, hMd] at hlt⟩
      have hrM : IsCoprime r.val Q.val := by
        have hinv := dvd_mul_polyModInv_sub_one hxM
        have hdiv := Polynomial.modByMonic_add_div (polyModInv Q.val x.val) Q.val
        obtain ⟨q, hq⟩ := hinv
        refine ⟨x.val, x.val * (polyModInv Q.val x.val /ₘ Q.val) - q, ?_⟩
        linear_combination x.val * hdiv + hq
      refine ⟨r, mem_filter.mpr ⟨mem_univ _, hrM⟩, ?_⟩
      have hrx : Q.val ∣ r.val * x.val - 1 := by
        have hinv := dvd_mul_polyModInv_sub_one hxM
        have hdiv := Polynomial.modByMonic_add_div (polyModInv Q.val x.val) Q.val
        have : r.val * x.val - 1 = (x.val * polyModInv Q.val x.val - 1) - Q.val * (x.val * (polyModInv Q.val x.val /ₘ Q.val)) := by
          dsimp only [r]; linear_combination hdiv * x.val
        rw [this]; exact dvd_sub hinv (dvd_mul_right Q.val _)
      have hinv_x : Q.val ∣ x.val - polyModInv Q.val r.val := dvd_sub_polyModInv_of_mul_sub_one hrM hrx
      have hmod_x : Q.val ∣ (polyModInv Q.val r.val) %ₘ Q.val - x.val := by
        have hdiv := Polynomial.modByMonic_add_div (polyModInv Q.val r.val) Q.val
        have : (polyModInv Q.val r.val) %ₘ Q.val - x.val =
            -(x.val - polyModInv Q.val r.val) - Q.val * (polyModInv Q.val r.val /ₘ Q.val) := by
          linear_combination hdiv
        rw [this]; exact dvd_sub (dvd_neg.mpr hinv_x) (dvd_mul_right Q.val _)
      have hdeg_lt : ((polyModInv Q.val r.val) %ₘ Q.val - x.val).degree < Q.val.degree := by
        refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt (Polynomial.degree_modByMonic_lt _ hMm) ?_)
        rw [Polynomial.degree_eq_natDegree hMm.ne_zero, hMd]; exact Polynomial.mem_degreeLT.mp x.2
      have hz : (polyModInv Q.val r.val) %ₘ Q.val - x.val = 0 := by
        by_contra hne
        exact not_lt_of_ge (Polynomial.degree_le_of_dvd hmod_x hne) hdeg_lt
      exact Subtype.ext (sub_eq_zero.mp hz)
    · intro r _
      have hdiv := Polynomial.modByMonic_add_div (polyModInv Q.val r.val) Q.val
      have hmod : Q.val ∣ polyModInv Q.val r.val - (polyModInv Q.val r.val) %ₘ Q.val :=
        ⟨polyModInv Q.val r.val /ₘ Q.val, by linear_combination -hdiv⟩
      exact OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hMm (by
        have : u * polyModInv Q.val r.val - (polyModInv Q.val r.val) %ₘ Q.val * u =
            u * (polyModInv Q.val r.val - (polyModInv Q.val r.val) %ₘ Q.val) := by ring
        rw [this]; exact dvd_mul_of_dvd_right hmod u)
  rw [hram, ramanujanSum_eq_sum_divisors ψ hψ Q u]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ d ∈ (monicDivisors Q.val).filter (fun d => d ∣ u),
        ‖(OddTwin.moebius F (Q.val / d) : ℂ) * (Fintype.card F : ℂ) ^ d.natDegree‖
      ≤ ∑ _d ∈ (monicDivisors Q.val).filter (fun d => d ∣ u),
          (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q.val u).natDegree := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨hdM, hdu⟩ := mem_filter.mp hd
        have hd_gcd : d ∣ EuclideanDomain.gcd Q.val u :=
          EuclideanDomain.dvd_gcd ((mem_monicDivisors_iff hMm.ne_zero).mp hdM).2 hdu
        have hgcd_ne : EuclideanDomain.gcd Q.val u ≠ 0 := fun hz =>
          hMm.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left Q.val u))
        have hdeg_le : d.natDegree ≤ (EuclideanDomain.gcd Q.val u).natDegree :=
          Polynomial.natDegree_le_of_dvd hd_gcd hgcd_ne
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        have hmu : ‖(OddTwin.moebius F (Q.val / d) : ℂ)‖ ≤ 1 := by
          by_cases hsq : Squarefree (Q.val / d)
          · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
          · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
        exact (mul_le_mul_of_nonneg_right hmu (by positivity)).trans (by
          rw [one_mul]; exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := F)) hdeg_le)
    _ ≤ ((monicDivisors Q.val).card : ℝ) * (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q.val u).natDegree := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)

/-- Unified Type-I centered bound for `apCentered H Q w (fun _ => 1)` valid for ALL `k : ℕ`:
- if `k < R'`: `≤ 2^(ω(Q)) * τ(Q) * q^(R'/2)`
- if `R' ≤ k`: `≤ τ(Q)^2 * q^(k - R')`. -/
theorem apCentered_const_bound {R' H k : ℕ} (hH : 0 < H) (hHR : H ≤ R')
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {Q : M F R'} (hMsq : Squarefree Q.val)
    {w : F[X]} (hwM : IsCoprime w Q.val) :
    ‖apCentered H Q w (fun _ : M F k => (1 : ℂ))‖ ≤
      if k < R' then
        (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) *
          Real.sqrt ((Fintype.card F : ℝ) ^ R')
      else
        ((monicDivisors Q.val).card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (k - R') := by
  have hap : apCentered H Q w (fun _ : M F k => (1 : ℂ)) =
      ((Fintype.card F : ℂ) ^ H)⁻¹ *
        ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
          ψ (-(t.val.coeff (H - 1))) *
            ∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q.val),
              residueChar F ψ Q.val ((w * t.val) * polyModInv Q.val B.val) := by
    unfold apCentered
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ B : M F k,
        (∑ J' : M F (R' - H), if Q.val ∣ B.val * J'.val - w then (1 : ℂ) else 0) -
            ((Fintype.card F : ℂ) ^ H)⁻¹ * (if IsCoprime B.val Q.val then (1 : ℂ) else 0) =
          if IsCoprime B.val Q.val then
            ((Fintype.card F : ℂ) ^ H)⁻¹ *
              ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
                ψ (-(t.val.coeff (H - 1))) * residueChar F ψ Q.val ((w * t.val) * polyModInv Q.val B.val)
          else 0 := fun B => ap_centered_single_eq_fourier hH hHR hψ hwM B.val
    rw [Finset.sum_congr rfl fun B _ => hpt B, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  rw [hap, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  by_cases hk : k < R'
  · rw [if_pos hk]
    have hkl := heath_brown_typeI_kloosterman_saving (F := F) hk Q.2 hMsq hψ hwM H
    have hqH : (0 : ℝ) < (Fintype.card F : ℝ) ^ H := by positivity
    calc
      ((Fintype.card F : ℝ) ^ H)⁻¹ * _
        ≤ ((Fintype.card F : ℝ) ^ H)⁻¹ *
            ((2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) *
              (Fintype.card F : ℝ) ^ H * Real.sqrt ((Fintype.card F : ℝ) ^ R')) :=
          mul_le_mul_of_nonneg_left hkl (by positivity)
      _ = (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) *
            Real.sqrt ((Fintype.card F : ℝ) ^ R') := by field_simp
  · rw [if_neg hk]
    push_neg at hk
    have hsum_t :
        ‖∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
            ψ (-(t.val.coeff (H - 1))) *
              ∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q.val),
                residueChar F ψ Q.val ((w * t.val) * polyModInv Q.val B.val)‖ ≤
          ((monicDivisors Q.val).card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ H *
            (Fintype.card F : ℝ) ^ (k - R') := by
      have htri :
          ‖∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
              ψ (-(t.val.coeff (H - 1))) *
                ∑ B ∈ (Finset.univ : Finset (M F k)).filter (fun B => IsCoprime B.val Q.val),
                  residueChar F ψ Q.val ((w * t.val) * polyModInv Q.val B.val)‖ ≤
            ((monicDivisors Q.val).card : ℝ) * (Fintype.card F : ℝ) ^ (k - R') *
              ∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
                (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q.val t.val).natDegree := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul, norm_addChar_eq_one ψ _, one_mul]
        have hge := norm_sum_M_modInv_ge_le hk hψ (Q := Q) (w * t.val)
        have hgcd_deg : (EuclideanDomain.gcd Q.val (w * t.val)).natDegree =
            (EuclideanDomain.gcd Q.val t.val).natDegree := by
          have hdvd1 : EuclideanDomain.gcd Q.val (w * t.val) ∣ EuclideanDomain.gcd Q.val t.val := by
            refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) ?_
            have hcop_gw : IsCoprime (EuclideanDomain.gcd Q.val (w * t.val)) w := by
              obtain ⟨a, b, hab⟩ := hwM
              obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_left Q.val (w * t.val)
              exact ⟨b * c, a, by linear_combination hab - b * hc⟩
            exact hcop_gw.dvd_of_dvd_mul_left (EuclideanDomain.gcd_dvd_right _ _)
          have hdvd2 : EuclideanDomain.gcd Q.val t.val ∣ EuclideanDomain.gcd Q.val (w * t.val) :=
            EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _)
              (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) w)
          have hne1 : EuclideanDomain.gcd Q.val t.val ≠ 0 := fun hz =>
            Q.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
          have hne2 : EuclideanDomain.gcd Q.val (w * t.val) ≠ 0 := fun hz =>
            Q.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
          exact le_antisymm (Polynomial.natDegree_le_of_dvd hdvd1 hne1)
            (Polynomial.natDegree_le_of_dvd hdvd2 hne2)
        rwa [hgcd_deg] at hge
      have hsum_gcd :
          (∑ t ∈ (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0),
              (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q.val t.val).natDegree) ≤
            ((monicDivisors Q.val).card : ℝ) * (Fintype.card F : ℝ) ^ H := by
        let T := (Finset.univ : Finset (V F H)).filter (fun t => t.val ≠ 0)
        have hmap : ∀ t ∈ T, normalize (EuclideanDomain.gcd Q.val t.val) ∈ monicDivisors Q.val := fun t _ => by
          have hne : EuclideanDomain.gcd Q.val t.val ≠ 0 := fun hz =>
            Q.2.1.ne_zero (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left _ _))
          exact (mem_monicDivisors_iff Q.2.1.ne_zero).mpr
            ⟨Polynomial.monic_normalize hne,
              (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmap]
        calc
          ∑ d ∈ monicDivisors Q.val, ∑ t ∈ T.filter (fun t => normalize (EuclideanDomain.gcd Q.val t.val) = d),
              (Fintype.card F : ℝ) ^ (EuclideanDomain.gcd Q.val t.val).natDegree
            ≤ ∑ _d ∈ monicDivisors Q.val, (Fintype.card F : ℝ) ^ H := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hdm := ((mem_monicDivisors_iff Q.2.1.ne_zero).mp hd).1
              have hdeg_eq : ∀ t ∈ T.filter (fun t => normalize (EuclideanDomain.gcd Q.val t.val) = d),
                  (EuclideanDomain.gcd Q.val t.val).natDegree = d.natDegree := fun t ht => by
                rw [← (mem_filter.mp ht).2]
                exact Polynomial.natDegree_normalize.symm
              rw [Finset.sum_congr rfl fun t ht => by rw [hdeg_eq t ht], Finset.sum_const, nsmul_eq_mul]
              by_cases hdH : d.natDegree < H
              · have hsub : T.filter (fun t => normalize (EuclideanDomain.gcd Q.val t.val) = d) ⊆
                    (Finset.univ : Finset (V F H)).filter (fun t => d ∣ t.val) := fun t ht => by
                  obtain ⟨htT, htd⟩ := mem_filter.mp ht
                  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
                  rw [← htd]
                  exact (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
                have hcard_V : ((Finset.univ : Finset (V F H)).filter (fun t => d ∣ t.val)).card ≤
                    (Fintype.card F) ^ (H - d.natDegree) := by
                  have hbij : ((Finset.univ : Finset (V F H)).filter (fun t => d ∣ t.val)).card =
                      (Finset.univ : Finset (V F (H - d.natDegree))).card := by
                    refine Finset.card_bij (fun t ht => ⟨t.val / d, ?_⟩) ?_ ?_ ?_
                    · rw [Polynomial.mem_degreeLT]
                      by_cases hz : t.val / d = 0
                      · simp [hz]
                      · have hmul := EuclideanDomain.mul_div_cancel' hdm.ne_zero (mem_filter.mp ht).2
                        have htne : t.val ≠ 0 := fun h0 => hz (by rw [h0, EuclideanDomain.zero_div])
                        have htlt : t.val.natDegree < H := by
                          have := Polynomial.mem_degreeLT.mp t.2
                          rwa [Polynomial.degree_eq_natDegree htne, Nat.cast_lt] at this
                        have hdeg := congrArg natDegree hmul
                        rw [natDegree_mul hdm.ne_zero hz] at hdeg
                        rw [Polynomial.degree_eq_natDegree hz, Nat.cast_lt]; omega
                    · intro _ _; exact mem_univ _
                    · intro t₁ h₁ t₂ h₂ heq
                      have e1 := EuclideanDomain.mul_div_cancel' hdm.ne_zero (mem_filter.mp h₁).2
                      have e2 := EuclideanDomain.mul_div_cancel' hdm.ne_zero (mem_filter.mp h₂).2
                      have hval : t₁.val / d = t₂.val / d := congrArg Subtype.val heq
                      exact Subtype.ext (by rw [← e1, ← e2, hval])
                    · intro q _
                      have hqV : d * q.val ∈ V F H := by
                        rw [Polynomial.mem_degreeLT]
                        by_cases hz : q.val = 0
                        · simp [hz]
                        · have hqlt : q.val.natDegree < H - d.natDegree := by
                            have := Polynomial.mem_degreeLT.mp q.2
                            rwa [Polynomial.degree_eq_natDegree hz, Nat.cast_lt] at this
                          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hdm.ne_zero hz),
                            natDegree_mul hdm.ne_zero hz, Nat.cast_lt]; omega
                      refine ⟨⟨d * q.val, hqV⟩, mem_filter.mpr ⟨mem_univ _, dvd_mul_right d q.val⟩, ?_⟩
                      exact Subtype.ext (mul_left_cancel₀ hdm.ne_zero
                        (EuclideanDomain.mul_div_cancel' hdm.ne_zero (dvd_mul_right d q.val)))
                  rw [hbij, Finset.card_univ, card_V]
                have hcardR : ((T.filter (fun t => normalize (EuclideanDomain.gcd Q.val t.val) = d)).card : ℝ) ≤
                    (Fintype.card F : ℝ) ^ (H - d.natDegree) := by
                  exact_mod_cast (Finset.card_le_card hsub).trans hcard_V
                calc
                  _ ≤ (Fintype.card F : ℝ) ^ (H - d.natDegree) * (Fintype.card F : ℝ) ^ d.natDegree :=
                      mul_le_mul_of_nonneg_right hcardR (by positivity)
                  _ = (Fintype.card F : ℝ) ^ H := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              · have hemp : T.filter (fun t => normalize (EuclideanDomain.gcd Q.val t.val) = d) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro t ht htd
                  have htne : t.val ≠ 0 := (mem_filter.mp ht).2
                  have hdt : d ∣ t.val := by
                    rw [← htd]; exact (normalize_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
                  have h1 := Polynomial.natDegree_le_of_dvd hdt htne
                  have h2 : t.val.natDegree < H := by
                    have := Polynomial.mem_degreeLT.mp t.2
                    rwa [Polynomial.degree_eq_natDegree htne, Nat.cast_lt] at this
                  omega
                rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
          _ = ((monicDivisors Q.val).card : ℝ) * (Fintype.card F : ℝ) ^ H := by simp
      calc
        _ ≤ ((monicDivisors Q.val).card : ℝ) * (Fintype.card F : ℝ) ^ (k - R') *
              (((monicDivisors Q.val).card : ℝ) * (Fintype.card F : ℝ) ^ H) :=
            htri.trans (mul_le_mul_of_nonneg_left hsum_gcd (by positivity))
        _ = ((monicDivisors Q.val).card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ H *
              (Fintype.card F : ℝ) ^ (k - R') := by ring
    have hqH : (0 : ℝ) < (Fintype.card F : ℝ) ^ H := by positivity
    calc
      ((Fintype.card F : ℝ) ^ H)⁻¹ * _
        ≤ ((Fintype.card F : ℝ) ^ H)⁻¹ *
            (((monicDivisors Q.val).card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ H *
              (Fintype.card F : ℝ) ^ (k - R')) := mul_le_mul_of_nonneg_left hsum_t (by positivity)
      _ = ((monicDivisors Q.val).card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (k - R') := by field_simp

/-- Unified unsigned congruence count approximation for `(J' ∈ M F d_J, C' ∈ M F c')` with `Q ∣ T₀ J' C' - h`,
valid for BOTH `R' ≤ d_J` and `d_J < R'`! -/
theorem unsigned_congr_count_approx {R' d_J c' : ℕ}
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {Q : M F R'} (hMsq : Squarefree Q.val)
    {T₀ h : F[X]} (hTM : IsCoprime T₀ Q.val) (hhM : IsCoprime h Q.val) :
    |(∑ J' : M F d_J, ∑ C' : M F c', if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) -
        (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (R' : ℤ)) *
          ∏ P ∈ factorSet Q.val, (1 - ((Fintype.card F : ℝ) ^ P.natDegree)⁻¹)| ≤
      ((monicDivisors Q.val).card : ℝ) * (Fintype.card F : ℝ) ^ ((d_J : ℤ) - (R' : ℤ)) +
        if d_J < R' then
          if c' < R' then
            (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) *
              Real.sqrt ((Fintype.card F : ℝ) ^ R')
          else
            ((monicDivisors Q.val).card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (c' - R')
        else 0 := by
  have hqpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hqne : (Fintype.card F : ℝ) ≠ 0 := hqpos.ne'
  let copCount : ℝ := ∑ C' : M F c', if IsCoprime C'.val Q.val then (1 : ℝ) else 0
  let euler : ℝ := ∏ P ∈ factorSet Q.val, (1 - ((Fintype.card F : ℝ) ^ P.natDegree)⁻¹)
  have hcop := card_M_coprime_approx Q.2.1 hMsq c'
  by_cases hlt : d_J < R'
  · rw [if_pos hlt]
    let H : ℕ := R' - d_J
    have hH : 0 < H := by omega
    have hHR : H ≤ R' := by omega
    have hdJ_eq : R' - H = d_J := by omega
    let w : F[X] := h * polyModInv Q.val T₀
    have hwM : IsCoprime w Q.val := by
      refine hhM.mul_left ?_
      obtain ⟨q, hq⟩ := dvd_mul_polyModInv_sub_one hTM
      exact ⟨T₀, -q, by linear_combination hq⟩
    have hdvd_iff : ∀ (J' : M F d_J) (C' : M F c'),
        Q.val ∣ T₀ * J'.val * C'.val - h ↔ Q.val ∣ C'.val * J'.val - w := fun J' C' => by
      have hinv := dvd_mul_polyModInv_sub_one hTM
      constructor
      · intro hd
        have h1 : Q.val ∣ T₀ * (C'.val * J'.val - w) := by
          have : T₀ * (C'.val * J'.val - w) =
              (T₀ * J'.val * C'.val - h) - h * (T₀ * polyModInv Q.val T₀ - 1) := by dsimp only [w]; ring
          rw [this]; exact dvd_sub hd (dvd_mul_of_dvd_right hinv h)
        exact hTM.symm.dvd_of_dvd_mul_left h1
      · intro hd
        have h3 : T₀ * J'.val * C'.val - h =
            T₀ * (C'.val * J'.val - w) + h * (T₀ * polyModInv Q.val T₀ - 1) := by dsimp only [w]; ring
        rw [h3]; exact dvd_add (dvd_mul_of_dvd_right hd T₀) (dvd_mul_of_dvd_right hinv h)
    -- Relate real count to complex `apCentered H Q w 1`.
    have hC_eq :
        (((∑ J' : M F d_J, ∑ C' : M F c', if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) -
            ((Fintype.card F : ℝ) ^ H)⁻¹ * copCount : ℝ) : ℂ) =
          apCentered H Q w (fun _ : M F c' => (1 : ℂ)) := by
      unfold apCentered
      rw [Finset.sum_comm]
      push_cast [copCount]
      congr 1
      · refine Finset.sum_congr rfl fun C' _ => ?_
        refine Finset.sum_bij (fun J' _ => (⟨J'.val, hdJ_eq.symm ▸ J'.2⟩ : M F (R' - H)))
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ heq => Subtype.ext (congrArg (Subtype.val : M F (R' - H) → F[X]) heq))
          (fun K' _ => ⟨⟨K'.val, hdJ_eq ▸ K'.2⟩, mem_univ _, Subtype.ext rfl⟩)
          fun J' _ => ?_
        by_cases h1 : Q.val ∣ T₀ * J'.val * C'.val - h
        · rw [if_pos h1, if_pos ((hdvd_iff J' C').mp h1)]; simp
        · rw [if_neg h1, if_neg (mt (hdvd_iff J' C').mpr h1)]; simp
      · congr 1
        refine Finset.sum_congr rfl fun C' _ => by split_ifs <;> simp
    have hnorm_ap :
        |(∑ J' : M F d_J, ∑ C' : M F c', if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) -
            ((Fintype.card F : ℝ) ^ H)⁻¹ * copCount| ≤
          if c' < R' then
            (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) *
              Real.sqrt ((Fintype.card F : ℝ) ^ R')
          else
            ((monicDivisors Q.val).card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (c' - R') := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hC_eq]
      exact apCentered_const_bound hH hHR hψ hMsq hwM
    have hpow1 : ((Fintype.card F : ℝ) ^ H)⁻¹ = (Fintype.card F : ℝ) ^ ((d_J : ℤ) - (R' : ℤ)) := by
      rw [show (d_J : ℤ) - (R' : ℤ) = -(H : ℤ) by omega, zpow_neg, zpow_natCast]
    have hpow2 : ((Fintype.card F : ℝ) ^ H)⁻¹ * (Fintype.card F : ℝ) ^ c' =
        (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (R' : ℤ)) := by
      rw [hpow1, ← zpow_natCast (Fintype.card F : ℝ) c', ← zpow_add₀ hqne]
      congr 1; omega
    have hsplit :
        (∑ J' : M F d_J, ∑ C' : M F c', if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) -
            (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (R' : ℤ)) * euler =
          ((∑ J' : M F d_J, ∑ C' : M F c', if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) -
            ((Fintype.card F : ℝ) ^ H)⁻¹ * copCount) +
          ((Fintype.card F : ℝ) ^ H)⁻¹ * (copCount - (Fintype.card F : ℝ) ^ c' * euler) := by
      rw [← hpow2]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ H)⁻¹), hpow1]
    rw [hpow1] at hnorm_ap
    have hterm2 := mul_le_mul_of_nonneg_left hcop (by positivity : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((d_J : ℤ) - (R' : ℤ)))
    calc
      _ ≤ (if c' < R' then
            (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) *
              Real.sqrt ((Fintype.card F : ℝ) ^ R')
          else
            ((monicDivisors Q.val).card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (c' - R')) +
          (Fintype.card F : ℝ) ^ ((d_J : ℤ) - (R' : ℤ)) * ((monicDivisors Q.val).card : ℝ) := add_le_add hnorm_ap hterm2
      _ = ((monicDivisors Q.val).card : ℝ) * (Fintype.card F : ℝ) ^ ((d_J : ℤ) - (R' : ℤ)) +
          if c' < R' then
            (2 : ℝ) ^ (factorSet Q.val).card * ((monicDivisors Q.val).card : ℝ) *
              Real.sqrt ((Fintype.card F : ℝ) ^ R')
          else
            ((monicDivisors Q.val).card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (c' - R') := by
        rw [add_comm, mul_comm ((monicDivisors Q.val).card : ℝ)]
  · rw [if_neg hlt, add_zero]
    push_neg at hlt
    have hcount_eq :
        (∑ J' : M F d_J, ∑ C' : M F c', if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℝ) else 0) =
          (Fintype.card F : ℝ) ^ (d_J - R') * copCount := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C' _ => ?_
      by_cases hCM : IsCoprime C'.val Q.val
      · rw [if_pos hCM, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hTCM : IsCoprime (T₀ * C'.val) Q.val := hTM.mul_left hCM
        have heq_f : (Finset.univ : Finset (M F d_J)).filter (fun J' => Q.val ∣ T₀ * J'.val * C'.val - h) =
            (Finset.univ : Finset (M F d_J)).filter (fun J' => Q.val ∣ (T₀ * C'.val) * J'.val - h) := by
          ext J'; simp only [mem_filter, mem_univ, true_and, show T₀ * J'.val * C'.val = T₀ * C'.val * J'.val by ring]
        rw [heq_f, card_M_congr_of_le hlt Q.2 hTCM]; norm_cast
      · rw [if_neg hCM, mul_zero]
        refine Finset.sum_eq_zero fun J' _ => if_neg fun hdvd => hCM ?_
        obtain ⟨u, v, huv⟩ := hhM
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨u * (T₀ * J'.val), v - u * q, ?_⟩
        linear_combination huv + u * hq
    have hpow1 : (Fintype.card F : ℝ) ^ (d_J - R') = (Fintype.card F : ℝ) ^ ((d_J : ℤ) - (R' : ℤ)) := by
      rw [← zpow_natCast, show ((d_J - R' : ℕ) : ℤ) = (d_J : ℤ) - (R' : ℤ) by omega]
    have hpow2 : (Fintype.card F : ℝ) ^ (d_J - R') * (Fintype.card F : ℝ) ^ c' =
        (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (R' : ℤ)) := by
      rw [hpow1, ← zpow_natCast (Fintype.card F : ℝ) c', ← zpow_add₀ hqne]
      congr 1; omega
    have hrew : (Fintype.card F : ℝ) ^ (d_J - R') * copCount -
        (Fintype.card F : ℝ) ^ ((d_J + c' : ℤ) - (R' : ℤ)) * euler =
        (Fintype.card F : ℝ) ^ (d_J - R') * (copCount - (Fintype.card F : ℝ) ^ c' * euler) := by
      rw [← hpow2]; ring
    rw [hcount_eq, hrew, abs_mul, abs_of_nonneg (by positivity), hpow1]
    have hterm2 := mul_le_mul_of_nonneg_left hcop (by positivity : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((d_J : ℤ) - (R' : ℤ)))
    dsimp only [copCount, euler] at hterm2 ⊢
    linarith

/-! ## Section 3: Sharp Sparse `L^{4/3}` Fourth-Moment Dispersion and Greedy Partition -/

/-- **Sharp Sparse Fourth-Moment Bilinear Dispersion**:
When `β(Q, w)` is supported on a subset `S` of coprime pairs `(Q, w)`, Cauchy–Schwarz twice on `S`
followed by dropping `S ⊆ all coprime pairs` gives `Bmax^4 * |S|^3 * q^(4 a + R₀) * reflectionKernelAtZero`. -/
theorem bilinear_apCentered_sparse_dispersion {a R₀ H : ℕ}
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α : M F a → ℂ) (β : M F R₀ → V F R₀ → ℂ)
    (S : Finset (M F R₀ × V F R₀))
    (hS_cop : ∀ p ∈ S, IsCoprime p.2.val p.1.val)
    {Bmax : ℝ} (hBmax : 0 ≤ Bmax) (hβ : ∀ p ∈ S, ‖β p.1 p.2‖ ≤ Bmax)
    (hHa : H ≤ a) (hHR : H ≤ R₀) (hH : 0 < H) :
    ‖∑ p ∈ S, β p.1 p.2 * apCentered H p.1 p.2.val α‖ ^ 4 ≤
      Bmax ^ 4 * (S.card : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ (4 * a + R₀) *
        reflectionKernelAtZero (R₀ := R₀) H ψ α := by
  let U : M F R₀ → Finset (V F R₀) :=
    fun Q => (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)
  let e : (Σ _ : M F R₀, V F R₀) ↪ M F R₀ × V F R₀ :=
    ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩
  let P : Finset (M F R₀ × V F R₀) := (Finset.univ.sigma U).map e
  have hSP : S ⊆ P := fun p hp => by
    refine mem_map.mpr ⟨⟨p.1, p.2⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hS_cop p hp⟩⟩, rfl⟩
  have hAP4 : (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4) =
      (Fintype.card F : ℝ) ^ (4 * a + R₀) * reflectionKernelAtZero (R₀ := R₀) H ψ α := by
    have heq : (∑ p ∈ P, ‖apCentered H p.1 p.2.val α‖ ^ 4) =
        ∑ Q : M F R₀, ∑ w ∈ U Q, ‖apCentered H Q w.val α‖ ^ 4 := by
      dsimp only [P]; rw [Finset.sum_map, Finset.sum_sigma]; rfl
    have hident := ap_fourth_moment_identity (F := F) (a := a) (R₀ := R₀) (H := H) ψ hψ α hHa hHR hH
    have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (4 * a + R₀) := by positivity
    rw [heq, hident, ← mul_assoc, mul_inv_cancel₀ hqpos.ne', one_mul]
  have hS4 : (∑ p ∈ S, ‖apCentered H p.1 p.2.val α‖ ^ 4) ≤
      (Fintype.card F : ℝ) ^ (4 * a + R₀) * reflectionKernelAtZero (R₀ := R₀) H ψ α := by
    rw [← hAP4]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSP fun _ _ _ => by positivity
  have hcs1 : ‖∑ p ∈ S, β p.1 p.2 * apCentered H p.1 p.2.val α‖ ^ 2 ≤
      (∑ p ∈ S, ‖β p.1 p.2‖ ^ 2) * (∑ p ∈ S, ‖apCentered H p.1 p.2.val α‖ ^ 2) :=
    cauchy_schwarz_row_doubling S (fun p => β p.1 p.2) (fun p => apCentered H p.1 p.2.val α)
  have hcs2 : (∑ p ∈ S, ‖apCentered H p.1 p.2.val α‖ ^ 2) ^ 2 ≤
      (S.card : ℝ) * ∑ p ∈ S, ‖apCentered H p.1 p.2.val α‖ ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun p => ‖apCentered H p.1 p.2.val α‖ ^ 2)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using h
  have hβ2 : (∑ p ∈ S, ‖β p.1 p.2‖ ^ 2) ≤ Bmax ^ 2 * (S.card : ℝ) := by
    calc
      ∑ p ∈ S, ‖β p.1 p.2‖ ^ 2 ≤ ∑ _p ∈ S, Bmax ^ 2 :=
        Finset.sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) (hβ p hp) 2
      _ = Bmax ^ 2 * (S.card : ℝ) := by simp [mul_comm]
  calc
    ‖∑ p ∈ S, β p.1 p.2 * apCentered H p.1 p.2.val α‖ ^ 4
      = (‖∑ p ∈ S, β p.1 p.2 * apCentered H p.1 p.2.val α‖ ^ 2) ^ 2 := by ring
    _ ≤ ((∑ p ∈ S, ‖β p.1 p.2‖ ^ 2) * (∑ p ∈ S, ‖apCentered H p.1 p.2.val α‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∑ p ∈ S, ‖β p.1 p.2‖ ^ 2) ^ 2 * (∑ p ∈ S, ‖apCentered H p.1 p.2.val α‖ ^ 2) ^ 2 := mul_pow _ _ 2
    _ ≤ (Bmax ^ 2 * (S.card : ℝ)) ^ 2 * ((S.card : ℝ) * ∑ p ∈ S, ‖apCentered H p.1 p.2.val α‖ ^ 4) :=
        mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hβ2 2) hcs2
          (sq_nonneg _) (sq_nonneg _)
    _ ≤ (Bmax ^ 2 * (S.card : ℝ)) ^ 2 *
          ((S.card : ℝ) * ((Fintype.card F : ℝ) ^ (4 * a + R₀) * reflectionKernelAtZero (R₀ := R₀) H ψ α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS4 (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = Bmax ^ 4 * (S.card : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ (4 * a + R₀) *
          reflectionKernelAtZero (R₀ := R₀) H ψ α := by ring

/-- **3-Case Greedy Subset-Sum Partition Lemma (`3 * L ≤ c''`)**:
Given a list of degrees `ds` summing to `c''` with `0 < L`, `3 * L ≤ c''`, and every entry `≤ c'' - L`,
there exists a subset of indices `I ⊆ Finset.univ` (`Fin ds.length`) whose sum lies in `[L, c'' / 2]`. -/
theorem greedy_fin_partition {m L c'' : ℕ} (d : Fin m → ℕ)
    (hsum : (∑ i : Fin m, d i) = c'') (hL : 0 < L) (h3L : 3 * L ≤ c'')
    (hle : ∀ i : Fin m, d i ≤ c'' - L) :
    ∃ I : Finset (Fin m), L ≤ (∑ i ∈ I, d i) ∧ (∑ i ∈ I, d i) ≤ c'' / 2 := by
  by_cases hbig : ∃ i : Fin m, c'' / 2 < d i
  · obtain ⟨i, hi⟩ := hbig
    refine ⟨Finset.univ.erase i, ?_, ?_⟩
    · have h1 := Finset.add_sum_erase Finset.univ d (mem_univ i)
      have h2 := hle i
      omega
    · have h1 := Finset.add_sum_erase Finset.univ d (mem_univ i)
      omega
  · push_neg at hbig
    by_cases hmid : ∃ i : Fin m, L ≤ d i
    · obtain ⟨i, hi⟩ := hmid
      exact ⟨{i}, by simpa using hi, by simpa using hbig i⟩
    · push_neg at hmid
      -- Every `d i < L`: take minimal `k ≤ m` with `∑_{i < k} d i ≥ L`.
      let pref (k : ℕ) : ℕ := ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k), d i
      have hpref_m : pref m = c'' := by
        dsimp only [pref]
        have hf : (Finset.univ : Finset (Fin m)).filter (fun i => i.val < m) = Finset.univ := by
          ext i; simp [i.isLt]
        rw [hf, hsum]
      have hex : ∃ k, L ≤ pref k := ⟨m, by omega⟩
      let k := Nat.find hex
      have hk_ge : L ≤ pref k := Nat.find_spec hex
      have hk0 : 0 < k := by
        by_contra h
        have hkz : k = 0 := by omega
        have hp0 : pref 0 = 0 := by simp [pref]
        rw [hkz, hp0] at hk_ge
        omega
      have hk_lt_prev : pref (k - 1) < L := by
        have hmin := Nat.find_min hex (show k - 1 < k by omega)
        omega
      have hk_le_m : k ≤ m := Nat.find_min' hex (by omega)
      have hstep : pref k = pref (k - 1) + d ⟨k - 1, by omega⟩ := by
        dsimp only [pref]
        have hpart : (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k) =
            insert ⟨k - 1, by omega⟩ ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < k - 1)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hpart, Finset.sum_insert (by simp), add_comm]
      have hpref_lt_2L : pref k < 2 * L := by
        have := hmid ⟨k - 1, by omega⟩
        omega
      let S := (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k)
      by_cases hS_le : pref k ≤ c'' / 2
      · exact ⟨S, hk_ge, hS_le⟩
      · refine ⟨Finset.univ \ S, ?_, ?_⟩
        · have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
          have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
          have htot : (∑ i ∈ S, d i) + (∑ i ∈ Finset.univ \ S, d i) = c'' := by
            rw [← Finset.sum_union hdisj, hunion, hsum]
          change pref k + ∑ i ∈ Finset.univ \ S, d i = c'' at htot
          omega
        · have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
          have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
          have htot : (∑ i ∈ S, d i) + (∑ i ∈ Finset.univ \ S, d i) = c'' := by
            rw [← Finset.sum_union hdisj, hunion, hsum]
          change pref k + ∑ i ∈ Finset.univ \ S, d i = c'' at htot
          omega

end

end Conjectures.Goldbach.DswProp26Analytic

