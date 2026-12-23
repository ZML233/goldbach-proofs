import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Order.WithBot
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Choose
import Mathlib.Topology.UniformSpace.AbsoluteValue
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M004
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013

section Src_DotTwoChevalleyPort020

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent

universe u v w

open Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType

namespace P2mFibDim

open Ideal

theorem ringKrullDim_localization_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] : ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  refine Monotone.strictMono_of_injective ?_ (PrimeSpectrum.localization_comap_injective S M)
  intro a b hab
  exact Ideal.comap_mono hab

lemma exists_nat_eq {x : WithBot ℕ∞} {n : ℕ} (h0 : 0 ≤ x) (h : x ≤ n) : ∃ a : ℕ, x = a := by
  induction x using WithBot.recBotCoe with
  | bot => exact (WithBot.not_coe_le_bot (0 : ℕ∞) h0).elim
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (n : ℕ∞) := h
      exact ENat.natCast_ne_top n (top_le_iff.mp (WithBot.coe_le_coe.mp this))
    | coe a => exact ⟨a, rfl⟩

section Main

variable (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
  [IsScalarTower k R C] [Algebra.FiniteType R C]

theorem exists_ringKrullDim_eq_natCast (A : Type*) [CommRing A]
    [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A = n := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨RingHom.Finite.to_isIntegral hfin⟩
  have h1 : ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := by
    change Order.krullDim (PrimeSpectrum A) ≤ Order.krullDim (PrimeSpectrum (MvPolynomial (Fin s)
      k))
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap _ A)) ?_
    intro q1 q2 hlt
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    obtain ⟨y, hy2, hy1⟩ := IsConcreteLE.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr
      hlt)
    exact Ideal.under_lt_under_of_integral_mem_sdiff
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
      (Algebra.IsIntegral.isIntegral y)
  have h2 : ringKrullDim (MvPolynomial (Fin s) k) = s := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [h2] at h1
  exact exists_nat_eq (ringKrullDim_nonneg_of_nontrivial) h1
include k in
omit [IsDomain R] [Algebra k C] [IsScalarTower k R C] [Algebra.FiniteType R C] in
theorem ringKrullDim_localization_add_le
    {d : ℕ} (z : Fin d → C) (hz : AlgebraicIndependent R z) (r : R) (hr : r ≠ 0)
    (hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c)) :
    ringKrullDim (Localization.Away r) + d ≤ ringKrullDim C := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hrC : algebraMap R C r ≠ 0 := (map_ne_zero_iff _ hz.algebraMap_injective).mpr hr
  have : IsDomain (Localization.Away (algebraMap R C r)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hrC)
  let f : Localization.Away r →+* Localization.Away (algebraMap R C r) :=
    IsLocalization.Away.map (Localization.Away r) (Localization.Away (algebraMap R C r))
      (algebraMap R C) r
  let : Algebra (Localization.Away r) (Localization.Away (algebraMap R C r)) := f.toAlgebra
  have hf : ∀ x : R, algebraMap (Localization.Away r) (Localization.Away (algebraMap R C r))
      (algebraMap R (Localization.Away r) x) =
      algebraMap C (Localization.Away (algebraMap R C r)) (algebraMap R C x) := by
    intro x
    change f _ = _
    exact IsLocalization.map_eq _ _
  have : IsScalarTower R (Localization.Away r) (Localization.Away (algebraMap R C r)) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [hf, ← IsScalarTower.algebraMap_apply])
  let ψ : MvPolynomial (Fin d) (Localization.Away r) →ₐ[Localization.Away r]
      Localization.Away (algebraMap R C r) :=
    MvPolynomial.aeval fun i => algebraMap C (Localization.Away (algebraMap R C r)) (z i)
  have hψC : ∀ y : Localization.Away r, ψ (MvPolynomial.C y) =
      algebraMap (Localization.Away r) (Localization.Away (algebraMap R C r)) y := fun y =>
    MvPolynomial.algHom_C ψ y
  have hψ : ∀ q : MvPolynomial (Fin d) R,
      ψ (MvPolynomial.map (algebraMap R (Localization.Away r)) q) =
        algebraMap C (Localization.Away (algebraMap R C r)) (MvPolynomial.aeval z q) := by
    intro q
    rw [MvPolynomial.aeval_map_algebraMap]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    let : Algebra (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) (Localization.Away r)) :=
      MvPolynomial.algebraMvPolynomial
    have hloc := MvPolynomial.isLocalization (σ := Fin d) (Submonoid.powers r) (Localization.Away r)
    obtain ⟨⟨q₀, s⟩, hqs⟩ := IsLocalization.surj
      ((Submonoid.powers r).map (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)) q
    have hqs' : q * MvPolynomial.map (algebraMap R (Localization.Away r)) s =
        MvPolynomial.map (algebraMap R (Localization.Away r)) q₀ := hqs
    have h1 : ψ (MvPolynomial.map (algebraMap R (Localization.Away r)) q₀) = 0 := by
      rw [← hqs', map_mul, hq, zero_mul]
    rw [hψ] at h1
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap R C r))
        (Localization.Away (algebraMap R C r)) _).mp h1
    have h2 : MvPolynomial.aeval z q₀ = 0 := by
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd h (pow_ne_zero _ hrC)
      · exact h
    have h3 : q₀ = 0 := hz (by rw [h2, map_zero])
    have h4 : q * MvPolynomial.map (algebraMap R (Localization.Away r)) s = 0 := by
      rw [hqs', h3, map_zero]
    have hsunit : IsUnit (MvPolynomial.map (algebraMap R (Localization.Away r)) (s : MvPolynomial
      (Fin d) R)) :=
      IsLocalization.map_units (M := (Submonoid.powers r).map (MvPolynomial.C : R →+* MvPolynomial
        (Fin d) R))
        (MvPolynomial (Fin d) (Localization.Away r)) s
    exact (hsunit.mul_left_eq_zero).mp h4
  let : Algebra (MvPolynomial (Fin d) (Localization.Away r)) (Localization.Away (algebraMap R C r))
    :=
    ψ.toRingHom.toAlgebra
  have halg : ∀ t, algebraMap (MvPolynomial (Fin d) (Localization.Away r))
      (Localization.Away (algebraMap R C r)) t = ψ t := fun _ => rfl
  have hrange : ∀ a ∈ Algebra.adjoin R (Set.range z),
      algebraMap C (Localization.Away (algebraMap R C r)) a ∈ ψ.range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨MvPolynomial.X i, by simp [ψ]⟩
    | algebraMap x =>
      refine ⟨MvPolynomial.C (algebraMap R (Localization.Away r) x), ?_⟩
      change ψ (MvPolynomial.C _) = _
      rw [hψC, hf, ← IsScalarTower.algebraMap_apply]
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hunitR : IsUnit (algebraMap R (Localization.Away r) r) :=
    IsLocalization.Away.algebraMap_isUnit r
  have hintC : ∀ c : C, IsIntegral (MvPolynomial (Fin d) (Localization.Away r))
      (algebraMap C (Localization.Away (algebraMap R C r)) c) := by
    intro c
    obtain ⟨n, P, hPm, hP⟩ := hint c
    let P₂ : Polynomial (Localization.Away (algebraMap R C r)) :=
      P.map ((algebraMap C (Localization.Away (algebraMap R C r))).comp
        (algebraMap (Algebra.adjoin R (Set.range z)) C))
    have hP₂m : P₂.Monic := hPm.map _
    have hP₂ : P₂.eval (algebraMap C (Localization.Away (algebraMap R C r)) (r ^ n • c)) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hP, map_zero]
    have hlift : P₂ ∈ Polynomial.lifts (algebraMap (MvPolynomial (Fin d) (Localization.Away r))
        (Localization.Away (algebraMap R C r))) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      rw [Polynomial.coeff_map, RingHom.comp_apply]
      obtain ⟨t, ht⟩ := hrange _ (P.coeff j).2
      exact ⟨t, ht⟩
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hP₂m
    have hint1 : IsIntegral (MvPolynomial (Fin d) (Localization.Away r))
        (algebraMap C (Localization.Away (algebraMap R C r)) (r ^ n • c)) := by
      refine ⟨Q, hQm, ?_⟩
      rw [Polynomial.eval₂_eq_eval_map, hQ]
      exact hP₂
    obtain ⟨u, hu⟩ := hunitR
    have hru : algebraMap C (Localization.Away (algebraMap R C r)) (algebraMap R C r) =
        algebraMap (Localization.Away r) (Localization.Away (algebraMap R C r)) u := by
      rw [hu, hf]
    have heq : algebraMap C (Localization.Away (algebraMap R C r)) c =
        algebraMap (MvPolynomial (Fin d) (Localization.Away r)) (Localization.Away (algebraMap R C
          r))
          (MvPolynomial.C (↑(u⁻¹ ^ n) : Localization.Away r)) *
        algebraMap C (Localization.Away (algebraMap R C r)) (r ^ n • c) := by
      rw [halg, hψC, Algebra.smul_def, map_mul, map_pow, map_pow, hru, ← map_pow, ← mul_assoc, ←
        map_mul,
        ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one,
          map_one,
        one_mul]
    rw [heq]
    exact (isIntegral_algebraMap).mul hint1
  have hIntAll : Algebra.IsIntegral (MvPolynomial (Fin d) (Localization.Away r))
      (Localization.Away (algebraMap R C r)) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap R C r)) x
    obtain ⟨m, hsm⟩ : ∃ m : ℕ, algebraMap R C r ^ m = (s : C) := (Submonoid.mem_powers_iff _ _).mp
      s.2
    have hsunit : IsUnit (algebraMap C (Localization.Away (algebraMap R C r)) (s : C)) :=
      IsLocalization.map_units _ s
    obtain ⟨u, hu⟩ := hunitR
    have hs : algebraMap C (Localization.Away (algebraMap R C r)) (s : C) =
        algebraMap (Localization.Away r) (Localization.Away (algebraMap R C r)) (↑(u ^ m)) := by
      rw [← hsm, map_pow, Units.val_pow_eq_pow_val, map_pow, hu, hf]
    have hx : IsLocalization.mk' (Localization.Away (algebraMap R C r)) c s =
        algebraMap C (Localization.Away (algebraMap R C r)) c *
          algebraMap (MvPolynomial (Fin d) (Localization.Away r)) (Localization.Away (algebraMap R
            C r))
            (MvPolynomial.C (↑(u ^ m)⁻¹ : Localization.Away r)) := by
      rw [halg, hψC]
      apply (hsunit.mul_left_inj).mp
      rw [IsLocalization.mk'_spec, mul_assoc, hs, ← map_mul, Units.inv_mul, map_one, mul_one]
    rw [hx]
    exact (hintC c).mul isIntegral_algebraMap
  have hinjAlg : Function.Injective (algebraMap (MvPolynomial (Fin d) (Localization.Away r))
      (Localization.Away (algebraMap R C r))) := hψinj
  have h1 :=
    (P2mDimFormula.ringKrullDim_eq_of_isIntegral_of_injective hinjAlg).le
  have h2 : ringKrullDim (Localization.Away (algebraMap R C r)) ≤ ringKrullDim C :=
    ringKrullDim_localization_le (Submonoid.powers (algebraMap R C r))
  have h3 : ringKrullDim (MvPolynomial (Fin d) (Localization.Away r)) =
      ringKrullDim (Localization.Away r) + d := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  calc ringKrullDim (Localization.Away r) + d
      = ringKrullDim (MvPolynomial (Fin d) (Localization.Away r)) := h3.symm
    _ ≤ ringKrullDim (Localization.Away (algebraMap R C r)) := h1
    _ ≤ ringKrullDim C := h2
include k in
theorem main {d : ℕ} (z : Fin d → C) (hz : AlgebraicIndependent R z) (r : R) (hr : r ≠ 0)
    (hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c))
    (p : Ideal R) [p.IsMaximal] (hrp : r ∉ p)
    (Q : Ideal C) (hQ : Q ∈ (p.map (algebraMap R C)).minimalPrimes) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ Q) := by
  classical
  have hQprime : Q.IsPrime := hQ.1.1
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hQp : Q.under R = p := by
    have h1 : p ≤ Q.under R := by
      rw [Ideal.under_def, ← Ideal.map_le_iff_le_comap]; exact hQ.1.2
    exact (Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.ne_top inferInstance) h1).symm
  have : Q.LiesOver p := ⟨hQp.symm⟩
  have hker : p.map (algebraMap R C) ≤ Q := hQ.1.2
  have hQb : (Q.map (Ideal.Quotient.mk (p.map (algebraMap R C)))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hfib : (Q.map (Ideal.Quotient.mk (p.map (algebraMap R C)))).height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨hQb, bot_le⟩, ?_⟩
    rintro P' ⟨hP', -⟩ hle
    have := hP'
    have hcm : (Q.map (Ideal.Quotient.mk (p.map (algebraMap R C)))).comap
        (Ideal.Quotient.mk (p.map (algebraMap R C))) = Q := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker]
      exact sup_eq_left.mpr hker
    have h1 : P'.comap (Ideal.Quotient.mk (p.map (algebraMap R C))) ≤ Q := by
      rw [← hcm]; exact Ideal.comap_mono hle
    have h2 : p.map (algebraMap R C) ≤ P'.comap (Ideal.Quotient.mk (p.map (algebraMap R C))) := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact zero_mem _
    have h3 : Q ≤ P'.comap (Ideal.Quotient.mk (p.map (algebraMap R C))) :=
      hQ.2 ⟨Ideal.comap_isPrime _ P', h2⟩ h1
    exact (Ideal.map_mono h3).trans Ideal.map_comap_le
  have hhtQ : Q.height ≤ p.height := by
    have := Ideal.height_le_height_add_of_liesOver p Q
    rwa [hfib, add_zero] at this
  have hdisj : Disjoint ((Submonoid.powers r : Submonoid R) : Set R) (p : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hrp (Ideal.IsPrime.mem_of_pow_mem inferInstance n hn)
  have hhtp : (p.height : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away r) := by
    rw [← IsLocalization.height_map_of_disjoint (S := Localization.Away r) (Submonoid.powers r) p
      hdisj]
    exact Ideal.height_le_ringKrullDim_of_ne_top
      ((IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers r) (Localization.Away
        r) p).mpr
        hdisj)
  have hDF := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k Q
  have hC := ringKrullDim_localization_add_le k z hz r hr hint
  have : Nontrivial (C ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top
    inferInstance)
  have : Nontrivial (Localization.Away r) :=
    (IsLocalization.isDomain_localization (M := Submonoid.powers r)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hr)).toNontrivial
  obtain ⟨nR, hnR⟩ := exists_ringKrullDim_eq_natCast k R
  obtain ⟨nC, hnC⟩ := exists_ringKrullDim_eq_natCast k C
  obtain ⟨e, he⟩ := exists_ringKrullDim_eq_natCast k (C ⧸ Q)
  have hRr_le : ringKrullDim (Localization.Away r) ≤ nR :=
    hnR ▸ ringKrullDim_localization_le (Submonoid.powers r)
  obtain ⟨a, ha⟩ := exists_nat_eq (ringKrullDim_nonneg_of_nontrivial) hRr_le
  obtain ⟨hq, hhq⟩ : ∃ hq : ℕ, Q.height = hq :=
    ⟨_, (ENat.natCast_toNat (Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance))).symm⟩
  obtain ⟨hp, hhp⟩ : ∃ hp : ℕ, p.height = hp :=
    ⟨_, (ENat.natCast_toNat (Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance))).symm⟩
  rw [hhq, hnC, he] at hDF
  rw [ha, hnC] at hC
  rw [hhp, ha] at hhtp
  rw [hhq, hhp] at hhtQ
  rw [he]
  have e1 : hq + e = nC := by exact_mod_cast hDF
  have e2 : a + d ≤ nC := by exact_mod_cast hC
  have e3 : hp ≤ a := by exact_mod_cast hhtp
  have e4 : hq ≤ hp := by exact_mod_cast hhtQ
  have : d ≤ e := by omega
  exact_mod_cast this

end Main

end P2mFibDim

end Ideal_natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Ideal_natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent
universe u v w
open Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType
theorem
  Ideal.natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C]
    {d : ℕ} (z : Fin d → C) (hz : AlgebraicIndependent R z) (r : R) (hr : r ≠ 0)
    (hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c))
    (p : Ideal R) [p.IsMaximal] (hrp : r ∉ p)
    (Q : Ideal C) (hQ : Q ∈ (p.map (algebraMap R C)).minimalPrimes) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ Q) :=
  P2mFibDim.main k z hz r hr hint p hrp Q hQ
end
end ProofImplementation

end Src_DotTwoChevalleyPort020

section Src_DotTwoNeronPort113

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace HenselianLocalRing_existsUnique_isIdempotentElem_mk_eq_of_moduleFinite

open Polynomial

namespace HenselIdem

universe u

section poly

variable {T : Type*} [CommRing T]

noncomputable def poly {n : ℕ} (c : Fin n → T) : T[X] := ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

theorem coeff_poly {n : ℕ} (c : Fin n → T) (j : ℕ) :
    (poly c).coeff j = if h : j < n then c ⟨j, h⟩ else 0 := by
  classical
  unfold poly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · rw [ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right]
      intro hj
      apply hb
      ext
      exact hj.symm
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    intro hj
    exact h (hj ▸ i.2)

theorem coeff_poly_fin {n : ℕ} (c : Fin n → T) (i : Fin n) : (poly c).coeff i = c i := by
  rw [coeff_poly, dite_eq_left i.2]

theorem degree_poly_lt {n : ℕ} (c : Fin n → T) : (poly c).degree < n :=
  degree_sum_fin_lt c

theorem poly_coeff_eq_of_degree_lt {n : ℕ} (p : T[X]) (hp : p.degree < n) :
    poly (fun i : Fin n => p.coeff i) = p := by
  ext j
  rw [coeff_poly]
  split_ifs with h
  · rfl
  · symm
    apply coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le hp (by exact_mod_cast not_lt.mp h)

theorem poly_map {n : ℕ} (c : Fin n → T) {T' : Type*} [CommRing T'] (φ : T →+* T') :
    (poly c).map φ = poly (fun i => φ (c i)) := by
  unfold poly
  simp [Polynomial.map_sum]

theorem poly_injective {n : ℕ} {c c' : Fin n → T} (h : poly c = poly c') : c = c' := by
  funext i
  rw [← coeff_poly_fin c i, ← coeff_poly_fin c' i, h]

theorem eq_of_dvd_sub_of_degree_lt {F p q : T[X]} (hF : F.Monic)
    (hp : p.degree < F.degree) (hq : q.degree < F.degree) (h : F ∣ p - q) : p = q := by
  nontriviality T
  have h1 : (p - q) %ₘ F = 0 := (modByMonic_eq_zero_iff_dvd hF).mpr h
  have h2 : (p - q) %ₘ F = p - q :=
    (modByMonic_eq_self_iff hF).mpr (lt_of_le_of_lt (degree_sub_le p q) (max_lt hp hq))
  rw [h2] at h1
  exact sub_eq_zero.mp h1

end poly

section reduction

variable {B : Type*} [CommRing B] (J : Ideal B) (F : B[X]) (G : (B ⧸ J)[X])
  (hG : F.map (Ideal.Quotient.mk J) = G)

noncomputable def redQuot : AdjoinRoot F →+* AdjoinRoot G :=
  AdjoinRoot.lift ((AdjoinRoot.of G).comp (Ideal.Quotient.mk J)) (AdjoinRoot.root G) (by
    rw [← Polynomial.eval₂_map, hG]
    exact AdjoinRoot.eval₂_root G)

include hG in
theorem redQuot_mk (p : B[X]) :
    redQuot J F G hG (AdjoinRoot.mk F p) = AdjoinRoot.mk G (p.map (Ideal.Quotient.mk J)) := by
  unfold redQuot
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq, ←
    Polynomial.aeval_def,
    AdjoinRoot.aeval_eq]

theorem redQuot_surjective : Function.Surjective (redQuot J F G hG) := by
  intro x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective p
  exact ⟨AdjoinRoot.mk F q, redQuot_mk J F G hG q⟩

theorem ker_redQuot_le :
    RingHom.ker (redQuot J F G hG) ≤ J.map (AdjoinRoot.of F) := by
  intro x hx
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [RingHom.mem_ker, redQuot_mk, AdjoinRoot.mk_eq_zero] at hx
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective s
  have hmem : p - F * t ∈ (J.map (C : B →+* B[X])) := by
    rw [Ideal.mem_map_C_iff]
    intro n
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, Polynomial.map_sub,
      Polynomial.map_mul, hs, hG, sub_self, coeff_zero]
  have hp : AdjoinRoot.mk F p = AdjoinRoot.mk F (p - F * t) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨t, by ring⟩
  rw [hp]
  have : (J.map (C : B →+* B[X])).map (AdjoinRoot.mk F) = J.map (AdjoinRoot.of F) := by
    rw [Ideal.map_map]
    rfl
  rw [← this]
  exact Ideal.mem_map_of_mem _ hmem

theorem isNilpotent_of_mem_ker_redQuot (hJ : J ^ 2 = ⊥) {x : AdjoinRoot F}
    (hx : x ∈ RingHom.ker (redQuot J F G hG)) : IsNilpotent x := by
  refine ⟨2, ?_⟩
  have h1 : x ∈ J.map (AdjoinRoot.of F) := ker_redQuot_le J F G hG hx
  have h2 : x ^ 2 ∈ (J.map (AdjoinRoot.of F)) ^ 2 := Ideal.pow_mem_pow h1 2
  rw [← Ideal.map_pow, hJ, Ideal.map_bot] at h2
  exact (Ideal.mem_bot).mp h2

end reduction

section scheme

variable {R : Type u} [CommRing R] (f : R[X])

abbrev P : Type u := MvPolynomial (Fin f.natDegree) R

noncomputable def genericElem : (P f)[X] :=
  poly (fun i : Fin f.natDegree => (MvPolynomial.X i : P f))

noncomputable def idemRem : (P f)[X] :=
  (genericElem f * genericElem f - genericElem f) %ₘ (f.map (algebraMap R (P f)))

noncomputable def idemIdeal : Ideal (P f) := Ideal.span (↑(idemRem f).coeffs : Set (P f))

theorem idemIdeal_fg : (idemIdeal f).FG := ⟨(idemRem f).coeffs, rfl⟩

abbrev E : Type u := P f ⧸ idemIdeal f

variable {f}

section points

variable {B : Type*} [CommRing B] [Algebra R B]

noncomputable def elemOf (ψ : P f →ₐ[R] B) : B[X] :=
  poly (fun i : Fin f.natDegree => ψ (MvPolynomial.X i))

theorem genericElem_map (ψ : P f →ₐ[R] B) :
    (genericElem f).map (ψ : P f →+* B) = elemOf ψ := by
  unfold genericElem elemOf
  rw [poly_map]
  rfl

theorem map_algebraMap_map (ψ : P f →ₐ[R] B) :
    (f.map (algebraMap R (P f))).map (ψ : P f →+* B) = f.map (algebraMap R B) := by
  rw [Polynomial.map_map, AlgHom.comp_algebraMap]

theorem idemRem_map (hf : f.Monic) (ψ : P f →ₐ[R] B) :
    (idemRem f).map (ψ : P f →+* B) =
      (elemOf ψ * elemOf ψ - elemOf ψ) %ₘ (f.map (algebraMap R B)) := by
  unfold idemRem
  rw [map_modByMonic _ (hf.map _), Polynomial.map_sub, Polynomial.map_mul, genericElem_map,
    map_algebraMap_map]

theorem forall_idemIdeal_iff (hf : f.Monic) (ψ : P f →ₐ[R] B) :
    (∀ a ∈ idemIdeal f, ψ a = 0) ↔
      IsIdempotentElem (AdjoinRoot.mk (f.map (algebraMap R B)) (elemOf ψ)) := by
  have key : (∀ a ∈ idemIdeal f, ψ a = 0) ↔ (idemRem f).map (ψ : P f →+* B) = 0 := by
    constructor
    · intro h
      ext j
      rw [coeff_map, coeff_zero]
      by_cases hj : (idemRem f).coeff j = 0
      · rw [hj]; exact map_zero _
      · exact h _ (Ideal.subset_span (Polynomial.coeff_mem_coeffs hj))
    · intro h a ha
      unfold idemIdeal at ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · intro x hx
        obtain ⟨j, -, rfl⟩ := (Polynomial.mem_coeffs_iff).mp hx
        have := congrArg (fun q => q.coeff j) h
        simpa [coeff_map] using this
      · exact map_zero _
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  rw [key, idemRem_map hf, modByMonic_eq_zero_iff_dvd (hf.map _), IsIdempotentElem,
    ← map_mul, AdjoinRoot.mk_eq_mk]

theorem elemOf_comp {B' : Type*} [CommRing B'] [Algebra R B'] (χ : B →ₐ[R] B')
    (ψ : P f →ₐ[R] B) :
    elemOf (χ.comp ψ) = (elemOf ψ).map (χ : B →+* B') := by
  unfold elemOf
  rw [poly_map]
  rfl

theorem degree_elemOf_lt (ψ : P f →ₐ[R] B) : (elemOf ψ).degree < f.natDegree :=
  degree_poly_lt _

theorem degree_map_eq (hf : f.Monic) [Nontrivial B] :
    (f.map (algebraMap R B)).degree = f.natDegree := by
  rw [degree_eq_natDegree (hf.map _).ne_zero, hf.natDegree_map]

theorem apply_X_eq_of_mk_eq (hf : f.Monic) {ψ₁ ψ₂ : P f →ₐ[R] B}
    (h : AdjoinRoot.mk (f.map (algebraMap R B)) (elemOf ψ₁) =
      AdjoinRoot.mk (f.map (algebraMap R B)) (elemOf ψ₂)) (i : Fin f.natDegree) :
    ψ₁ (MvPolynomial.X i) = ψ₂ (MvPolynomial.X i) := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact Subsingleton.elim _ _
  rw [AdjoinRoot.mk_eq_mk] at h
  have hdeg := degree_map_eq (B := B) hf
  have heq : elemOf ψ₁ = elemOf ψ₂ :=
    eq_of_dvd_sub_of_degree_lt (hf.map _) (hdeg ▸ degree_elemOf_lt ψ₁)
      (hdeg ▸ degree_elemOf_lt ψ₂) h
  exact congrFun (poly_injective heq) i

noncomputable def evalAt (c : Fin f.natDegree → B) : P f →ₐ[R] B := MvPolynomial.aeval c

theorem evalAt_X (c : Fin f.natDegree → B) (i : Fin f.natDegree) :
    evalAt (f := f) c (MvPolynomial.X i) = c i :=
  MvPolynomial.aeval_X c i

theorem elemOf_evalAt (c : Fin f.natDegree → B) : elemOf (evalAt (f := f) c) = poly c := by
  unfold elemOf
  congr 1
  funext i
  exact evalAt_X c i

theorem forall_idemIdeal_comp_mk (ψ : E f →ₐ[R] B) :
    ∀ a ∈ idemIdeal f, (ψ.comp (Ideal.Quotient.mkₐ R (idemIdeal f))) a = 0 := by
  intro a ha
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

theorem exists_algHom_of_isIdempotentElem (hf : f.Monic)
    (x : AdjoinRoot (f.map (algebraMap R B))) (hx : IsIdempotentElem x) :
    ∃ ψ : E f →ₐ[R] B, AdjoinRoot.mk (f.map (algebraMap R B))
      (elemOf (ψ.comp (Ideal.Quotient.mkₐ R (idemIdeal f)))) = x := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton (AdjoinRoot (f.map (algebraMap R B))) :=
      (AdjoinRoot.mk_surjective).subsingleton
    refine ⟨Ideal.Quotient.liftₐ (idemIdeal f) (evalAt (f := f) fun _ => 0) ?_, Subsingleton.elim _
      _⟩
    intro a _; exact Subsingleton.elim _ _
  set y : B[X] := AdjoinRoot.modByMonicHom (hf.map (algebraMap R B)) x with hy
  have hyx : AdjoinRoot.mk (f.map (algebraMap R B)) y = x := AdjoinRoot.mk_leftInverse (hf.map _) x
  have hydeg : y.degree < f.natDegree := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [hy, AdjoinRoot.modByMonicHom_mk, ← degree_map_eq (B := B) hf]
    exact degree_modByMonic_lt _ (hf.map _)
  set c : Fin f.natDegree → B := fun i => y.coeff i with hc
  have hpoly : poly c = y := poly_coeff_eq_of_degree_lt y hydeg
  have hkill : ∀ a ∈ idemIdeal f, evalAt (f := f) c a = 0 := by
    rw [forall_idemIdeal_iff hf, elemOf_evalAt, hpoly, hyx]
    exact hx
  refine ⟨Ideal.Quotient.liftₐ (idemIdeal f) (evalAt (f := f) c) hkill, ?_⟩
  have : (Ideal.Quotient.liftₐ (idemIdeal f) (evalAt (f := f) c) hkill).comp
      (Ideal.Quotient.mkₐ R (idemIdeal f)) = evalAt (f := f) c := by
    exact Ideal.Quotient.liftₐ_comp (idemIdeal f) (evalAt (f := f) c) hkill
  rw [this, elemOf_evalAt, hpoly, hyx]

end points

theorem formallyEtale_E (hf : f.Monic) : Algebra.FormallyEtale R (E f) := by
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ J hJ
  have hFG : (f.map (algebraMap R B)).map (Ideal.Quotient.mk J) = f.map (algebraMap R (B ⧸ J)) := by
    rw [Polynomial.map_map]
    rfl
  have hred : ∀ χ : P f →ₐ[R] B,
      redQuot J _ _ hFG (AdjoinRoot.mk _ (elemOf χ)) =
        AdjoinRoot.mk _ (elemOf ((Ideal.Quotient.mkₐ R J).comp χ)) := by
    intro χ
    rw [redQuot_mk, elemOf_comp]
    rfl
  constructor
  · intro ψ₁ ψ₂ h
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    have hi₁ := (forall_idemIdeal_iff hf _).mp (forall_idemIdeal_comp_mk ψ₁)
    have hi₂ := (forall_idemIdeal_iff hf _).mp (forall_idemIdeal_comp_mk ψ₂)
    have hcomp : (Ideal.Quotient.mkₐ R J).comp (ψ₁.comp (Ideal.Quotient.mkₐ R (idemIdeal f))) =
        (Ideal.Quotient.mkₐ R J).comp (ψ₂.comp (Ideal.Quotient.mkₐ R (idemIdeal f))) := by
      rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
      exact congrArg (fun g => AlgHom.comp g (Ideal.Quotient.mkₐ R (idemIdeal f))) h
    have hnil : IsNilpotent
        (AdjoinRoot.mk (f.map (algebraMap R B)) (elemOf (ψ₁.comp (Ideal.Quotient.mkₐ R (idemIdeal
          f)))) -
          AdjoinRoot.mk (f.map (algebraMap R B)) (elemOf (ψ₂.comp (Ideal.Quotient.mkₐ R (idemIdeal
            f))))) := by
      apply isNilpotent_of_mem_ker_redQuot J _ _ hFG hJ
      rw [RingHom.mem_ker, map_sub, hred, hred, hcomp, sub_self]
    have heq := eq_of_isNilpotent_sub_of_isIdempotentElem hi₁ hi₂ hnil
    exact apply_X_eq_of_mk_eq hf heq i
  · intro g
    have hi := (forall_idemIdeal_iff hf _).mp (forall_idemIdeal_comp_mk g)
    obtain ⟨x, hx, hxred⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (redQuot J _ _ hFG)
      (fun x hx => isNilpotent_of_mem_ker_redQuot J _ _ hFG hJ hx) _
      (RingHom.mem_range.mpr (redQuot_surjective J _ _ hFG _)) hi
    obtain ⟨ψ, hψ⟩ := exists_algHom_of_isIdempotentElem hf x hx
    refine ⟨ψ, ?_⟩
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    have key : AdjoinRoot.mk (f.map (algebraMap R (B ⧸ J)))
        (elemOf (((Ideal.Quotient.mkₐ R J).comp ψ).comp (Ideal.Quotient.mkₐ R (idemIdeal f)))) =
        AdjoinRoot.mk (f.map (algebraMap R (B ⧸ J)))
          (elemOf (g.comp (Ideal.Quotient.mkₐ R (idemIdeal f)))) := by
      rw [← hxred, ← hψ, hred, AlgHom.comp_assoc]
    exact apply_X_eq_of_mk_eq hf key i

theorem etale_E (hf : f.Monic) : Algebra.Etale R (E f) :=
  { formallyEtale := formallyEtale_E hf
    finitePresentation := Algebra.FinitePresentation.quotient (idemIdeal_fg f) }

end scheme

section hensel

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

open IsLocalRing

theorem exists_dvd_and_map_residue_eq {f : R[X]} (hf : f.Monic)
    (e₀ : (ResidueField R)[X]) (hdeg : e₀.degree < f.natDegree)
    (he₀ : f.map (residue R) ∣ e₀ * e₀ - e₀) :
    ∃ e : R[X], e.degree < f.natDegree ∧ f ∣ e * e - e ∧ e.map (residue R) = e₀ := by
  set c₀ : Fin f.natDegree → ResidueField R := fun i => e₀.coeff i with hc₀
  have hpoly : poly c₀ = e₀ := poly_coeff_eq_of_degree_lt e₀ hdeg
  have hres : algebraMap R (ResidueField R) = residue R := rfl
  have hkill : ∀ a ∈ idemIdeal f, evalAt (f := f) c₀ a = 0 := by
    rw [forall_idemIdeal_iff hf, elemOf_evalAt, hpoly, IsIdempotentElem, ← map_mul,
      AdjoinRoot.mk_eq_mk, hres]
    exact he₀
  set φ : E f →ₐ[R] ResidueField R := Ideal.Quotient.liftₐ (idemIdeal f) (evalAt (f := f) c₀) hkill
    with hφ
  have : Algebra.Etale R (E f) := etale_E hf
  obtain ⟨ψ, hψ⟩ := HenselianLocalRing.exists_algHom_lift_of_etale (E f) φ
  set χ : P f →ₐ[R] R := ψ.comp (Ideal.Quotient.mkₐ R (idemIdeal f)) with hχ
  refine ⟨elemOf χ, degree_elemOf_lt χ, ?_, ?_⟩
  · have hi := (forall_idemIdeal_iff hf χ).mp (forall_idemIdeal_comp_mk ψ)
    rw [IsIdempotentElem, ← map_mul, AdjoinRoot.mk_eq_mk, Algebra.algebraMap_self,
      Polynomial.map_id] at hi
    exact hi
  · have h1 : (elemOf χ).map (residue R) = elemOf ((Algebra.ofId R (ResidueField R)).comp χ) := by
      rw [elemOf_comp (Algebra.ofId R (ResidueField R)) χ]
      rfl
    have h2 : (Algebra.ofId R (ResidueField R)).comp χ = evalAt (f := f) c₀ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [hχ, AlgHom.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply, hψ, hφ]
      exact congrArg (fun g : P f →ₐ[R] ResidueField R => g (MvPolynomial.X i))
        (Ideal.Quotient.liftₐ_comp (idemIdeal f) (evalAt (f := f) c₀) hkill)
    rw [h1, h2, elemOf_evalAt, hpoly]

end hensel

section finite

open IsLocalRing

variable {R : Type u} [CommRing R]

theorem exists_isIdempotentElem_of_isArtinianRing {C : Type*} [CommRing C] [IsArtinianRing C]
    (c : C) : ∃ (N : ℕ) (d : C), 1 ≤ N ∧ IsIdempotentElem (d * c ^ N) ∧ c ^ N = (d * c ^ N) * c ^ N
      := by
  let g : ℕ →o (Ideal C)ᵒᵈ :=
    ⟨fun k => OrderDual.toDual (Ideal.span {c ^ k}), fun k m hkm =>
      OrderDual.toDual_le_toDual.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow c
        hkm))⟩
  obtain ⟨N₀, hN₀⟩ := IsArtinian.monotone_stabilizes g
  set N := N₀ + 1 with hN
  have hst : Ideal.span {c ^ N} = Ideal.span {c ^ (2 * N)} := by
    have h1 := hN₀ N (by omega)
    have h2 := hN₀ (2 * N) (by omega)
    have : g N = g (2 * N) := h1.symm.trans h2
    exact OrderDual.toDual.injective this
  have hmem : c ^ N ∈ Ideal.span {c ^ (2 * N)} := hst ▸ Ideal.mem_span_singleton_self _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨N, d, by omega, ?_, ?_⟩
  · unfold IsIdempotentElem
    calc d * c ^ N * (d * c ^ N) = d * (d * c ^ (2 * N)) := by ring
      _ = d * c ^ N := by rw [hd]
  · calc c ^ N = d * c ^ (2 * N) := hd.symm
      _ = d * c ^ N * c ^ N := by ring

theorem map_maximalIdeal_le_jacobson [IsLocalRing R] {S : Type*} [CommRing S] [Algebra R S]
    [Module.Finite R S] :
    (maximalIdeal R).map (algebraMap R S) ≤ Ideal.jacobson ⊥ := by
  rw [Ideal.jacobson, le_sInf_iff]
  rintro 𝔫 ⟨-, h𝔫⟩
  rw [Ideal.map_le_iff_le_comap]
  have : (𝔫.comap (algebraMap R S)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal
    (R := R) 𝔫
  rw [IsLocalRing.eq_maximalIdeal this]

theorem eq_of_sub_mem_jacobson {S : Type*} [CommRing S] {e₁ e₂ : S}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) (h : e₁ - e₂ ∈ Ideal.jacobson (⊥ :
      Ideal S)) :
    e₁ = e₂ := by
  have h3 : (e₁ - e₂) ^ 3 = e₁ - e₂ := by
    have h1 := he₁.eq
    have h2 := he₂.eq
    have : (e₁ - e₂) ^ 3 = e₁ * e₁ * e₁ - 3 * (e₁ * e₁) * e₂ + 3 * e₁ * (e₂ * e₂) - e₂ * e₂ * e₂ :=
      by ring
    rw [this, h1, h1, h2, h2]
    ring
  have hsq : (e₁ - e₂) ^ 2 ∈ Ideal.jacobson (⊥ : Ideal S) := Ideal.pow_mem_of_mem _ h 2
    (by norm_num)
  have hu : IsUnit ((e₁ - e₂) ^ 2 * (-1) + 1) :=
    Ring.mem_jacobson_iff.mp (by simpa only [Ideal.jacobson_bot] using hsq) (-1)
  have hzero : (e₁ - e₂) * ((e₁ - e₂) ^ 2 * (-1) + 1) = 0 := by
    have : (e₁ - e₂) * ((e₁ - e₂) ^ 2 * (-1) + 1) = (e₁ - e₂) - (e₁ - e₂) ^ 3 := by ring
    rw [this, h3, sub_self]
  have := (IsUnit.mul_left_eq_zero hu).mp hzero
  exact sub_eq_zero.mp this

variable [HenselianLocalRing R]

theorem existsUnique_isIdempotentElem_mk_eq {S : Type*} [CommRing S] [Algebra R S]
    [Module.Finite R S]
    (ē : S ⧸ (maximalIdeal R).map (algebraMap R S)) (hē : IsIdempotentElem ē) :
    ∃! e : S, IsIdempotentElem e ∧
      Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)) e = ē := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective ē
  set 𝔪S := (maximalIdeal R).map (algebraMap R S) with h𝔪S
  obtain ⟨f, hf, hfs⟩ : IsIntegral R s := Algebra.IsIntegral.isIntegral s
  set κ := ResidueField R
  set j : κ →+* S ⧸ 𝔪S := Ideal.Quotient.lift (maximalIdeal R)
    ((Ideal.Quotient.mk 𝔪S).comp (algebraMap R S)) (fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha) with hj
  have hjres : j.comp (residue R) = (Ideal.Quotient.mk 𝔪S).comp (algebraMap R S) := by
    ext a; rfl
  set fκ : κ[X] := f.map (residue R) with hfκ
  have hfκm : fκ.Monic := hf.map _
  have hπ0 : fκ.eval₂ j (Ideal.Quotient.mk 𝔪S s) = 0 := by
    rw [hfκ, Polynomial.eval₂_map, hjres, ← Polynomial.hom_eval₂, hfs, map_zero]
  set π : AdjoinRoot fκ →+* S ⧸ 𝔪S := AdjoinRoot.lift j (Ideal.Quotient.mk 𝔪S s) hπ0 with hπ
  have hπroot : π (AdjoinRoot.root fκ) = Ideal.Quotient.mk 𝔪S s := by
    rw [hπ, AdjoinRoot.lift_root]
  have hπmk : ∀ p : R[X], π (AdjoinRoot.mk fκ (p.map (residue R))) =
      Ideal.Quotient.mk 𝔪S (p.eval₂ (algebraMap R S) s) := by
    intro p
    rw [hπ, AdjoinRoot.lift_mk, Polynomial.eval₂_map, hjres, ← Polynomial.hom_eval₂]
  have : Module.Finite κ (AdjoinRoot fκ) := hfκm.finite_adjoinRoot
  have : IsArtinianRing (AdjoinRoot fκ) := IsArtinianRing.of_finite κ (AdjoinRoot fκ)
  obtain ⟨N, d, hN1, hε, hcN⟩ := exists_isIdempotentElem_of_isArtinianRing (AdjoinRoot.root fκ)
  set ε := d * AdjoinRoot.root fκ ^ N with hεdef
  have hb : IsIdempotentElem (Ideal.Quotient.mk 𝔪S s) := hē
  have hπcN : π (AdjoinRoot.root fκ ^ N) = Ideal.Quotient.mk 𝔪S s := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [map_pow, hπroot, hb.pow_succ_eq]
  have hπε : π ε = Ideal.Quotient.mk 𝔪S s := by
    have ha : π ε * Ideal.Quotient.mk 𝔪S s = π ε := by
      rw [hεdef, map_mul, hπcN, mul_assoc, hb.eq]
    have hb' : Ideal.Quotient.mk 𝔪S s = π ε * Ideal.Quotient.mk 𝔪S s := by
      conv_lhs => rw [← hπcN, hcN, map_mul, hπcN]
    rw [← ha, ← hb']
  rcases subsingleton_or_nontrivial κ with hκ | hκ
  · have : Subsingleton (S ⧸ 𝔪S) := by
      have h1 : (1 : S ⧸ 𝔪S) = 0 := by
        rw [← map_one j, Subsingleton.elim (1 : κ) 0, map_zero]
      exact subsingleton_of_zero_eq_one h1.symm
    refine ⟨0, ⟨IsIdempotentElem.zero, Subsingleton.elim _ _⟩, ?_⟩
    rintro e ⟨he, -⟩
    apply eq_of_sub_mem_jacobson he IsIdempotentElem.zero
    apply map_maximalIdeal_le_jacobson (R := R)
    rw [sub_zero, ← Ideal.Quotient.eq_zero_iff_mem]
    exact Subsingleton.elim _ _
  set e₀ : κ[X] := AdjoinRoot.modByMonicHom hfκm ε with he₀
  have he₀ε : AdjoinRoot.mk fκ e₀ = ε := AdjoinRoot.mk_leftInverse hfκm ε
  have hdeg : e₀.degree < f.natDegree := by
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective ε
    rw [he₀, ← hp, AdjoinRoot.modByMonicHom_mk, ← hf.natDegree_map (residue R),
      ← degree_eq_natDegree hfκm.ne_zero]
    exact degree_modByMonic_lt _ hfκm
  have hidem : fκ ∣ e₀ * e₀ - e₀ := by
    rw [← AdjoinRoot.mk_eq_mk, map_mul, he₀ε]
    exact hε
  obtain ⟨e, -, hediv, hemap⟩ := exists_dvd_and_map_residue_eq hf e₀ hdeg hidem
  refine ⟨e.eval₂ (algebraMap R S) s, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨t, ht⟩ := hediv
    have := congrArg (fun p => p.eval₂ (algebraMap R S) s) ht
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, hfs, zero_mul] at this
    exact sub_eq_zero.mp this
  · rw [← hπmk, hemap, he₀ε, hπε]
  · rintro e' ⟨he', he'mk⟩
    have hidem' : IsIdempotentElem (e.eval₂ (algebraMap R S) s) := by
      obtain ⟨t, ht⟩ := hediv
      have := congrArg (fun p => p.eval₂ (algebraMap R S) s) ht
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, hfs, zero_mul] at this
      exact sub_eq_zero.mp this
    apply eq_of_sub_mem_jacobson he' hidem'
    apply map_maximalIdeal_le_jacobson (R := R)
    rw [← Ideal.Quotient.eq, he'mk, ← hπmk, hemap, he₀ε, hπε]

end finite

end HenselIdem

universe u v

end HenselianLocalRing_existsUnique_isIdempotentElem_mk_eq_of_moduleFinite
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HenselianLocalRing_existsUnique_isIdempotentElem_mk_eq_of_moduleFinite
open Polynomial
universe u v
open HenselIdem in
theorem HenselianLocalRing.existsUnique_isIdempotentElem_mk_eq_of_moduleFinite
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S]
    (ē : S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) (hē : IsIdempotentElem ē) :
    ∃! e : S, IsIdempotentElem e ∧
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) e = ē :=
  HenselIdem.existsUnique_isIdempotentElem_mk_eq ē hē
end
end ProofImplementation

end Src_DotTwoNeronPort113

section Src_DotTwoNeronPort132

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Module_Flat_isOpen_setOf_flat_localization_atPrime

open TensorProduct

noncomputable section

namespace OpenFlatLocus

section Tors

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable (S : Submonoid B) (Bs : Type*) [CommRing Bs] [Algebra B Bs] [Algebra A Bs]
  [IsScalarTower A B Bs] [IsLocalization S Bs]
variable {Y' Y : Type*} [AddCommGroup Y'] [Module A Y'] [AddCommGroup Y] [Module A Y]
  (f : Y' →ₗ[A] Y)

def K : Submodule B (B ⊗[A] Y') := LinearMap.ker (AlgebraTensorModule.lTensor B B f)

lemma mem_K (k : B ⊗[A] Y') : k ∈ K f ↔ LinearMap.lTensor B f k = 0 := by
  simp [K, LinearMap.mem_ker]

theorem injective_lTensor_iff :
    Function.Injective (LinearMap.lTensor Bs f) ↔ ∀ k ∈ K (B := B) f, ∃ s ∈ S, s • k = 0 := by
  let g : B →ₗ[B] Bs := Algebra.linearMap B Bs
  have : IsLocalizedModule S g := inferInstance
  let GX := AlgebraTensorModule.rTensor A Y' g
  let GY := AlgebraTensorModule.rTensor A Y g
  have hX : IsLocalizedModule S GX := inferInstance
  have hY : IsLocalizedModule S GY := inferInstance
  have hmap : IsLocalizedModule.map S GX GY (AlgebraTensorModule.lTensor B B f) =
      AlgebraTensorModule.lTensor B Bs f := IsLocalizedModule.map_lTensor B S f g
  constructor
  · intro hinj k hk
    rw [mem_K] at hk
    have h1 : AlgebraTensorModule.lTensor B Bs f (GX k) = 0 := by
      rw [← hmap, IsLocalizedModule.map_apply, AlgebraTensorModule.coe_lTensor, hk, map_zero]
    rw [AlgebraTensorModule.coe_lTensor] at h1
    have h2 : GX k = 0 := hinj (by rw [h1, map_zero])
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S GX).mp h2
    exact ⟨s, s.2, hs⟩
  · intro htors
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨⟨k, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S GX z
    simp only [Function.uncurry_apply_pair] at hz ⊢
    have h1 : IsLocalizedModule.mk' GY (AlgebraTensorModule.lTensor B B f k) s = 0 := by
      rw [← IsLocalizedModule.map_mk' S GX GY, hmap, AlgebraTensorModule.coe_lTensor, hz]
    obtain ⟨s', hs'⟩ := (IsLocalizedModule.mk'_eq_zero' GY s).mp h1
    have h2 : s'.1 • k ∈ K (B := B) f := by
      rw [mem_K, ← AlgebraTensorModule.coe_lTensor (A := B), map_smul]
      exact hs'
    obtain ⟨s'', hs''S, hs''⟩ := htors _ h2
    rw [IsLocalizedModule.mk'_eq_zero' GX s]
    refine ⟨⟨s'', hs''S⟩ * s', ?_⟩
    rw [Submonoid.smul_def, Submonoid.coe_mul, mul_smul]
    exact hs''

lemma injective_rTensor_iff : Function.Injective (LinearMap.rTensor Bs f) ↔
    Function.Injective (LinearMap.lTensor Bs f) := by
  have : LinearMap.rTensor Bs f =
      (TensorProduct.comm A Bs Y).toLinearMap ∘ₗ LinearMap.lTensor Bs f ∘ₗ
        (TensorProduct.comm A Y' Bs).toLinearMap := by
    apply TensorProduct.ext'
    intro y s
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  rw [this]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, EquivLike.comp_injective,
    EquivLike.injective_comp]

end Tors

section FlatIff

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

def Tors (Q : PrimeSpectrum B) {Y' Y : Type*} [AddCommGroup Y'] [Module A Y'] [AddCommGroup Y]
    [Module A Y] (f : Y' →ₗ[A] Y) : Prop :=
  ∀ k ∈ K (B := B) f, ∃ s ∈ Q.asIdeal.primeCompl, s • k = 0

lemma Tors.mono {Q Q' : PrimeSpectrum B} (h : Q'.asIdeal ≤ Q.asIdeal) {Y' Y : Type*}
    [AddCommGroup Y'] [Module A Y'] [AddCommGroup Y] [Module A Y] {f : Y' →ₗ[A] Y}
    (hQ : Tors Q f) : Tors Q' f := fun k hk => by
  obtain ⟨s, hs, hsk⟩ := hQ k hk
  exact ⟨s, fun h' => hs (h h'), hsk⟩

theorem tors_of_flat (Q : PrimeSpectrum B) [Module.Flat A (Localization.AtPrime Q.asIdeal)]
    {Y' Y : Type*} [AddCommGroup Y'] [Module A Y'] [AddCommGroup Y] [Module A Y]
    (f : Y' →ₗ[A] Y) (hf : Function.Injective f) : Tors Q f :=
  (injective_lTensor_iff Q.asIdeal.primeCompl (Localization.AtPrime Q.asIdeal) f).mp
    (Module.Flat.lTensor_preserves_injective_linearMap f hf)

theorem flat_of_tors [IsNoetherianRing A] [IsNoetherianRing B] (Q : PrimeSpectrum B)
    (p : Ideal A) (hp : Q.asIdeal.comap (algebraMap A B) = p)
    (hQ : Tors (A := A) (Y' := ↥p) (Y := A) Q p.subtype) :
    Module.Flat A (Localization.AtPrime Q.asIdeal) := by
  have hinj : Function.Injective (LinearMap.lTensor (Localization.AtPrime Q.asIdeal) p.subtype) :=
    (injective_lTensor_iff Q.asIdeal.primeCompl (Localization.AtPrime Q.asIdeal) p.subtype).mpr hQ
  rw [← injective_rTensor_iff] at hinj
  refine Module.flat_of_comap_maximalIdeal_rTensor_injective
    (S := Localization.AtPrime Q.asIdeal) p ?_ hinj
  rw [IsScalarTower.algebraMap_eq A B (Localization.AtPrime Q.asIdeal), ← Ideal.comap_comap]
  have h := IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime Q.asIdeal) Q.asIdeal
  rw [Ideal.under] at h
  rw [h, hp]

theorem flat_of_le [IsNoetherianRing A] [IsNoetherianRing B] {Q Q' : PrimeSpectrum B}
    (h : Q'.asIdeal ≤ Q.asIdeal) [Module.Flat A (Localization.AtPrime Q.asIdeal)] :
    Module.Flat A (Localization.AtPrime Q'.asIdeal) :=
  flat_of_tors Q' (Q'.asIdeal.comap (algebraMap A B)) rfl
    ((tors_of_flat (Y' := ↥(Q'.asIdeal.comap (algebraMap A B))) (Y := A) Q
      (Q'.asIdeal.comap (algebraMap A B)).subtype Subtype.val_injective).mono h)

end FlatIff

section Nagata

variable {B : Type*} [CommRing B] [IsNoetherianRing B]

theorem isOpen_of_nagata (U : Set (PrimeSpectrum B))
    (hgen : ∀ Q Q' : PrimeSpectrum B, Q'.asIdeal ≤ Q.asIdeal → Q ∈ U → Q' ∈ U)
    (hnbhd : ∀ Q ∈ U, ∃ g : B, g ∉ Q.asIdeal ∧
      ∀ Q' : PrimeSpectrum B, Q.asIdeal ≤ Q'.asIdeal → g ∉ Q'.asIdeal → Q' ∈ U) :
    IsOpen U := by
  classical
  rw [← isClosed_compl_iff]
  set Z := Uᶜ with hZ
  set J := PrimeSpectrum.vanishingIdeal Z with hJ
  have hZsub : Z ⊆ PrimeSpectrum.zeroLocus (J : Set B) :=
    PrimeSpectrum.subset_zeroLocus_vanishingIdeal Z
  have hJle : ∀ x ∈ PrimeSpectrum.zeroLocus (J : Set B), J ≤ x.asIdeal := fun x hx =>
    (PrimeSpectrum.mem_zeroLocus x J).mp hx
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing B J
  have hmin : ∀ q (hq : q ∈ J.minimalPrimes), (⟨q, hq.1.1⟩ : PrimeSpectrum B) ∈ Z := by
    intro q hq
    by_contra hqZ
    have hqU : (⟨q, hq.1.1⟩ : PrimeSpectrum B) ∈ U := Set.notMem_compl_iff.mp hqZ
    obtain ⟨g, hgq, hg⟩ := hnbhd _ hqU
    let others : Finset (Ideal B) := hfin.toFinset.erase q
    have hprod : (others.prod id) * (q ⊔ Ideal.span {g}) ≤ J := by
      intro b hb
      rw [hJ, PrimeSpectrum.mem_vanishingIdeal]
      intro x hxZ
      obtain ⟨q', hq', hq'x⟩ := Ideal.exists_minimalPrimes_le (hJle x (hZsub hxZ))
      by_cases hqq' : q' = q
      · subst hqq'
        have hgx : g ∈ x.asIdeal := by
          by_contra hgx
          exact hxZ (hg x hq'x hgx)
        have hle : (others.prod id) * (q' ⊔ Ideal.span {g}) ≤ x.asIdeal :=
          Ideal.mul_le_right.trans (sup_le hq'x ((Ideal.span_singleton_le_iff_mem _).mpr hgx))
        exact hle hb
      · have hmem : q' ∈ others := Finset.mem_erase.mpr ⟨hqq', hfin.mem_toFinset.mpr hq'⟩
        have hle : (others.prod id) * (q ⊔ Ideal.span {g}) ≤ x.asIdeal :=
          Ideal.mul_le_left.trans
            ((Ideal.prod_le_inf.trans (Finset.inf_le (f := id) hmem)).trans hq'x)
        exact hle hb
    have hqJ : J ≤ q := hq.1.2
    rcases hq.1.1.mul_le.mp (hprod.trans hqJ) with h | h
    · obtain ⟨q', hq'mem, hq'le⟩ := (Ideal.IsPrime.prod_le hq.1.1).mp h
      obtain ⟨hne, hq'min⟩ := Finset.mem_erase.mp hq'mem
      have hq'min' : q' ∈ J.minimalPrimes := hfin.mem_toFinset.mp hq'min
      have hqq' : q ≤ q' := hq.2 ⟨hq'min'.1.1, hq'min'.1.2⟩ hq'le
      exact hne (le_antisymm hq'le hqq')
    · exact hgq (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)))
  have hZeq : Z = PrimeSpectrum.zeroLocus (J : Set B) := by
    refine subset_antisymm hZsub fun x hx => ?_
    obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (hJle x hx)
    by_contra hxZ
    have hxU : x ∈ U := Set.notMem_compl_iff.mp hxZ
    exact hmin q hq (hgen x ⟨q, hq.1.1⟩ hqx hxU)
  rw [hZeq]
  exact PrimeSpectrum.isClosed_zeroLocus _

end Nagata

section Fibre

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem exists_uniform_killer {N : Type*} [AddCommGroup N] [Module B N] (S : Submonoid B)
    (K : Submodule B N) (hK : K.FG) (h : ∀ k ∈ K, ∃ s ∈ S, s • k = 0) :
    ∃ s ∈ S, ∀ k ∈ K, s • k = 0 := by
  classical
  obtain ⟨t, rfl⟩ := hK
  induction t using Finset.induction_on with
  | empty =>
      refine ⟨1, S.one_mem, ?_⟩
      intro k hk
      have hk0 : k = 0 := by
        simpa only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] using hk
      rw [hk0, smul_zero]
  | insert x t hx ih =>
    obtain ⟨s₁, hs₁, h₁⟩ := ih (fun k hk =>
      h k (Submodule.span_mono (fun _ ht ↦ Finset.mem_insert_of_mem ht) hk))
    obtain ⟨s₂, hs₂, h₂⟩ := h x (Submodule.subset_span (Finset.mem_insert_self x t))
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, fun k hk => ?_⟩
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hk
    obtain ⟨c, z, hz, rfl⟩ := hk
    rw [smul_add, mul_smul, smul_comm s₂ c x, h₂, smul_zero,
      smul_zero, zero_add, mul_comm, mul_smul,
      h₁ z hz, smul_zero]

section FibreAway

variable (p : Ideal A) (a : A)


theorem flat_fibre_away
    (hflat : Module.Flat (A ⧸ p) (Localization (Submonoid.powers
      (algebraMap (A ⧸ p) ((A ⧸ p) ⊗[A] B) (Ideal.Quotient.mk p a))))) :
    Module.Flat (A ⧸ p) ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) := by
  set c : ((A ⧸ p) ⊗[A] B) := algebraMap (A ⧸ p) ((A ⧸ p) ⊗[A] B) (Ideal.Quotient.mk p a) with hc
  have hc' : c = (1 : (A ⧸ p)) ⊗ₜ algebraMap A B a := by
    rw [hc, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      Algebra.algebraMap_eq_smul_one]
  let ψ₀ : ((A ⧸ p) ⊗[A] B) →ₐ[(A ⧸ p)] ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) := Algebra.TensorProduct.map (AlgHom.id (A ⧸ p) (A ⧸ p)) (IsScalarTower.toAlgHom A B (Localization.Away (algebraMap A B a)))
  have hψ₀ : ∀ (x : (A ⧸ p)) (b : B), ψ₀ (x ⊗ₜ b) = x ⊗ₜ algebraMap B (Localization.Away (algebraMap A B a)) b := fun x b => by
    simp only [ψ₀, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
    rfl
  have hu : IsUnit (algebraMap B (Localization.Away (algebraMap A B a)) (algebraMap A B a)) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap A B a)
  have hunit : ∀ y : Submonoid.powers c, IsUnit (ψ₀ y) := by
    rintro ⟨y, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n ?_
    rw [hc', hψ₀]
    exact hu.map (Algebra.TensorProduct.includeRight (R := A) (A := (A ⧸ p)) (B := (Localization.Away (algebraMap A B a))))
  let φ : Localization (Submonoid.powers c) →ₐ[(A ⧸ p)] ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers c) (f := ψ₀) hunit
  have hφ : ∀ x : ((A ⧸ p) ⊗[A] B), φ (algebraMap ((A ⧸ p) ⊗[A] B) _ x) = ψ₀ x := fun x => by
    simp only [φ, IsLocalization.liftAlgHom_apply]
    exact IsLocalization.lift_eq (M := Submonoid.powers c) _ x
  let θ₀ : B →ₐ[A] Localization (Submonoid.powers c) :=
    (IsScalarTower.toAlgHom A ((A ⧸ p) ⊗[A] B) _).comp
      ((Algebra.TensorProduct.includeRight (R := A) (A := (A ⧸ p)) (B := B)).restrictScalars A)
  have hθ₀ : ∀ b, θ₀ b = algebraMap ((A ⧸ p) ⊗[A] B) (Localization (Submonoid.powers c)) ((1 : (A ⧸ p)) ⊗ₜ b) :=
    fun b => rfl
  have hunit' : ∀ y : Submonoid.powers (algebraMap A B a), IsUnit (θ₀ y) := by
    rintro ⟨y, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n ?_
    rw [hθ₀, ← hc']
    exact IsLocalization.Away.algebraMap_isUnit c
  let θ : (Localization.Away (algebraMap A B a)) →ₐ[A] Localization (Submonoid.powers c) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap A B a)) (f := θ₀) hunit'
  have hθ : ∀ b, θ (algebraMap B (Localization.Away (algebraMap A B a)) b) = θ₀ b := fun b => by
    simp only [θ, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  let χ : ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) →ₐ[(A ⧸ p)] Localization (Submonoid.powers c) :=
    Algebra.TensorProduct.lift (Algebra.ofId (A ⧸ p) _) θ (fun _ _ => Commute.all _ _)
  have hχ : ∀ (x : (A ⧸ p)) (y : (Localization.Away (algebraMap A B a))), χ (x ⊗ₜ y) = algebraMap (A ⧸ p) _ x * θ y := fun x y => by
    simp only [χ, Algebra.TensorProduct.lift_tmul]
    rfl
  have hχψ : ∀ x : ((A ⧸ p) ⊗[A] B), χ (ψ₀ x) = algebraMap ((A ⧸ p) ⊗[A] B) _ x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x b =>
      rw [hψ₀, hχ, hθ, hθ₀, ← Algebra.smul_def]
      have hxb : (x ⊗ₜ[A] b : ((A ⧸ p) ⊗[A] B)) = x • ((1 : (A ⧸ p)) ⊗ₜ[A] b) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hxb, ← Algebra.linearMap_apply ((A ⧸ p) ⊗[A] B) (Localization (Submonoid.powers c)),
        ← Algebra.linearMap_apply ((A ⧸ p) ⊗[A] B) (Localization (Submonoid.powers c)),
        LinearMap.map_smul_of_tower]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have h1 : ∀ z, χ (φ z) = z := by
    intro z
    have key : (χ.toRingHom.comp φ.toRingHom).comp (algebraMap ((A ⧸ p) ⊗[A] B) _) =
        (RingHom.id _).comp (algebraMap ((A ⧸ p) ⊗[A] B) (Localization (Submonoid.powers c))) := by
      ext x
      · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hφ, hχψ]
      · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hφ, hχψ]
    have h := IsLocalization.ringHom_ext (Submonoid.powers c) key
    exact congrArg (fun f : _ →+* _ => f z) h
  have h2 : ∀ y : ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)), φ (χ y) = y := by
    intro y
    have key : (φ.restrictScalars A).comp (χ.restrictScalars A) = AlgHom.id A ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) := by
      refine Algebra.TensorProduct.ext ?_ ?_
      · ext x
        simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
          Algebra.TensorProduct.includeLeft_apply, AlgHom.coe_id, id_eq]
        rw [hχ, map_one, mul_one, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
      · refine IsLocalization.algHom_ext (Submonoid.powers (algebraMap A B a)) ?_
        ext b
        simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
          Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq]
        change φ (χ ((1 : (A ⧸ p)) ⊗ₜ algebraMap B (Localization.Away (algebraMap A B a)) b)) = (1 : (A ⧸ p)) ⊗ₜ algebraMap B (Localization.Away (algebraMap A B a)) b
        rw [hχ, map_one, one_mul, hθ, hθ₀, hφ, hψ₀]
    exact congrArg (fun f : ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) →ₐ[A] ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) => f y) key
  let e : Localization (Submonoid.powers c) ≃ₗ[(A ⧸ p)] ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) :=
    { φ.toLinearMap with
      invFun := χ
      left_inv := h1
      right_inv := h2 }
  exact Module.Flat.of_linearEquiv e.symm

theorem injective_lTensor_away (X : Ideal (A ⧸ p)) [Module.Flat (A ⧸ p) ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a))] :
    Function.Injective (LinearMap.lTensor (Localization.Away (algebraMap A B a)) (X.subtype.restrictScalars A)) := by
  rw [← injective_rTensor_iff (Localization.Away (algebraMap A B a))]
  let eX := TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ p) (A ⧸ p) (↥X) (Localization.Away (algebraMap A B a))
  let eA := TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ p) (A ⧸ p) (A ⧸ p) (Localization.Away (algebraMap A B a))
  let f : (↥X) ⊗[A] (Localization.Away (algebraMap A B a)) →ₗ[(A ⧸ p)] (A ⧸ p) ⊗[A] (Localization.Away (algebraMap A B a)) :=
    TensorProduct.AlgebraTensorModule.map X.subtype LinearMap.id
  have hf : (f : (↥X) ⊗[A] (Localization.Away (algebraMap A B a)) → (A ⧸ p) ⊗[A] (Localization.Away (algebraMap A B a))) =
      LinearMap.rTensor (Localization.Away (algebraMap A B a)) (X.subtype.restrictScalars A) := by
    ext z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [f]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hsq : f ∘ₗ eX.toLinearMap = eA.toLinearMap ∘ₗ LinearMap.rTensor ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) X.subtype := by
    refine TensorProduct.ext' fun x y => ?_
    induction y using TensorProduct.inductionOn with
    | tmul a' b =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearMap.rTensor_tmul]
      erw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.map_tmul]
      rw [LinearMap.id_apply, map_smul, Submodule.subtype_apply]
    | add y z hy hz => rw [TensorProduct.tmul_add, map_add, map_add, hy, hz]
  have hinj : Function.Injective (LinearMap.rTensor ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) X.subtype) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ X.injective_subtype
  have h2 : Function.Injective (f ∘ₗ eX.toLinearMap) := by
    rw [hsq]
    exact eA.injective.comp hinj
  rw [← hf]
  exact (Function.Injective.of_comp_iff' f eX.bijective).mp h2

end FibreAway

section Step

variable [IsNoetherianRing A] [Algebra.FiniteType A B]

theorem fibre_step (Q : PrimeSpectrum B) [Module.Flat A (Localization.AtPrime Q.asIdeal)] :
    ∃ g : B, g ∉ Q.asIdeal ∧ ∀ Q' : PrimeSpectrum B, Q.asIdeal ≤ Q'.asIdeal → g ∉ Q'.asIdeal →
      Module.Flat A (Localization.AtPrime Q'.asIdeal) := by
  classical
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  set p : Ideal A := Q.asIdeal.comap (algebraMap A B) with hpdef
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have htors : Tors (A := A) (Y' := ↥p) (Y := A) Q p.subtype :=
    tors_of_flat (Y' := ↥p) (Y := A) Q p.subtype p.injective_subtype
  have hKfg : (K (B := B) (p.subtype)).FG := IsNoetherian.noetherian _
  obtain ⟨b, hbQ, hb⟩ := exists_uniform_killer
    Q.asIdeal.primeCompl (K (B := B) p.subtype) hKfg htors
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  obtain ⟨abar, habar, hflat⟩ := Module.Flat.exists_ne_zero_flat_localization_tensorProduct
    (A := A ⧸ p) (B := (A ⧸ p) ⊗[A] B) (M := (A ⧸ p) ⊗[A] B)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
  have hap : a ∉ p := fun h => habar (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have haQ : algebraMap A B a ∉ Q.asIdeal := hap
  have hF : Module.Flat (A ⧸ p) ((A ⧸ p) ⊗[A] Localization.Away (algebraMap A B a)) := by
    refine flat_fibre_away p a ?_
    exact Module.Flat.of_linearEquiv
      ((TensorProduct.rid ((A ⧸ p) ⊗[A] B) (Localization (Submonoid.powers
        (algebraMap (A ⧸ p) ((A ⧸ p) ⊗[A] B)
          (Ideal.Quotient.mk p a))))).restrictScalars (A ⧸ p)).symm
  refine ⟨algebraMap A B a * b, fun h => (Q.2.mem_or_mem h).elim haQ hbQ, fun Q' hQQ' hg => ?_⟩
  have haQ' : algebraMap A B a ∉ Q'.asIdeal := fun h => hg (Q'.asIdeal.mul_mem_right b h)
  have hbQ' : b ∉ Q'.asIdeal := fun h => hg (Q'.asIdeal.mul_mem_left _ h)
  set p' : Ideal A := Q'.asIdeal.comap (algebraMap A B) with hp'def
  have hpp' : p ≤ p' := Ideal.comap_mono hQQ'
  refine flat_of_tors Q' p' rfl fun k hk => ?_
  let X : Ideal (A ⧸ p) := p'.map (Ideal.Quotient.mk p)
  let π : ↥p' →ₗ[A] ↥X :=
    { toFun := fun x => ⟨Ideal.Quotient.mk p x, Ideal.mem_map_of_mem _ x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun r x => Subtype.ext (by
        simp only [SetLike.val_smul, smul_eq_mul, RingHom.id_apply, map_mul]
        rfl) }
  let ι : ↥p →ₗ[A] ↥p' := Submodule.inclusion hpp'
  let j : ↥X →ₗ[A] (A ⧸ p) := X.subtype.restrictScalars A
  have hexact : Function.Exact ι π := by
    intro x
    constructor
    · intro hx
      have hx' : Ideal.Quotient.mk p (x : A) = 0 := congrArg Subtype.val hx
      exact ⟨⟨x, Ideal.Quotient.eq_zero_iff_mem.mp hx'⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr z.2)
  have hπsurj : Function.Surjective π := by
    intro y
    obtain ⟨x, hx, hxy⟩ := (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective).mp y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hjπ : j ∘ₗ π = (Ideal.Quotient.mkₐ A p).toLinearMap ∘ₗ p'.subtype := by ext; rfl
  have hιsub : p'.subtype ∘ₗ ι = p.subtype := by ext; rfl
  have hk0 : LinearMap.lTensor B p'.subtype k = 0 := (mem_K _ k).mp hk
  have hkbar : LinearMap.lTensor B π k ∈ K (B := B) j := by
    rw [mem_K, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hjπ, LinearMap.lTensor_comp,
      LinearMap.comp_apply, hk0, map_zero]
  have hinj := injective_lTensor_away (B := B) p a X
  obtain ⟨s, ⟨n, rfl⟩, hs⟩ := (injective_lTensor_iff (Submonoid.powers (algebraMap A B a))
    (Localization.Away (algebraMap A B a)) j).mp hinj _ hkbar
  have h3 : LinearMap.lTensor B π ((algebraMap A B a ^ n) • k) = 0 := by
    rw [← TensorProduct.AlgebraTensorModule.coe_lTensor (A := B), map_smul,
      TensorProduct.AlgebraTensorModule.coe_lTensor, hs]
  obtain ⟨y, hy⟩ := (lTensor_exact B hexact hπsurj _).mp h3
  have hyK : y ∈ K (B := B) p.subtype := by
    rw [mem_K, ← hιsub, LinearMap.lTensor_comp, LinearMap.comp_apply, hy,
      ← TensorProduct.AlgebraTensorModule.coe_lTensor (A := B), map_smul,
      TensorProduct.AlgebraTensorModule.coe_lTensor, hk0, smul_zero]
  have hby : b • y = 0 := hb y hyK
  refine ⟨b * algebraMap A B a ^ n, ?_, ?_⟩
  · intro hmem
    rcases Q'.2.mem_or_mem hmem with h | h
    · exact hbQ' h
    · exact haQ' (Q'.2.mem_of_pow_mem n h)
  · rw [mul_smul, ← hy, ← TensorProduct.AlgebraTensorModule.coe_lTensor (A := B), ← map_smul, hby,
      map_zero]

end Step

end Fibre

theorem isOpen_flatLocus {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [Algebra.FiniteType A B] :
    IsOpen {Q : PrimeSpectrum B | Module.Flat A (Localization.AtPrime Q.asIdeal)} := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  refine isOpen_of_nagata _ (fun Q Q' h hQ => ?_) (fun Q hQ => ?_)
  · have : Module.Flat A (Localization.AtPrime Q.asIdeal) := hQ
    exact flat_of_le h
  · have : Module.Flat A (Localization.AtPrime Q.asIdeal) := hQ
    exact fibre_step Q

end OpenFlatLocus

end

end Module_Flat_isOpen_setOf_flat_localization_atPrime
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_Flat_isOpen_setOf_flat_localization_atPrime TensorProduct in
theorem Module.Flat.isOpen_setOf_flat_localization_atPrime
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [Algebra.FiniteType A B] :
    IsOpen {Q : PrimeSpectrum B | Module.Flat A (Localization.AtPrime Q.asIdeal)} :=
  OpenFlatLocus.isOpen_flatLocus

end Src_DotTwoNeronPort132

section Src_DotTwoNeronPort183

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme
namespace AlgebraicCurves.Geometry.Sheaves.Proofs.IsoGluing

open CategoryTheory
open Opposite

universe u v

noncomputable section

namespace AlgebraicGeometry


namespace Scheme


namespace Modules


namespace IsoGlueAux


open AlgebraicCurves.Geometry.Sheaves.Proofs.IsoGluing.AlgebraicGeometry.Scheme.Modules
open TopologicalSpace

universe w

variable {X Y Z : Scheme.{u}}

lemma map_bijective_of_eq (M : X.Modules) {U V : X.Opens} (e : U = V) (i : U ⟶ V) :
    Function.Bijective (M.presheaf.map i.op) := by
  subst e
  obtain rfl : i = 𝟙 U := Subsingleton.elim _ _
  rw [op_id, M.presheaf.map_id]
  exact Function.bijective_id

lemma pullbackComp_inv_app_app_pullbackLocalSection (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (U : Z.Opens) (s : Γ(M, U)) :
    ((pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U) (pullbackLocalSection (f ≫ g) s) =
      pullbackLocalSection f (pullbackLocalSection g s) := by
  have h := unit_conjugateEquiv ((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv M
  rw [conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  have h' := congrArg (fun k => Scheme.Modules.Hom.app k U s) h
  rw [pullbackLocalSection_def, pullbackLocalSection_def, pullbackLocalSection_def]
  exact h'.symm

lemma pullbackComp_hom_app_app_pullbackLocalSection (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (U : Z.Opens) (s : Γ(M, U)) :
    ((pullbackComp f g).hom.app M).app ((f ≫ g) ⁻¹ᵁ U)
        (pullbackLocalSection f (pullbackLocalSection g s)) =
      pullbackLocalSection (f ≫ g) s := by
  rw [← pullbackComp_inv_app_app_pullbackLocalSection f g M U s, ← CategoryTheory.comp_apply,
    ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app,
      CategoryTheory.id_apply]

lemma pullbackLocalSection_bijective_of_le (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)
    (W : Y.Opens) (hW : W ≤ f.opensRange) :
    Function.Bijective (fun s : Γ(M, W) => pullbackLocalSection f s) := by
  have e : f ''ᵁ f ⁻¹ᵁ W = W := by rw [f.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW]
  have key : ∀ s : Γ(M, W), pullbackLocalSection f s =
      (((restrictAdjunction f).leftAdjointUniq (pullbackPushforwardAdjunction f)).hom.app M).app
        (f ⁻¹ᵁ W)
        (M.presheaf.map (homOfLE (f.image_preimage_le W)).op s) := by
    intro s
    have h := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction f)
      (pullbackPushforwardAdjunction f) M
    have h' := congrArg (fun k => Scheme.Modules.Hom.app k W s) h
    rw [pullbackLocalSection_def]
    exact h'.symm
  rw [show (fun s : Γ(M, W) => pullbackLocalSection f s) =
      ((((restrictAdjunction f).leftAdjointUniq (pullbackPushforwardAdjunction f)).hom.app M).app
        (f ⁻¹ᵁ W)) ∘
        (M.presheaf.map (homOfLE (f.image_preimage_le W)).op) from funext key]
  exact (ConcreteCategory.bijective_of_isIso _).comp (map_bijective_of_eq M e (homOfLE
    (f.image_preimage_le W)))

lemma sections_eq_of_cover (M : X.Modules) {K : Type w} (W : X.Opens) (Wk : K → X.Opens)
    (hle : ∀ k, Wk k ≤ W) (hcov : W ≤ ⨆ k, Wk k) (s t : Γ(M, W))
    (h : ∀ k, M.presheaf.map (homOfLE (hle k)).op s = M.presheaf.map (homOfLE (hle k)).op t) : s =
      t :=
  TopCat.Sheaf.eq_of_locally_eq' (C := Ab) ⟨M.presheaf, M.isSheaf⟩ Wk W (fun k => homOfLE (hle k))
    hcov s t h

section transport

variable {M N P : X.Modules} {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]

def pb (M : X.Modules) {W : X.Opens} (hW : W ≤ f.opensRange) :
    Γ(M, W) ≃ Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ W) :=
  Equiv.ofBijective _ (pullbackLocalSection_bijective_of_le f M W hW)

@[local simp] lemma pb_apply (M : X.Modules) {W : X.Opens} (hW : W ≤ f.opensRange) (x : Γ(M, W)) :
    pb f M hW x = pullbackLocalSection f x := rfl

def T (Φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)
    {W : X.Opens} (hW : W ≤ f.opensRange) (x : Γ(M, W)) : Γ(N, W) :=
  (pb f N hW).symm (Φ.app (f ⁻¹ᵁ W) (pullbackLocalSection f x))

lemma pullbackLocalSection_T (Φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback
  f).obj N)
    {W : X.Opens} (hW : W ≤ f.opensRange) (x : Γ(M, W)) :
    pullbackLocalSection f (T f Φ hW x) = Φ.app (f ⁻¹ᵁ W) (pullbackLocalSection f x) :=
  (pb f N hW).apply_symm_apply _

lemma T_comp (Φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)
    (Φ' : (Scheme.Modules.pullback f).obj N ⟶ (Scheme.Modules.pullback f).obj P)
    {W : X.Opens} (hW : W ≤ f.opensRange) (x : Γ(M, W)) :
    T f (Φ ≫ Φ') hW x = T f Φ' hW (T f Φ hW x) := by
  apply (pb f P hW).injective
  simp only [pb_apply, pullbackLocalSection_T, Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply]

lemma T_id {W : X.Opens} (hW : W ≤ f.opensRange) (x : Γ(M, W)) :
    T f (𝟙 ((Scheme.Modules.pullback f).obj M)) hW x = x := by
  apply (pb f M hW).injective
  simp only [pb_apply, pullbackLocalSection_T, Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]

lemma T_add (Φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)
    {W : X.Opens} (hW : W ≤ f.opensRange) (x y : Γ(M, W)) :
    T f Φ hW (x + y) = T f Φ hW x + T f Φ hW y := by
  apply (pb f N hW).injective
  simp only [pb_apply, pullbackLocalSection_T, pullbackLocalSection_add, map_add]

lemma T_smul (Φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)
    {W : X.Opens} (hW : W ≤ f.opensRange) (r : Γ(X, W)) (x : Γ(M, W)) :
    T f Φ hW (r • x) = r • T f Φ hW x := by
  apply (pb f N hW).injective
  simp only [pb_apply, pullbackLocalSection_T, pullbackLocalSection_smul,
    Scheme.Modules.Hom.app_smul]

lemma T_restrict (Φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)
    {W W' : X.Opens} (hW : W ≤ f.opensRange) (h : W' ≤ W) (x : Γ(M, W)) :
    N.presheaf.map (homOfLE h).op (T f Φ hW x) = T f Φ (h.trans hW) (M.presheaf.map (homOfLE h).op
      x) := by
  apply (pb f N (h.trans hW)).injective
  simp only [pb_apply]
  rw [pullbackLocalSection_T, ← map_homOfLE_pullbackLocalSection f h,
    ← map_homOfLE_pullbackLocalSection f h, pullbackLocalSection_T]
  exact (PresheafOfModules.naturality_apply Φ.val
    (homOfLE (show f ⁻¹ᵁ W' ≤ f ⁻¹ᵁ W from fun _ hx => h hx)).op
    (pullbackLocalSection f x)).symm

def Tlin (Φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)
    {W : X.Opens} (hW : W ≤ f.opensRange) : Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W) where
  toFun := T f Φ hW
  map_add' := T_add f Φ hW
  map_smul' := T_smul f Φ hW

@[local simp] lemma Tlin_apply (Φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback
  f).obj N)
    {W : X.Opens} (hW : W ≤ f.opensRange) (x : Γ(M, W)) : Tlin f Φ hW x = T f Φ hW x := rfl

end transport

lemma T_nest {M N : X.Modules} {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X)
    [IsOpenImmersion f₁] [IsOpenImmersion f₂] (j : Y₂ ⟶ Y₁) (hj : j ≫ f₁ = f₂)
    (E₁ : (Scheme.Modules.pullback f₁).obj M ≅ (Scheme.Modules.pullback f₁).obj N)
    (E₂ : (Scheme.Modules.pullback f₂).obj M ≅ (Scheme.Modules.pullback f₂).obj N)
    (hc : (Scheme.Modules.pullback j).mapIso E₁ =
      ((pullbackComp j f₁).app M ≪≫ (pullbackCongr hj).app M) ≪≫ E₂ ≪≫
        ((pullbackComp j f₁).app N ≪≫ (pullbackCongr hj).app N).symm)
    {W : X.Opens} (hW₁ : W ≤ f₁.opensRange) (hW₂ : W ≤ f₂.opensRange) :
    (∀ x : Γ(M, W), T f₁ E₁.hom hW₁ x = T f₂ E₂.hom hW₂ x) ∧
      (∀ x : Γ(N, W), T f₁ E₁.inv hW₁ x = T f₂ E₂.inv hW₂ x) := by
  subst hj
  have key : ∀ (P : X.Modules) (y : Γ(P, W)),
      ((pullbackComp j f₁).app P ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).app P).hom.app ((j ≫
        f₁) ⁻¹ᵁ W)
          (pullbackLocalSection j (pullbackLocalSection f₁ y)) =
        pullbackLocalSection (j ≫ f₁) y := by
    intro P y
    have h1 : ((pullbackComp j f₁).app P ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).app P).hom.app
        ((j ≫ f₁) ⁻¹ᵁ W) (pullbackLocalSection j (pullbackLocalSection f₁ y)) =
      ((pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).hom.app P).app ((j ≫ f₁) ⁻¹ᵁ W)
        (((pullbackComp j f₁).hom.app P).app ((j ≫ f₁) ⁻¹ᵁ W)
          (pullbackLocalSection j (pullbackLocalSection f₁ y))) := rfl
    rw [h1, pullbackComp_hom_app_app_pullbackLocalSection]
    simp [pullbackCongr]
    rfl
  have hih : ∀ (P : X.Modules) (z : Γ((Scheme.Modules.pullback (j ≫ f₁)).obj P, (j ≫ f₁) ⁻¹ᵁ W)),
      ((pullbackComp j f₁).app P ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).app P).hom.app ((j ≫
        f₁) ⁻¹ᵁ W)
        (((pullbackComp j f₁).app P ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).app P).inv.app ((j
          ≫ f₁) ⁻¹ᵁ W) z)
        = z := fun P z =>
    congrArg (fun ψ => Scheme.Modules.Hom.app ψ ((j ≫ f₁) ⁻¹ᵁ W) z)
      ((pullbackComp j f₁).app P ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).app P).inv_hom_id
  have h2 : ∀ x : Γ(M, W),
      Scheme.Modules.Hom.app (M := (Scheme.Modules.pullback f₁ ⋙ Scheme.Modules.pullback j).obj M)
          (N := (Scheme.Modules.pullback f₁ ⋙ Scheme.Modules.pullback j).obj N)
          ((Scheme.Modules.pullback j).map E₁.hom) ((j ≫ f₁) ⁻¹ᵁ W)
          (pullbackLocalSection j (pullbackLocalSection f₁ x)) =
        ((pullbackComp j f₁).app N ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).app N).inv.app ((j ≫
          f₁) ⁻¹ᵁ W) (E₂.hom.app ((j ≫ f₁) ⁻¹ᵁ W)
          (((pullbackComp j f₁).app M ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).app M).hom.app
            ((j ≫ f₁) ⁻¹ᵁ W) (pullbackLocalSection j (pullbackLocalSection f₁ x)))) := by
    intro x
    have h := congrArg (fun ψ : (Scheme.Modules.pullback f₁ ⋙ Scheme.Modules.pullback j).obj M ⟶
        (Scheme.Modules.pullback f₁ ⋙ Scheme.Modules.pullback j).obj N =>
      Scheme.Modules.Hom.app ψ ((j ≫ f₁) ⁻¹ᵁ W) (pullbackLocalSection j (pullbackLocalSection f₁
        x)))
      (congrArg Iso.hom hc)
    simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Scheme.Modules.Hom.comp_app] at h
    exact h
  have h2' : ∀ x : Γ(N, W),
      Scheme.Modules.Hom.app (M := (Scheme.Modules.pullback f₁ ⋙ Scheme.Modules.pullback j).obj N)
          (N := (Scheme.Modules.pullback f₁ ⋙ Scheme.Modules.pullback j).obj M)
          ((Scheme.Modules.pullback j).map E₁.inv) ((j ≫ f₁) ⁻¹ᵁ W)
          (pullbackLocalSection j (pullbackLocalSection f₁ x)) =
        ((pullbackComp j f₁).app M ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).app M).inv.app ((j ≫
          f₁) ⁻¹ᵁ W) (E₂.inv.app ((j ≫ f₁) ⁻¹ᵁ W)
          (((pullbackComp j f₁).app N ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫ f₁)).app N).hom.app
            ((j ≫ f₁) ⁻¹ᵁ W) (pullbackLocalSection j (pullbackLocalSection f₁ x)))) := by
    intro x
    have h := congrArg (fun ψ : (Scheme.Modules.pullback f₁ ⋙ Scheme.Modules.pullback j).obj N ⟶
        (Scheme.Modules.pullback f₁ ⋙ Scheme.Modules.pullback j).obj M =>
      Scheme.Modules.Hom.app ψ ((j ≫ f₁) ⁻¹ᵁ W) (pullbackLocalSection j (pullbackLocalSection f₁
        x)))
      (congrArg Iso.inv hc)
    simp only [Functor.mapIso_inv, Iso.trans_inv, Iso.symm_inv, Scheme.Modules.Hom.comp_app] at h
    exact h
  constructor
  · intro x
    apply (pb (j ≫ f₁) N hW₂).injective
    simp only [pb_apply]
    rw [pullbackLocalSection_T (j ≫ f₁) E₂.hom hW₂,
      ← key N (T f₁ E₁.hom hW₁ x), pullbackLocalSection_T f₁ E₁.hom hW₁,
      pullbackLocalSection_app j E₁.hom (pullbackLocalSection f₁ x), ← key M x,
      ← hih N (E₂.hom.app ((j ≫ f₁) ⁻¹ᵁ W) (((pullbackComp j f₁).app M ≪≫ (pullbackCongr (rfl : j
        ≫ f₁ = j ≫ f₁)).app M).hom.app ((j ≫ f₁) ⁻¹ᵁ W)
        (pullbackLocalSection j (pullbackLocalSection f₁ x))))]
    exact congrArg (fun z => ((pullbackComp j f₁).app N ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫
      f₁)).app N).hom.app ((j ≫ f₁) ⁻¹ᵁ W) z) (h2 x)
  · intro x
    apply (pb (j ≫ f₁) M hW₂).injective
    simp only [pb_apply]
    rw [pullbackLocalSection_T (j ≫ f₁) E₂.inv hW₂,
      ← key M (T f₁ E₁.inv hW₁ x), pullbackLocalSection_T f₁ E₁.inv hW₁,
      pullbackLocalSection_app j E₁.inv (pullbackLocalSection f₁ x), ← key N x,
      ← hih M (E₂.inv.app ((j ≫ f₁) ⁻¹ᵁ W) (((pullbackComp j f₁).app N ≪≫ (pullbackCongr (rfl : j
        ≫ f₁ = j ≫ f₁)).app N).hom.app ((j ≫ f₁) ⁻¹ᵁ W)
        (pullbackLocalSection j (pullbackLocalSection f₁ x))))]
    exact congrArg (fun z => ((pullbackComp j f₁).app M ≪≫ (pullbackCongr (rfl : j ≫ f₁ = j ≫
      f₁)).app M).hom.app ((j ≫ f₁) ⁻¹ᵁ W) z) (h2' x)

section cover

lemma le_opensRange {O W : X.Opens} (hW : W ≤ O) : W ≤ O.ι.opensRange := by
  rwa [Scheme.Opens.opensRange_ι]

variable {M N : X.Modules} {ι : Type v} (U : ι → X.Opens)
  (hB : ∀ i j, U i ⊓ U j ≤ ⨆ (k : {k : ι // U k ≤ U i ⊓ U j}), U k.1)
  (Φ : ∀ i, (Scheme.Modules.pullback (U i).ι).obj M ⟶ (Scheme.Modules.pullback (U i).ι).obj N)
  (hn : ∀ (i j : ι) (h : U j ≤ U i) (W : X.Opens) (hW : W ≤ U j) (x : Γ(M, W)),
    T (U i).ι (Φ i) (le_opensRange (hW.trans h)) x = T (U j).ι (Φ j) (le_opensRange hW) x)

include hB hn in
lemma T_indep {i j : ι} {W : X.Opens} (hWi : W ≤ U i) (hWj : W ≤ U j) (x : Γ(M, W)) :
    T (U i).ι (Φ i) (le_opensRange hWi) x = T (U j).ι (Φ j) (le_opensRange hWj) x := by
  refine sections_eq_of_cover N W (fun k : {k : ι // U k ≤ U i ⊓ U j} => W ⊓ U k.1)
    (fun k => inf_le_left) ?_ _ _ ?_
  · intro z hz
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hB i j ⟨hWi hz, hWj hz⟩)
    exact Opens.mem_iSup.mpr ⟨k, ⟨hz, hk⟩⟩
  · intro k
    rw [T_restrict, T_restrict]
    exact (hn i k.1 (k.2.trans inf_le_left) (W ⊓ U k.1) inf_le_right _).trans
      (hn j k.1 (k.2.trans inf_le_right) (W ⊓ U k.1) inf_le_right _).symm

def fam (W : X.Opens) (hW : ∃ i, W ≤ U i) : Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W) :=
  Tlin (U hW.choose).ι (Φ hW.choose) (le_opensRange hW.choose_spec)

lemma fam_apply (W : X.Opens) (hW : ∃ i, W ≤ U i) (x : Γ(M, W)) :
    fam U Φ W hW x = T (U hW.choose).ι (Φ hW.choose) (le_opensRange hW.choose_spec) x := rfl
include hB hn in
lemma fam_eq {i : ι} (W : X.Opens) (hW : ∃ i, W ≤ U i) (hWi : W ≤ U i) (x : Γ(M, W)) :
    fam U Φ W hW x = T (U i).ι (Φ i) (le_opensRange hWi) x := by
  rw [fam_apply]; exact T_indep U hB Φ hn hW.choose_spec hWi x
include hB hn in
lemma fam_restrict (W W' : X.Opens) (hW : ∃ i, W ≤ U i) (h : W' ≤ W) (x : Γ(M, W)) :
    N.presheaf.map (homOfLE h).op (fam U Φ W hW x) =
      fam U Φ W' (hW.imp fun _ hi => h.trans hi) (M.presheaf.map (homOfLE h).op x) := by
  rw [fam_apply, fam_apply, T_restrict]
  exact T_indep U hB Φ hn (h.trans hW.choose_spec) (hW.imp fun _ hi => h.trans hi).choose_spec _

end cover

end AlgebraicGeometry.Scheme.Modules.IsoGlueAux



end
end IsoGluing
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end ProofImplementation
noncomputable section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.IsoGluing
open CategoryTheory
open Opposite
open AlgebraicGeometry

universe u v

open AlgebraicGeometry.Scheme.Modules.IsoGlueAux in
theorem
  AlgebraicGeometry.Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_iSup_eq_top
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (hB : ∀ i j, U i ⊓ U j ≤ ⨆ (k : {k : ι // U k ≤ U i ⊓ U j}), U k.1)
    (e : ∀ i, (Scheme.Modules.pullback (U i).ι).obj M ≅ (Scheme.Modules.pullback (U i).ι).obj N)
    (he : ∀ (i j : ι) (h : U j ≤ U i),
      (Scheme.Modules.pullback (X.homOfLE h)).mapIso (e i) =
        ((Scheme.Modules.pullbackComp (X.homOfLE h) (U i).ι).app M ≪≫
            (Scheme.Modules.pullbackCongr (X.homOfLE_ι h)).app M) ≪≫
          e j ≪≫
          ((Scheme.Modules.pullbackComp (X.homOfLE h) (U i).ι).app N ≪≫
            (Scheme.Modules.pullbackCongr (X.homOfLE_ι h)).app N).symm) :
    ∃! f : M ≅ N, ∀ i, (Scheme.Modules.pullback (U i).ι).mapIso f = e i := by
  have hn_hom : ∀ (i j : ι) (h : U j ≤ U i) (W : X.Opens) (hW : W ≤ U j) (x : Γ(M, W)),
      T (U i).ι (e i).hom (le_opensRange (hW.trans h)) x = T (U j).ι (e j).hom (le_opensRange hW)
        x := by
    intro i j h W hW x
    exact (T_nest (U i).ι (U j).ι (X.homOfLE h) (X.homOfLE_ι h) (e i) (e j) (he i j h)
      (le_opensRange (hW.trans h)) (le_opensRange hW)).1 x
  have hn_inv : ∀ (i j : ι) (h : U j ≤ U i) (W : X.Opens) (hW : W ≤ U j) (x : Γ(N, W)),
      T (U i).ι (e i).inv (le_opensRange (hW.trans h)) x = T (U j).ι (e j).inv (le_opensRange hW)
        x := by
    intro i j h W hW x
    exact (T_nest (U i).ι (U j).ι (X.homOfLE h) (X.homOfLE_ι h) (e i) (e j) (he i j h)
      (le_opensRange (hW.trans h)) (le_opensRange hW)).2 x
  obtain ⟨F, hF, hFu⟩ := AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top M
    N U hU
    (fam U (fun i => (e i).hom)) (fam_restrict U hB (fun i => (e i).hom) hn_hom)
  obtain ⟨G, hG, -⟩ := AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top N M
    U hU
    (fam U (fun i => (e i).inv)) (fam_restrict U hB (fun i => (e i).inv) hn_inv)
  have hid : ∀ (P : X.Modules) (a : P ⟶ P),
      (∀ (W : X.Opens) (hW : ∃ i, W ≤ U i) (x : Γ(P, W)), a.app W x = x) → a = 𝟙 P := by
    intro P a ha
    obtain ⟨I, -, hIu⟩ := AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top
      P P U hU
      (fun W _ => LinearMap.id) (fun W W' hW h x => rfl)
    exact (hIu a (fun W hW x => ha W hW x)).trans (hIu (𝟙 P) (fun W hW x => rfl)).symm
  have hFG : F ≫ G = 𝟙 M := hid M (F ≫ G) (fun W hW x => by
    rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, hF W hW, hG W hW, fam_apply,
      fam_apply,
      ← T_comp, Iso.hom_inv_id, T_id])
  have hGF : G ≫ F = 𝟙 N := hid N (G ≫ F) (fun W hW x => by
    rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, hG W hW, hF W hW, fam_apply,
      fam_apply,
      ← T_comp, Iso.inv_hom_id, T_id])
  refine ⟨⟨F, G, hFG, hGF⟩, ?_, ?_⟩
  · intro i
    apply Iso.ext
    change (Scheme.Modules.pullback (U i).ι).map F = (e i).hom
    apply Scheme.Modules.pullback_hom_ext
    intro W s
    rw [← Scheme.Modules.pullbackLocalSection_app]
    have hle : W ⊓ U i ≤ W := inf_le_left
    have heq : (U i).ι ⁻¹ᵁ (W ⊓ U i) = (U i).ι ⁻¹ᵁ W := by
      rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, inf_top_eq]
    apply (map_bijective_of_eq ((Scheme.Modules.pullback (U i).ι).obj N) heq
      (homOfLE (show (U i).ι ⁻¹ᵁ (W ⊓ U i) ≤ (U i).ι ⁻¹ᵁ W from fun _ hx => hle hx))).1
    have hFnat : F.app (W ⊓ U i) (M.presheaf.map (homOfLE hle).op s) =
        N.presheaf.map (homOfLE hle).op (F.app W s) :=
      PresheafOfModules.naturality_apply F.val (homOfLE hle).op s
    have henat :
        (e i).hom.app ((U i).ι ⁻¹ᵁ (W ⊓ U i))
          (((Scheme.Modules.pullback (U i).ι).obj M).presheaf.map
            (homOfLE (show (U i).ι ⁻¹ᵁ (W ⊓ U i) ≤ (U i).ι ⁻¹ᵁ W from
              fun _ hx => hle hx)).op (Scheme.Modules.pullbackLocalSection (U i).ι s)) =
        ((Scheme.Modules.pullback (U i).ι).obj N).presheaf.map
          (homOfLE (show (U i).ι ⁻¹ᵁ (W ⊓ U i) ≤ (U i).ι ⁻¹ᵁ W from
            fun _ hx => hle hx)).op
          ((e i).hom.app ((U i).ι ⁻¹ᵁ W) (Scheme.Modules.pullbackLocalSection (U i).ι s)) :=
      PresheafOfModules.naturality_apply (e i).hom.val _ _
    rw [Scheme.Modules.map_homOfLE_pullbackLocalSection (U i).ι hle (F.app W s),
      ← hFnat,
      hF (W ⊓ U i) ⟨i, inf_le_right⟩,
      fam_eq U hB (fun i => (e i).hom) hn_hom (W ⊓ U i) ⟨i, inf_le_right⟩ inf_le_right,
      pullbackLocalSection_T, ← henat,
      Scheme.Modules.map_homOfLE_pullbackLocalSection (U i).ι hle s]
  · intro f' hf'
    apply Iso.ext
    apply hFu
    intro W hW x
    rw [fam_apply]
    symm
    apply (pb (U hW.choose).ι N (le_opensRange hW.choose_spec)).injective
    rw [pb_apply, pb_apply, pullbackLocalSection_T, Scheme.Modules.pullbackLocalSection_app (U
      hW.choose).ι f'.hom x,
      ← Functor.mapIso_hom, hf' hW.choose]
end

end Src_DotTwoNeronPort183

section Src_DotTwoNeronPort206

section IdealSheafData_ideal_comap_of_le

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_ideal_comap_of_le
open Algebra
open CommRingCat
open AlgebraicGeometry

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

open Algebra.IsPushout renaming ker_algebraMap_eq_map_ker → kerAlgebraMapEqMapKerRootS6
open CommRingCat renaming ker_eq_map_ker_of_isPushout → kerEqMapKerOfIsPushoutRootS6

namespace Algebra
namespace IsPushout
open IsPushout

theorem ker_algebraMap_eq_map_ker
    (R B C P : Type*) [CommRing R] [CommRing B] [CommRing C] [CommRing P]
    [Algebra R B] [Algebra R C] [Algebra B P] [Algebra C P] [Algebra R P]
    [IsScalarTower R B P] [IsScalarTower R C P] [Algebra.IsPushout R B C P]
    (hC : Function.Surjective (algebraMap R C)) :
    RingHom.ker (algebraMap B P) = (RingHom.ker (algebraMap R C)).map (algebraMap R B) := by
  exact kerAlgebraMapEqMapKerRootS6 R B C P hC

end Algebra.IsPushout

namespace CommRingCat

theorem ker_eq_map_ker_of_isPushout {R B C P : CommRingCat.{u}} {f : R ⟶ B} {g : R ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr)
    (hg : Function.Surjective g.hom) :
    RingHom.ker inl.hom = (RingHom.ker g.hom).map f.hom := by
  exact kerEqMapKerOfIsPushoutRootS6 h hg

end CommRingCat

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace IdealSheafData
open IdealSheafData
namespace ComapLocal

variable {X Y : Scheme.{u}}

theorem ideal_comap_top [IsAffine X] [IsAffine Y] (I : X.IdealSheafData) (f : Y ⟶ X) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top Y⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top X⟩).map f.appTop.hom := by
  have : IsAffine I.subscheme := isAffine_of_isAffineHom I.subschemeι
  have H := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback f I.subschemeι)
  have := CommRingCat.ker_eq_map_ker_of_isPushout H
    (I.subschemeι_app_surjective ⟨⊤, isAffineOpen_top X⟩)
  rw [← ker_subschemeι_app I ⟨⊤, isAffineOpen_top X⟩, comap, Scheme.Hom.ker_apply]
  exact this

theorem ideal_comap_of_le (I : X.IdealSheafData) (f : Y ⟶ X) (U : X.affineOpens)
    (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V hVU).hom := by
  suffices key : ∀ (U' : X.affineOpens) (V' : Y.affineOpens),
      U' = ⟨(U : X.Opens).ι ''ᵁ ⊤, by simpa only [Scheme.Opens.ι_image_top] using U.2⟩ →
      V' = ⟨(V : Y.Opens).ι ''ᵁ ⊤, by simpa only [Scheme.Opens.ι_image_top] using V.2⟩ →
      ∀ (e : (V' : Y.Opens) ≤ f ⁻¹ᵁ (U' : X.Opens)),
        (I.comap f).ideal V' = (I.ideal U').map (f.appLE U' V' e).hom from
    key U V (Subtype.ext (U : X.Opens).ι_image_top.symm)
      (Subtype.ext (V : Y.Opens).ι_image_top.symm) hVU
  rintro _ _ rfl rfl e
  have : IsAffine (U : X.Opens) := U.2
  have : IsAffine (V : Y.Opens) := V.2
  have h := ideal_comap_top (I.comap (U : X.Opens).ι) (f.resLE U V hVU)
  rw [← comap_comp, Scheme.Hom.resLE_comp_ι, comap_comp,
    ideal_comap_of_isOpenImmersion (I.comap f) (V : Y.Opens).ι,
    ideal_comap_of_isOpenImmersion I (U : X.Opens).ι] at h
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top] at h
  convert h using 2 <;> try rfl
  congr 1
  simp only [Scheme.Opens.topIso_hom, Scheme.Opens.topIso_inv, eqToHom_op]
  erw [Scheme.Hom.map_appLE_assoc, Scheme.Hom.appLE_map]

theorem ideal_comap_of_isAffineHom (I : X.IdealSheafData) (f : Y ⟶ X) [IsAffineHom f]
    (U : X.affineOpens) :
    (I.comap f).ideal ⟨f ⁻¹ᵁ U, U.2.preimage f⟩ = (I.ideal U).map (f.app U).hom := by
  rw [Scheme.Hom.app_eq_appLE]
  exact ideal_comap_of_le I f U ⟨f ⁻¹ᵁ U, U.2.preimage f⟩ le_rfl

end ComapLocal
end IdealSheafData
end Scheme
end AlgebraicGeometry
end Scheme_IdealSheafData_ideal_comap_of_le
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_ideal_comap_of_le AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_ideal_comap_of_le.AlgebraicGeometry AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_ideal_comap_of_le.AlgebraicGeometry.Scheme AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_ideal_comap_of_le.AlgebraicGeometry.Scheme.IdealSheafData AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_ideal_comap_of_le.AlgebraicGeometry.Scheme.IdealSheafData.ComapLocal
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry.Scheme
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
variable {X Y : Scheme.{u}}
theorem AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_top
    [IsAffine X] [IsAffine Y] (I : X.IdealSheafData) (f : Y ⟶ X) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top Y⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top X⟩).map f.appTop.hom :=
  open AlgebraicCurves.Geometry.Sheaves.Proofs in
  open Scheme_IdealSheafData_ideal_comap_of_le.AlgebraicGeometry.Scheme.IdealSheafData in
  ComapLocal.ideal_comap_top I f
theorem AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isAffineHom
    (I : X.IdealSheafData) (f : Y ⟶ X) [IsAffineHom f] (U : X.affineOpens) :
    (I.comap f).ideal ⟨f ⁻¹ᵁ U, U.2.preimage f⟩ = (I.ideal U).map (f.app U).hom :=
  open AlgebraicCurves.Geometry.Sheaves.Proofs in
  open Scheme_IdealSheafData_ideal_comap_of_le.AlgebraicGeometry.Scheme.IdealSheafData in
  ComapLocal.ideal_comap_of_isAffineHom I f U
end
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_IdealSheafData_ideal_comap_of_le
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct

end Scheme_IdealSheafData_ideal_comap_of_le
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_ideal_comap_of_le
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct
open CategoryTheory AlgebraicGeometry
    Scheme_IdealSheafData_ideal_comap_of_le.AlgebraicGeometry in
theorem AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le
    {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) (U : X.affineOpens)
    (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens)) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V hVU).hom :=
  AlgebraicGeometry.Scheme.IdealSheafData.ComapLocal.ideal_comap_of_le I f U V hVU
end
end ProofImplementation

end IdealSheafData_ideal_comap_of_le

section IdealSheafData_comap_injective_of_flat_of_surjective

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct AlgebraicGeometry

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_IdealSheafData_comap_injective_of_flat_of_surjective

end Scheme_IdealSheafData_comap_injective_of_flat_of_surjective
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_comap_injective_of_flat_of_surjective
theorem AlgebraicGeometry.Scheme.IdealSheafData.comap_injective_of_flat_of_surjective
    {X Y : Scheme.{u}} (π : Y ⟶ X) [Flat π] [Surjective π] :
    Function.Injective fun I : X.IdealSheafData => I.comap π := by
  intro I J h
  change I.comap π = J.comap π at h
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  have hU : IsAffineOpen (U : X.Opens) := U.2
  apply Ideal.eq_of_localization_maximal
  intro P hP
  let 𝔭 : PrimeSpectrum Γ(X, U) := ⟨P, hP.isPrime⟩
  obtain ⟨y, hy⟩ := π.surjective (hU.fromSpec 𝔭)
  have hyU : y ∈ π ⁻¹ᵁ (U : X.Opens) := by
    change π y ∈ (U : X.Opens)
    rw [hy, ← SetLike.mem_coe, ← hU.range_fromSpec]
    exact Set.mem_range_self 𝔭
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyU (π ⁻¹ᵁ (U : X.Opens)).isOpen
  have hφ : (π.appLE U V hVU).hom.Flat := Flat.flat_appLE π hU hV hVU
  let 𝔮 : PrimeSpectrum Γ(Y, V) := hV.primeIdealOf ⟨y, hyV⟩
  have h𝔮 : P = 𝔮.asIdeal.comap (π.appLE U V hVU).hom := by
    have h1 := IsAffineOpen.comap_primeIdealOf_appLE (U : X.Opens) hU V hV hVU hyV
    have h2 : hU.primeIdealOf ⟨π y, hVU hyV⟩ = 𝔭 :=
      hU.fromSpec.isOpenEmbedding.injective (by rw [IsAffineOpen.fromSpec_primeIdealOf]; exact hy)
    exact (congrArg PrimeSpectrum.asIdeal (h1.trans h2)).symm
  have hIJ : (I.ideal U).map (π.appLE U V hVU).hom = (J.ideal U).map (π.appLE U V hVU).hom := by
    rw [← Scheme.IdealSheafData.ideal_comap_of_le I π U ⟨V, hV⟩ hVU,
      ← Scheme.IdealSheafData.ideal_comap_of_le J π U ⟨V, hV⟩ hVU, h]
  let ψ := Localization.localRingHom P 𝔮.asIdeal (π.appLE U V hVU).hom h𝔮
  have hψ : ψ.Flat := RingHom.Flat.localRingHom hφ 𝔮.asIdeal P h𝔮
  let := ψ.toAlgebra
  have : Module.Flat (Localization.AtPrime P) (Localization.AtPrime 𝔮.asIdeal) := hψ
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime 𝔮.asIdeal)) :=
    show IsLocalHom ψ from inferInstance
  have : Module.FaithfullyFlat (Localization.AtPrime P) (Localization.AtPrime 𝔮.asIdeal) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  suffices hloc : ((I.ideal U).map (algebraMap _ (Localization.AtPrime P))).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime 𝔮.asIdeal)) =
      ((J.ideal U).map (algebraMap _ (Localization.AtPrime P))).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime 𝔮.asIdeal)) by
    have := congrArg
      (Ideal.comap (algebraMap (Localization.AtPrime P) (Localization.AtPrime 𝔮.asIdeal))) hloc
    rwa [Ideal.comap_map_eq_self_of_faithfullyFlat,
      Ideal.comap_map_eq_self_of_faithfullyFlat] at this
  have hcomm : ψ.comp (algebraMap Γ(X, U) (Localization.AtPrime P)) =
      (algebraMap Γ(Y, V) (Localization.AtPrime 𝔮.asIdeal)).comp (π.appLE U V hVU).hom :=
    RingHom.ext fun x => Localization.localRingHom_to_map P 𝔮.asIdeal _ h𝔮 x
  rw [Ideal.map_map, Ideal.map_map, RingHom.algebraMap_toAlgebra, hcomm, ← Ideal.map_map,
    ← Ideal.map_map, hIJ]
end

end IdealSheafData_comap_injective_of_flat_of_surjective

section IdealSheafData_comap_mul

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct AlgebraicGeometry

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_comap_mul

end Scheme_IdealSheafData_comap_mul
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_comap_mul
theorem AlgebraicGeometry.Scheme.IdealSheafData.comap_mul {X Y : Scheme.{u}}
    (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    (I * J).comap f = I.comap f * J.comap f := by
  let ι := Σ U : Y.affineOpens, {V : X.affineOpens // (V : X.Opens) ≤ f ⁻¹ᵁ (U : Y.Opens)}
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i : ι ↦ i.2.1) ?_ ?_
  · refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ U from hxU) (f ⁻¹ᵁ U).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, ⟨V, hV⟩, hVU⟩, hxV⟩
  · rintro ⟨U, V, hVU⟩
    change ((I * J).comap f).ideal V = (I.comap f * J.comap f).ideal V
    rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le _ f U V hVU]
    simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le I f U V hVU,
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le J f U V hVU, Ideal.map_mul]
end

end IdealSheafData_comap_mul

section IdealSheafData_eq_of_forall_comap_openCover_eq

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_IdealSheafData_eq_of_forall_comap_openCover_eq

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace IdealSheafData
open IdealSheafData

theorem eq_of_forall_comap_openCover_eq_aux
    {X : Scheme.{u}} (𝒰 : X.OpenCover) {I J : X.IdealSheafData}
    (h : ∀ i, I.comap (𝒰.f i) = J.comap (𝒰.f i)) : I = J := by
  refine ext_of_iSup_eq_top
    (fun p : Σ i, (𝒰.X i).affineOpens => ⟨𝒰.f p.1 ''ᵁ (p.2 : (𝒰.X p.1).Opens),
      p.2.2.image_of_isOpenImmersion _⟩) ?_ ?_
  · refine top_le_iff.mp fun x _ => ?_
    obtain ⟨y, hy⟩ := 𝒰.covers x
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ :=
      (𝒰.X (𝒰.idx x)).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨𝒰.idx x, ⟨W, hW⟩⟩, ⟨y, hyW, hy⟩⟩
  · rintro ⟨i, W⟩
    have hW := congrArg (fun K : (𝒰.X i).IdealSheafData => K.ideal W) (h i)
    simp only [ideal_comap_of_isOpenImmersion] at hW
    exact Ideal.comap_injective_of_surjective _
      (ConcreteCategory.bijective_of_isIso ((𝒰.f i).appIso (W : (𝒰.X i).Opens)).inv).2 hW

end AlgebraicGeometry.Scheme.IdealSheafData

end Scheme_IdealSheafData_eq_of_forall_comap_openCover_eq
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_eq_of_forall_comap_openCover_eq
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.IdealSheafData.eq_of_forall_comap_openCover_eq
    {X : Scheme.{u}} (𝒰 : X.OpenCover) {I J : X.IdealSheafData}
    (h : ∀ i, I.comap (𝒰.f i) = J.comap (𝒰.f i)) : I = J :=
  AlgebraicGeometry.Scheme.IdealSheafData.eq_of_forall_comap_openCover_eq_aux 𝒰 h
end
end ProofImplementation

end IdealSheafData_eq_of_forall_comap_openCover_eq

section IdealSheafData_exists_iso_subscheme_comap_of_support_subset_range

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_IdealSheafData_exists_iso_subscheme_comap_of_support_subset_range

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end Scheme_IdealSheafData_exists_iso_subscheme_comap_of_support_subset_range
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_exists_iso_subscheme_comap_of_support_subset_range
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem
  AlgebraicGeometry.Scheme.IdealSheafData.exists_iso_subscheme_comap_of_support_subset_range
    {X Y : Scheme.{u}} (I : X.IdealSheafData) (ψ : Y ⟶ X) [IsOpenImmersion ψ]
    (h : (I.support : Set X) ⊆ Set.range ψ) :
    ∃ e : (I.comap ψ).subscheme ≅ I.subscheme, e.hom ≫ I.subschemeι = (I.comap ψ).subschemeι ≫ ψ :=
      by
  have hZU : ∀ z : I.subscheme, I.subschemeι z ∈ Set.range ⇑ψ := by
    intro z
    apply h
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
  let _ : IsIso (pullback.snd ψ I.subschemeι) := by
    refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ ?_
    ext z
    simp only [Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    rw [Scheme.Pullback.range_snd]
    exact hZU z
  refine ⟨I.comapIso ψ ≪≫ asIso (pullback.snd ψ I.subschemeι), ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  rw [← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
end
end ProofImplementation

end IdealSheafData_exists_iso_subscheme_comap_of_support_subset_range

section IdealSheafData_comap_ofIdealTop

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_comap_ofIdealTop

universe u

open CategoryTheory AlgebraicGeometry

end Scheme_IdealSheafData_comap_ofIdealTop
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_comap_ofIdealTop
universe u
open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.IdealSheafData.comap_ofIdealTop
    {X Y : Scheme.{u}} (I : Ideal Γ(Y, ⊤)) (f : X ⟶ Y) :
    (Scheme.IdealSheafData.ofIdealTop I).comap f
      = Scheme.IdealSheafData.ofIdealTop (I.map f.appTop.hom) := by
  let ι := {p : X.affineOpens × Y.affineOpens // (p.1 : X.Opens) ≤ f ⁻¹ᵁ (p.2 : Y.Opens)}
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i : ι => i.1.1) ?_ ?_
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f.base x)) isOpen_univ
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ f ⁻¹ᵁ V from hxV) (f ⁻¹ᵁ V).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hUV⟩, hxU⟩
  · rintro ⟨⟨U, V⟩, hUV⟩
    rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le _ f V U hUV,
      Scheme.IdealSheafData.ofIdealTop_ideal,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_map]
    congr 1
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    congr 1
    simp only [Scheme.Hom.appTop, Scheme.Hom.appLE]
    rw [← Category.assoc, f.naturality, Category.assoc, ← Functor.map_comp]
    rfl
end
end ProofImplementation

end IdealSheafData_comap_ofIdealTop

end Src_DotTwoNeronPort206

section Src_DotTwoTamePort072

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LubinTate
namespace Valuations

def absoluteValueDist {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) : ℝ :=
  v (x - y)

theorem absoluteValueDist_nonneg
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    0 ≤ absoluteValueDist v x y := by
  exact v.nonneg (x - y)

theorem absoluteValueDist_eq_zero_iff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    absoluteValueDist v x y = 0 ↔ x = y := by
  change v (x - y) = 0 ↔ x = y
  exact AbsoluteValue.map_sub_eq_zero_iff (abv := v) x y

@[simp]
theorem absoluteValueDist_self
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x : K) :
    absoluteValueDist v x x = 0 := by
  simpa using (absoluteValueDist_eq_zero_iff v x x).mpr rfl

theorem absoluteValueDist_comm
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    absoluteValueDist v x y = absoluteValueDist v y x := by
  simpa [absoluteValueDist] using (AbsoluteValue.map_sub v x y)

theorem absoluteValueDist_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y z : K) :
    absoluteValueDist v x z ≤
      absoluteValueDist v x y + absoluteValueDist v y z := by
  simpa [absoluteValueDist] using v.sub_le x y z

theorem absoluteValueUniformity_basis
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    (@uniformity K v.uniformSpace).HasBasis ((0 : ℝ) < ·)
      (fun ε => {p : K × K | absoluteValueDist v p.2 p.1 < ε}) := by
  simpa [absoluteValueDist] using
    (AbsoluteValue.hasBasis_uniformity (abv := v))

def TrivialAbsoluteValue {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ x : K, x ≠ 0 → v x = 1

theorem not_trivialAbsoluteValue_iff_exists_ne_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    ¬ TrivialAbsoluteValue v ↔ ∃ x : K, x ≠ 0 ∧ v x ≠ 1 := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    intro x hx
    by_contra hvx
    exact hnone ⟨x, hx, hvx⟩
  · rintro ⟨x, hx, hvx⟩ htriv
    exact hvx (htriv x hx)

theorem not_trivialAbsoluteValue_iff_isNontrivial
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    ¬ TrivialAbsoluteValue v ↔ v.IsNontrivial := by
  exact not_trivialAbsoluteValue_iff_exists_ne_one v

theorem absoluteValue_axioms
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    (∀ x : K, 0 ≤ v x ∧ (v x = 0 ↔ x = 0)) ∧
      (∀ x y : K, v (x * y) = v x * v y) ∧
        ∀ x y : K, v (x + y) ≤ v x + v y := by
  exact ⟨fun x => ⟨v.nonneg x, v.eq_zero⟩, v.map_mul, v.add_le⟩

theorem absoluteValue_finset_sum_le
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → K) :
    v (s.sum f) ≤ s.sum (fun i => v (f i)) := by
  exact v.sum_le s f

def EquivalentAbsoluteValues {K : Type*} [Field K]
    (v w : AbsoluteValue K ℝ) : Prop :=
  IsHomeomorph (WithAbs.congr v w (.refl K))

theorem equivalentAbsoluteValues_iff_isEquiv
    {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v w ↔ v.IsEquiv w :=
  (AbsoluteValue.isEquiv_iff_isHomeomorph v w).symm

theorem equivalentAbsoluteValues_of_isEquiv
    {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : v.IsEquiv w) :
    EquivalentAbsoluteValues v w :=
  (equivalentAbsoluteValues_iff_isEquiv v w).mpr h

theorem isEquiv_of_equivalentAbsoluteValues
    {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : EquivalentAbsoluteValues v w) :
    v.IsEquiv w :=
  (equivalentAbsoluteValues_iff_isEquiv v w).mp h

theorem equivalentAbsoluteValues_refl
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v v :=
  equivalentAbsoluteValues_of_isEquiv (AbsoluteValue.IsEquiv.rfl (v := v))

theorem equivalentAbsoluteValues_symm
    {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : EquivalentAbsoluteValues v w) :
    EquivalentAbsoluteValues w v :=
  equivalentAbsoluteValues_of_isEquiv
    (isEquiv_of_equivalentAbsoluteValues h).symm

theorem equivalentAbsoluteValues_trans
    {K : Type*} [Field K] {v₁ v₂ v₃ : AbsoluteValue K ℝ}
    (h₁₂ : EquivalentAbsoluteValues v₁ v₂)
    (h₂₃ : EquivalentAbsoluteValues v₂ v₃) :
    EquivalentAbsoluteValues v₁ v₃ :=
  equivalentAbsoluteValues_of_isEquiv
    ((isEquiv_of_equivalentAbsoluteValues h₁₂).trans
      (isEquiv_of_equivalentAbsoluteValues h₂₃))

theorem equivalentAbsoluteValues_iff_exists_rpow_eq
    {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v w ↔ ∃ s : ℝ, 0 < s ∧ (v · ^ s) = w := by
  exact
    (equivalentAbsoluteValues_iff_isEquiv v w).trans
      (AbsoluteValue.isEquiv_iff_exists_rpow_eq (v := v) (w := w))

theorem equivalentAbsoluteValues_iff_lt_one
    {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v w ↔ ∀ x : K, v x < 1 ↔ w x < 1 := by
  exact
    (equivalentAbsoluteValues_iff_isEquiv v w).trans
      (AbsoluteValue.isEquiv_iff_lt_one_iff (v := v) (w := w))

theorem absoluteValueApproximation_exists_separating_element
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    (hnontrivial : ∀ i, ¬ TrivialAbsoluteValue (v i))
    (hinequiv : Pairwise fun i j => ¬ EquivalentAbsoluteValues (v i) (v j)) :
    ∀ i, ∃ z : K, 1 < v i z ∧ ∀ j, j ≠ i → v j z < 1 := by
  apply AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
  · intro i
    exact (not_trivialAbsoluteValue_iff_isNontrivial (v i)).mp (hnontrivial i)
  · intro i j hij hIsEquiv
    exact
      (hinequiv hij)
        ((equivalentAbsoluteValues_iff_isEquiv (v i) (v j)).mpr hIsEquiv)

theorem absoluteValueApproximation_exists_bump_element
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ) {i : ι} {z : K}
    (hlarge : 1 < v i z)
    (hsmall : ∀ j, j ≠ i → v j z < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : K, v i (e - 1) < ε ∧ ∀ j, j ≠ i → v j e < ε := by
  classical
  let a : K := z⁻¹
  have hz_ne_zero : z ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hlarge
    norm_num at hlarge
  have hi_a_lt_one : v i a < 1 := by
    dsimp [a]
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hlarge
  have hi_tendsto_element :
      Tendsto
        (fun n : ℕ => ((WithAbs.equiv (v i)).symm (1 / (1 + a ^ n)) :
          WithAbs (v i)))
        atTop (𝓝 1) :=
    WithAbs.tendsto_one_div_one_add_pow_nhds_one (v := v i) hi_a_lt_one
  have hi_tendsto :
      Tendsto (fun n : ℕ => v i (1 / (1 + a ^ n) - 1)) atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hi_tendsto_element
    simpa [WithAbs.norm_eq_apply_ofAbs] using hnorm
  have hi_eventually :
      ∀ᶠ n : ℕ in atTop, v i (1 / (1 + a ^ n) - 1) < ε :=
    hi_tendsto.eventually (Iio_mem_nhds hε)
  have hothers_eventually :
      ∀ᶠ n : ℕ in atTop, ∀ j, j ≠ i → v j (1 / (1 + a ^ n)) < ε := by
    rw [Filter.eventually_all]
    intro j
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ hj => (hj hji).elim
    · have hj_a_gt_one : 1 < v j a := by
        dsimp [a]
        rw [map_inv₀]
        exact (one_lt_inv₀ ((v j).pos hz_ne_zero)).mpr (hsmall j hji)
      exact
        ((AbsoluteValue.tendsto_div_one_add_pow_nhds_zero
          (v := v j) hj_a_gt_one).eventually (Iio_mem_nhds hε)).mono
          fun _ hlt _ => hlt
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (hi_eventually.and hothers_eventually)
  refine ⟨1 / (1 + a ^ N), ?_, ?_⟩
  · exact (hN N le_rfl).1
  · intro j hji
    exact (hN N le_rfl).2 j hji

theorem absoluteValueApproximation_exists_bump_family
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    (hnontrivial : ∀ i, ¬ TrivialAbsoluteValue (v i))
    (hinequiv : Pairwise fun i j => ¬ EquivalentAbsoluteValues (v i) (v j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ι → K,
      ∀ i, v i (e i - 1) < ε ∧ ∀ j, j ≠ i → v j (e i) < ε := by
  classical
  have hsep :=
    absoluteValueApproximation_exists_separating_element
      (v := v) hnontrivial hinequiv
  choose z hz using hsep
  have hbump :
      ∀ i, ∃ e : K,
        v i (e - 1) < ε ∧ ∀ j, j ≠ i → v j e < ε := by
    intro i
    exact absoluteValueApproximation_exists_bump_element
      (v := v) (i := i) (z := z i) (hz i).1 (hz i).2 hε
  choose e he using hbump
  exact ⟨e, he⟩

theorem absoluteValueApproximation_sum_sub
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a e : ι → K) (i : ι) :
    (∑ j, a j * e j) - a i =
      ∑ j, if j = i then a j * (e j - 1) else a j * e j := by
  classical
  have hsingle : (∑ j : ι, if j = i then a j else 0) = a i :=
    Fintype.sum_ite_eq' i a
  calc
    (∑ j, a j * e j) - a i
        = (∑ j, a j * e j) - ∑ j, (if j = i then a j else 0) := by
            rw [hsingle]
    _ = ∑ j, (a j * e j - if j = i then a j else 0) := by
            rw [Finset.sum_sub_distrib]
    _ = ∑ j, if j = i then a j * (e j - 1) else a j * e j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            by_cases hji : j = i
            · simp [hji, mul_sub]
            · simp [hji]

theorem absoluteValueApproximation_from_weighted_bump_family
    {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → AbsoluteValue K ℝ) (a e : ι → K) {ε δ : ℝ}
    (hεδ : (Fintype.card ι : ℝ) * δ < ε)
    (hdiag : ∀ i, v i (a i) * v i (e i - 1) < δ)
    (hoff : ∀ i j, j ≠ i → v i (a j) * v i (e j) < δ) :
    ∃ x : K, ∀ i, v i (x - a i) < ε := by
  classical
  let x : K := ∑ j, a j * e j
  refine ⟨x, ?_⟩
  intro i
  have hsum_le :
      v i (∑ j, if j = i then a j * (e j - 1) else a j * e j) ≤
        ∑ j, v i (if j = i then a j * (e j - 1) else a j * e j) := by
    simpa using
      absoluteValue_finset_sum_le (v i) Finset.univ
        (fun j => if j = i then a j * (e j - 1) else a j * e j)
  have hterms_le :
      (∑ j, v i (if j = i then a j * (e j - 1) else a j * e j)) ≤
        ∑ _j : ι, δ := by
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, (v i).map_mul]
      exact le_of_lt (hdiag i)
    · rw [ite_eq_right hji, (v i).map_mul]
      exact le_of_lt (hoff i j hji)
  have hsum_bound :
      (∑ j, v i (if j = i then a j * (e j - 1) else a j * e j)) < ε := by
    calc
      (∑ j, v i (if j = i then a j * (e j - 1) else a j * e j))
          ≤ ∑ _j : ι, δ := hterms_le
      _ = (Fintype.card ι : ℝ) * δ := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ < ε := hεδ
  calc
    v i (x - a i)
        = v i ((∑ j, a j * e j) - a i) := by rfl
    _ = v i (∑ j, if j = i then a j * (e j - 1) else a j * e j) := by
            rw [absoluteValueApproximation_sum_sub a e i]
    _ ≤ ∑ j, v i (if j = i then a j * (e j - 1) else a j * e j) := hsum_le
    _ < ε := hsum_bound

theorem absoluteValueApproximation_exists_coefficient_precision
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ) (a : ι → K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, v i (a j) * η < δ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let C : ℝ := ∑ i : ι, ∑ j : ι, v i (a j)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => (v i).nonneg (a j)
  let η : ℝ := δ / (C + 1)
  have hC_add_pos : 0 < C + 1 := by linarith
  have hη_pos : 0 < η := by
    dsimp [η]
    exact div_pos hδ hC_add_pos
  have hC_mul_eta_lt : C * η < δ := by
    have hC_div_lt_one : C / (C + 1) < 1 := by
      exact (div_lt_one hC_add_pos).mpr (by linarith)
    calc
      C * η = δ * (C / (C + 1)) := by
        dsimp [η]
        ring
      _ < δ * 1 := mul_lt_mul_of_pos_left hC_div_lt_one hδ
      _ = δ := by ring
  refine ⟨η, hη_pos, ?_⟩
  intro i j
  have hcoeff_le_inner : v i (a j) ≤ ∑ k : ι, v i (a k) :=
    Finset.single_le_sum
      (fun k _ => (v i).nonneg (a k)) (Finset.mem_univ j)
  have hinner_nonneg :
      ∀ k : ι, 0 ≤ ∑ l : ι, v k (a l) := by
    intro k
    exact Finset.sum_nonneg fun l _ => (v k).nonneg (a l)
  have hinner_le_C : (∑ l : ι, v i (a l)) ≤ C := by
    dsimp [C]
    exact Finset.single_le_sum
      (fun k _ => hinner_nonneg k) (Finset.mem_univ i)
  have hcoeff_le_C : v i (a j) ≤ C :=
    hcoeff_le_inner.trans hinner_le_C
  exact
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hcoeff_le_C (le_of_lt hη_pos))
      hC_mul_eta_lt

theorem absoluteValueApproximation
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    (hnontrivial : ∀ i, ¬ TrivialAbsoluteValue (v i))
    (hinequiv : Pairwise fun i j => ¬ EquivalentAbsoluteValues (v i) (v j))
    (a : ι → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, ∀ i, v i (x - a i) < ε := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let δ : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
  have hcard_add_pos : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact div_pos hε hcard_add_pos
  have hεδ : (Fintype.card ι : ℝ) * δ < ε := by
    have hcard_div_lt_one :
        (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) < 1 := by
      exact (div_lt_one hcard_add_pos).mpr (by linarith)
    calc
      (Fintype.card ι : ℝ) * δ =
          ε * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by
        dsimp [δ]
        ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hcard_div_lt_one hε
      _ = ε := by ring
  obtain ⟨η, hη_pos, hη⟩ :=
    absoluteValueApproximation_exists_coefficient_precision (v := v) (a := a) hδ_pos
  obtain ⟨e, he⟩ :=
    absoluteValueApproximation_exists_bump_family
      (v := v) hnontrivial hinequiv (ε := η) hη_pos
  exact
    absoluteValueApproximation_from_weighted_bump_family
      (v := v) (a := a) (e := e) hεδ
      (fun i => by
        have hmul_le :
            v i (a i) * v i (e i - 1) ≤ v i (a i) * η :=
          mul_le_mul_of_nonneg_left (le_of_lt (he i).1) ((v i).nonneg (a i))
        exact lt_of_le_of_lt hmul_le (hη i i))
      (fun i j hji => by
        have hsmall : v i (e j) < η := (he j).2 i (Ne.symm hji)
        have hmul_le :
            v i (a j) * v i (e j) ≤ v i (a j) * η :=
          mul_le_mul_of_nonneg_left (le_of_lt hsmall) ((v i).nonneg (a j))
        exact lt_of_le_of_lt hmul_le (hη i j))

def NonarchimedeanAbsoluteValue {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C

def ArchimedeanAbsoluteValue {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) : Prop :=
  ¬ NonarchimedeanAbsoluteValue v

def StrongTriangle {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ x y : K, v (x + y) ≤ max (v x) (v y)

theorem nonarchimedean_iff_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    NonarchimedeanAbsoluteValue v ↔ ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C :=
  Iff.rfl

theorem archimedean_iff_not_nonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    ArchimedeanAbsoluteValue v ↔ ¬ NonarchimedeanAbsoluteValue v :=
  Iff.rfl

theorem strong_triangle_iff_isNonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    StrongTriangle v ↔ IsNonarchimedean (v : K → ℝ) :=
  Iff.rfl

theorem nat_le_one_of_strong_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hstrong : StrongTriangle v) (n : ℕ) :
    v (n : K) ≤ 1 := by
  exact ((strong_triangle_iff_isNonarchimedean v).mp hstrong).apply_natCast_le_one
    (by rw [v.map_zero, v.map_one]; exact zero_le_one) v.map_one

theorem nonarchimedean_of_strong_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hstrong : StrongTriangle v) :
    NonarchimedeanAbsoluteValue v :=
  ⟨1, nat_le_one_of_strong_triangle v hstrong⟩

theorem nat_bound_ge_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) :
    1 ≤ C :=
  AbsoluteValue.nat_bound_ge_one v hC

theorem add_pow_le_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K) (n : ℕ) :
    v ((x + y) ^ n) ≤
      ((n + 1 : ℕ) : ℝ) * C * (max (v x) (v y)) ^ n :=
  AbsoluteValue.add_pow_le_of_bounded_nat v hC x y n

theorem tendsto_linear_bound_rpow_inv
    {C : ℝ} (hC : 0 < C) :
    Tendsto
      (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)))
      atTop (𝓝 1) :=
  AbsoluteValue.tendsto_linear_bound_rpow_inv hC

theorem add_le_root_bound_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K)
    {n : ℕ} (hn : n ≠ 0) :
    v (x + y) ≤
      ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) *
        max (v x) (v y) :=
  AbsoluteValue.add_le_root_bound_of_bounded_nat v hC x y hn

theorem strong_triangle_of_nonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : NonarchimedeanAbsoluteValue v) :
    StrongTriangle v :=
  (AbsoluteValue.isNonarchimedean_iff_bounded_nat v).mpr hnonarch

theorem nonarchimedean_iff_strong_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    NonarchimedeanAbsoluteValue v ↔ StrongTriangle v :=
  ⟨strong_triangle_of_nonarchimedean v,
    nonarchimedean_of_strong_triangle v⟩

theorem strong_triangle_eq_max_of_ne
    {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hstrong : StrongTriangle v)
    {x y : K} (hxy : v x ≠ v y) :
    v (x + y) = max (v x) (v y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hy_le : v y ≤ v (x + y) := by
      have hbase : v y ≤ max (v (x + y)) (v x) := by
        calc
          v y = v ((x + y) + -x) := by ring_nf
          _ ≤ max (v (x + y)) (v (-x)) := hstrong (x + y) (-x)
          _ = max (v (x + y)) (v x) := by rw [AbsoluteValue.map_neg]
      by_contra hnot
      exact (not_lt_of_ge hbase) (max_lt (lt_of_not_ge hnot) hlt)
    apply le_antisymm
    · simpa [max_eq_right (le_of_lt hlt)] using hstrong x y
    · simpa [max_eq_right (le_of_lt hlt)] using hy_le
  · have hx_le : v x ≤ v (x + y) := by
      have hbase : v x ≤ max (v (x + y)) (v y) := by
        calc
          v x = v ((x + y) + -y) := by ring_nf
          _ ≤ max (v (x + y)) (v (-y)) := hstrong (x + y) (-y)
          _ = max (v (x + y)) (v y) := by rw [AbsoluteValue.map_neg]
      by_contra hnot
      exact (not_lt_of_ge hbase) (max_lt (lt_of_not_ge hnot) hgt)
    apply le_antisymm
    · simpa [max_eq_left (le_of_lt hgt)] using hstrong x y
    · simpa [max_eq_left (le_of_lt hgt)] using hx_le

theorem rat_equivalent_real_or_padic
    (v : AbsoluteValue ℚ ℝ) (hnontrivial : ¬ TrivialAbsoluteValue v) :
    EquivalentAbsoluteValues v Rat.AbsoluteValue.real ∨
      ∃! p : ℕ, ∃ (_ : Fact p.Prime),
        EquivalentAbsoluteValues v (Rat.AbsoluteValue.padic p) := by
  have hv : v.IsNontrivial :=
    (not_trivialAbsoluteValue_iff_isNontrivial v).mp hnontrivial
  rcases Rat.AbsoluteValue.equiv_real_or_padic v hv with hreal | hpadic
  · exact .inl (equivalentAbsoluteValues_of_isEquiv hreal)
  · refine .inr ?_
    rcases hpadic with ⟨p, hp, hpuniq⟩
    refine ⟨p, ?_, ?_⟩
    · rcases hp with ⟨hpPrime, hpEquiv⟩
      exact
        ⟨hpPrime,
          equivalentAbsoluteValues_of_isEquiv hpEquiv⟩
    · intro q hq
      rcases hq with ⟨hqPrime, hqEquiv⟩
      exact
        hpuniq q
          ⟨hqPrime,
            isEquiv_of_equivalentAbsoluteValues hqEquiv⟩

end Valuations
end LubinTate

end

end Src_DotTwoTamePort072
