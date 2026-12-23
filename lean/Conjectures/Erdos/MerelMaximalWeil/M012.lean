import Mathlib
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Nontriviality
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

section Src_DotTwoAffineGenericLocalizationDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

universe u

namespace DotTwoMerel.AffineGenericLocalization

section GenericFibreOfBase

variable (R : Type u) [CommRing R]
  (K : Type u) [Field K] [Algebra R K]
  (R' : Type u) [CommRing R'] [Algebra R R']
  (L : Type u) [Field L] [Algebra R' L] [Algebra K L] [Algebra R L]
  [IsScalarTower R R' L] [IsScalarTower R K L]


noncomputable def β : (R' ⊗[R] K) →ₐ[R] L :=
  Algebra.TensorProduct.lift ((Algebra.ofId R' L).restrictScalars R) ((Algebra.ofId K
    L).restrictScalars R)
    (fun _ _ => Commute.all _ _)

theorem β_tmul (r' : R') (k : K) : β R K R' L (r' ⊗ₜ k) = algebraMap R' L r' * algebraMap K L k :=
  Algebra.TensorProduct.lift_tmul _ _ _ r' k

theorem β_comp_includeLeft :
    (β R K R' L).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom = algebraMap R' L := by
  ext r'
  change β R K R' L (r' ⊗ₜ 1) = _
  rw [β_tmul, map_one, mul_one]

theorem β_comp_includeRight :
    (β R K R' L).toRingHom.comp
      ((Algebra.TensorProduct.includeRight : K →ₐ[R] (R' ⊗[R] K)) : K →+* (R' ⊗[R] K)) = algebraMap K L := by
  ext k
  change β R K R' L (1 ⊗ₜ k) = _
  rw [β_tmul, map_one, one_mul]

variable [IsDomain R] [IsFractionRing R K]

theorem isUnit_includeLeft (m : Algebra.algebraMapSubmonoid R' R⁰) :
    IsUnit (Algebra.TensorProduct.includeLeftRingHom (R := R) (B := K) (m : R')) := by
  obtain ⟨_, ⟨r, hr, rfl⟩⟩ := m
  change IsUnit ((algebraMap R R' r) ⊗ₜ[R] (1 : K))
  have h : (algebraMap R R' r) ⊗ₜ[R] (1 : K) = (1 : R') ⊗ₜ[R] (algebraMap R K r) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  rw [h]
  have hu : IsUnit (algebraMap R K r) := by
    refine isUnit_iff_ne_zero.mpr ?_
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr
  exact hu.map (Algebra.TensorProduct.includeRight : K →ₐ[R] (R' ⊗[R] K))

variable [IsLocalization (Algebra.algebraMapSubmonoid R' R⁰) L]

noncomputable def α : L →+* (R' ⊗[R] K) :=
  IsLocalization.lift (M := Algebra.algebraMapSubmonoid R' R⁰)
    (g := (Algebra.TensorProduct.includeLeftRingHom : R' →+* (R' ⊗[R] K))) (isUnit_includeLeft R K R')

omit [Algebra K L] [Algebra R L] [IsScalarTower R R' L] [IsScalarTower R K L] in
theorem α_algebraMap (r' : R') : α R K R' L (algebraMap R' L r') = r' ⊗ₜ 1 :=
  IsLocalization.lift_eq _ r'

theorem β_comp_α : (β R K R' L).toRingHom.comp (α R K R' L) = RingHom.id L := by
  apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid R' R⁰)
  ext r'
  simp only [RingHom.comp_apply, RingHom.id_apply]
  rw [α_algebraMap]
  change β R K R' L (r' ⊗ₜ 1) = _
  rw [β_tmul, map_one, mul_one]

theorem α_comp_algebraMap :
    (α R K R' L).comp (algebraMap K L) =
      ((Algebra.TensorProduct.includeRight : K →ₐ[R] (R' ⊗[R] K)) : K →+* (R' ⊗[R] K)) := by
  apply IsLocalization.ringHom_ext R⁰ (S := K)
  ext r
  simp only [RingHom.comp_apply]
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R R' L, α_algebraMap]
  change (algebraMap R R' r) ⊗ₜ[R] (1 : K) = (1 : R') ⊗ₜ[R] (algebraMap R K r)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

noncomputable def e : pullback (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ Spec (CommRingCat.of L) :=
  (pullbackSpecIso R R' K).hom ≫ Spec.map (CommRingCat.ofHom (α R K R' L))

noncomputable def j : Spec (CommRingCat.of L) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
  Spec.map (CommRingCat.ofHom (β R K R' L).toRingHom) ≫ (pullbackSpecIso R R' K).inv

theorem j_e : j R K R' L ≫ e R K R' L = 𝟙 _ := by
  rw [j, e, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    β_comp_α, CommRingCat.ofHom_id]
  exact Spec.map_id _

omit [IsDomain R] [IsFractionRing R K]
  [IsLocalization (Algebra.algebraMapSubmonoid R' R⁰) L] in
theorem j_fst : j R K R' L ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) = Spec.map (CommRingCat.ofHom (algebraMap R' L)) :=
    by
  rw [j, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    β_comp_includeLeft]

theorem e_snd : e R K R' L ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    by
  rw [e, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, α_comp_algebraMap,
    pullbackSpecIso_hom_snd]

end GenericFibreOfBase

end DotTwoMerel.AffineGenericLocalization

end Src_DotTwoAffineGenericLocalizationDraft

section Src_DotTwoAlgClosedValuationHenselianDraft

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs.ValuationSubring_henselianLocalRing_of_isAlgClosed
open ValuationSubring

open IsLocalRing Polynomial

namespace ValuationSubring
namespace HenselianOfAlgClosed

variable {L : Type*} [Field L] (A : ValuationSubring L)

theorem mem_of_isRoot_map {f : A[X]} (hf : f.Monic) {r : L} (hr : (f.map A.subtype).IsRoot r) :
    r ∈ A := by
  by_contra hrA
  have hr0 : r ≠ 0 := by rintro rfl; exact hrA A.zero_mem
  have hinv : r⁻¹ ∈ A := (A.mem_or_inv_mem r).resolve_left hrA
  have hinv𝔪 : (⟨r⁻¹, hinv⟩ : A) ∈ maximalIdeal A := by
    rw [mem_maximalIdeal]
    change ¬ IsUnit (⟨r⁻¹, hinv⟩ : A)
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_left_inv
    have hw' : (w : L) * r⁻¹ = 1 := by
      have := congrArg (fun x : A => (x : L)) hw
      simpa using this
    rw [mul_inv_eq_one₀ hr0] at hw'
    exact hrA (hw' ▸ w.2)
  set n := f.natDegree with hn
  have hroot : (f.map A.subtype).eval r = 0 := hr
  rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ, Monic.coeff_natDegree hf] at hroot
  simp only [map_one, one_mul] at hroot
  have key : (1 : L) = - ∑ i ∈ Finset.range n, A.subtype (f.coeff i) * (r⁻¹) ^ (n - i) := by
    have h1 : r ^ n * (r⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0, one_pow]
    have h2 : ∀ i ∈ Finset.range n, A.subtype (f.coeff i) * r ^ i * (r⁻¹) ^ n =
        A.subtype (f.coeff i) * (r⁻¹) ^ (n - i) := by
      intro i hi
      have hi' : i ≤ n := (Finset.mem_range.mp hi).le
      rw [mul_assoc]
      congr 1
      have e : (r⁻¹) ^ n = (r⁻¹) ^ i * (r⁻¹) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [e, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0, one_pow, one_mul]
    have h3 := congrArg (fun x => x * (r⁻¹) ^ n) hroot
    simp only [add_mul, zero_mul, Finset.sum_mul] at h3
    rw [h1, Finset.sum_congr rfl h2] at h3
    linear_combination h3
  set y : A := - ∑ i ∈ Finset.range n, f.coeff i * (⟨r⁻¹, hinv⟩ : A) ^ (n - i) with hy
  have hy𝔪 : y ∈ maximalIdeal A := by
    refine (Ideal.neg_mem_iff _).mpr (Ideal.sum_mem _ fun i hi => ?_)
    have hni : 0 < n - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hinv𝔪 _ hni)
  have hy1 : y = 1 := by
    apply Subtype.ext
    change A.subtype y = (1 : L)
    rw [hy, map_neg, map_sum]
    simpa only [map_mul, map_pow, ValuationSubring.subtype_apply] using key.symm
  rw [hy1] at hy𝔪
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr hy𝔪)

variable [IsAlgClosed L]

theorem exists_isRoot_and_sub_mem :
    ∀ (n : ℕ) (f : A[X]), f.Monic → f.natDegree = n →
      ∀ a₀ : A, f.eval a₀ ∈ maximalIdeal A → ∃ a : A, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal A := by
  intro n
  induction n with
  | zero =>
    intro f hf hdeg a₀ ha₀
    have hf1 : f = 1 := (Monic.natDegree_eq_zero hf).mp hdeg
    rw [hf1, eval_one] at ha₀
    exact absurd ((Ideal.eq_top_iff_one _).mpr ha₀) (maximalIdeal.isMaximal A).ne_top
  | succ n ih =>
    intro f hf hdeg a₀ ha₀
    have hdeg' : (f.map A.subtype).degree ≠ 0 := by
      rw [degree_map_eq_of_injective Subtype.val_injective,
        degree_eq_natDegree (Monic.ne_zero hf), hdeg]
      exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map A.subtype) hdeg'
    have hrA : r ∈ A := mem_of_isRoot_map A hf hr
    have hroot : f.IsRoot ⟨r, hrA⟩ := by
      have h1 : A.subtype (f.eval ⟨r, hrA⟩) = 0 := by
        rw [← eval₂_hom, ← eval_map]; exact hr
      exact (map_eq_zero_iff _ Subtype.val_injective).mp h1
    set f₁ := f /ₘ (X - C (⟨r, hrA⟩ : A)) with hf₁
    have hfac : (X - C (⟨r, hrA⟩ : A)) * f₁ = f := mul_divByMonic_eq_iff_isRoot.mpr hroot
    by_cases hcase : (⟨r, hrA⟩ : A) - a₀ ∈ maximalIdeal A
    · exact ⟨_, hroot, hcase⟩
    · have hf₁mon : f₁.Monic := Monic.of_mul_monic_left (monic_X_sub_C _) (by rw [hfac]; exact hf)
      have hf₁deg : f₁.natDegree = n := by
        have h := congrArg natDegree hfac
        rw [Monic.natDegree_mul (monic_X_sub_C _) hf₁mon, natDegree_X_sub_C, hdeg] at h
        omega
      have hf₁a₀ : f₁.eval a₀ ∈ maximalIdeal A := by
        have h := congrArg (eval a₀) hfac
        rw [eval_mul, eval_sub, eval_X, eval_C] at h
        rw [← h] at ha₀
        rcases (maximalIdeal.isMaximal A).isPrime.mem_or_mem ha₀ with h1 | h1
        · refine absurd ?_ hcase
          have h2 := (Ideal.neg_mem_iff _).mpr h1
          rwa [neg_sub] at h2
        · exact h1
      obtain ⟨a, ha, haa₀⟩ := ih f₁ hf₁mon hf₁deg a₀ hf₁a₀
      refine ⟨a, ?_, haa₀⟩
      change f.eval a = 0
      rw [← hfac, eval_mul, ha.eq_zero, mul_zero]

theorem henselianLocalRing : HenselianLocalRing A where
  toIsLocalRing := inferInstance
  is_henselian f hf a₀ h₀ _ := exists_isRoot_and_sub_mem A f.natDegree f hf rfl a₀ h₀

end ValuationSubring.HenselianOfAlgClosed

end ValuationSubring_henselianLocalRing_of_isAlgClosed
end Proofs
end Valuations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Valuations AlgebraicCurves.Valuations.Proofs AlgebraicCurves.Valuations.Proofs.ValuationSubring_henselianLocalRing_of_isAlgClosed
open IsLocalRing Polynomial
theorem ValuationSubring.henselianLocalRing_of_isAlgClosed {L : Type*} [Field L]
  [IsAlgClosed L] (A : ValuationSubring L) : HenselianLocalRing A :=
  ValuationSubring.HenselianOfAlgClosed.henselianLocalRing A
end
end ProofImplementation

end Src_DotTwoAlgClosedValuationHenselianDraft

section Src_DotTwoChevalleyPort028

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace valuationRing_stalk_of_smoothOfRelativeDimension_one

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SmoothCurveStalk

theorem valuationRing_of_surjective {A B : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing B] [IsDomain B] (f : A →+* B) (hf : Function.Surjective f) : ValuationRing B := by
  have : PreValuationRing B := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    obtain ⟨c, h | h⟩ := ValuationRing.cond a b
    · exact ⟨f c, Or.inl (by rw [← map_mul, h])⟩
    · exact ⟨f c, Or.inr (by rw [← map_mul, h])⟩⟩
  exact ⟨⟩

theorem valuationRing_localization_atPrime {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [IsDomain B] [IsNoetherianRing B] [Algebra.EssFiniteType R B]
    (q : Ideal B) [q.IsPrime] [Algebra.IsUnramifiedAt R q] (hp : (q.under R).IsPrincipal) :
    ValuationRing (Localization.AtPrime q) := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  have hmap := ((Algebra.isUnramifiedAt_iff_map_eq R (q.under R) q).mp inferInstance).2
  have hprinc : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).IsPrincipal := by
    rw [← hmap]
    obtain ⟨π, hπ⟩ := hp
    refine ⟨⟨algebraMap R _ π, ?_⟩⟩
    rw [hπ, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton,
      Ideal.submodule_span_eq]
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (Localization.AtPrime q)).out 5 2).mp hprinc

theorem isPrincipalIdealRing_mvPolynomial_fin_one (K : Type*) [Field K] :
    IsPrincipalIdealRing (MvPolynomial (Fin 1) K) :=
  let e : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  IsPrincipalIdealRing.of_surjective e.symm.toRingEquiv.toRingHom e.symm.surjective

end SmoothCurveStalk

end
end valuationRing_stalk_of_smoothOfRelativeDimension_one
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.valuationRing_stalk_of_smoothOfRelativeDimension_one
universe u
open CategoryTheory AlgebraicGeometry
open SmoothCurveStalk in
theorem AlgebraicGeometry.valuationRing_stalk_of_smoothOfRelativeDimension_one
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c] (x : C) :
    ValuationRing (C.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hxV, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := c) x
  have hU' : U = ⊤ := top_unique fun y _ => by
    have : Subsingleton ↥(Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    rw [Subsingleton.elim y (c x)]
    exact e hxV
  subst hU'
  let ι : K ≃+* Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm
  have hφ : ((c.appLE ⊤ V e).hom.comp ι.toRingHom).IsStandardSmoothOfRelativeDimension 1 := by
    simpa using hstd.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv ι)
  obtain ⟨g, -, hg⟩ := hφ.exists_etale_mvPolynomial
  algebraize [g]
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : IsDomain Γ(C, V) := IsIntegral.component_integral V
  have : IsNoetherianRing Γ(C, V) :=
    Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin 1) K) Γ(C, V)
  have := isPrincipalIdealRing_mvPolynomial_fin_one K
  let q : Ideal Γ(C, V) := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have hq : ValuationRing (Localization.AtPrime q) :=
    valuationRing_localization_atPrime (R := MvPolynomial (Fin 1) K) q
      (IsPrincipalIdealRing.principal _)
  change ValuationRing (C.presheaf.stalk ((⟨x, hxV⟩ : V) : C))
  let := C.presheaf.algebra_section_stalk (⟨x, hxV⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  let eqv := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
    (C.presheaf.stalk ((⟨x, hxV⟩ : V) : C))
  exact valuationRing_of_surjective eqv.toRingEquiv.toRingHom eqv.surjective
end
end ProofImplementation

end Src_DotTwoChevalleyPort028

section Src_DotTwoChevalleyPort048

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace RingHom_finiteDimensional_adjoin_range_of_finite_of_forall_mem_range

namespace SolChiFinField

theorem isIntegral_apply
    {R S A K : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [CommRing A] [CommRing K] [Algebra A K]
    (χ' : S →+* K) (h : ∀ r : R, χ' (algebraMap R S r) ∈ (algebraMap A K).range) (s : S) :
    IsIntegral A (χ' s) := by
  classical
  nontriviality K
  obtain ⟨p, hpm, hps⟩ := Algebra.IsIntegral.isIntegral (R := R) s
  set χ : R →+* K := χ'.comp (algebraMap R S) with hχ
  have hlift : p.map χ ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨a, ha⟩ := h (p.coeff n)
    exact ⟨a, ha⟩
  obtain ⟨q, hq, -, hqm⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlift (hpm.map χ)
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.hom_eval₂,
    hps, map_zero]

end SolChiFinField

private theorem finiteDimensional_adjoin_range_of_finite_of_forall_mem_range_s6aux
    {R S E K : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [Field E] [Field K] [Algebra E K]
    (χ' : S →+* K) (h : ∀ r : R, χ' (algebraMap R S r) ∈ (algebraMap E K).range) :
    FiniteDimensional E (IntermediateField.adjoin E (Set.range χ')) := by
  classical
  obtain ⟨t, ht⟩ := Module.finite_def.mp (inferInstance : Module.Finite R S)
  have hint : ∀ x ∈ (χ' '' (t : Set S)), IsIntegral E x := by
    rintro _ ⟨s, -, rfl⟩
    exact SolChiFinField.isIntegral_apply χ' h s
  have hsub : Set.range χ' ⊆ IntermediateField.adjoin E (χ' '' (t : Set S)) := by
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ Submodule.span R (t : Set S) := by rw [ht]; exact Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def, map_mul]
      obtain ⟨a, ha⟩ := h r
      rw [← ha]
      exact mul_mem (IntermediateField.algebraMap_mem _ a) hx
  have heq : IntermediateField.adjoin E (Set.range χ')
      = IntermediateField.adjoin E (χ' '' (t : Set S)) := by
    apply le_antisymm (IntermediateField.adjoin_le_iff.mpr hsub)
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨s, -, rfl⟩; exact ⟨s, rfl⟩)
  rw [heq]
  have : Finite (χ' '' (t : Set S)) := Set.toFinite _
  exact IntermediateField.finiteDimensional_adjoin hint
end RingHom_finiteDimensional_adjoin_range_of_finite_of_forall_mem_range
end Proofs
end Algebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.Algebra AlgebraicCurves.Foundations.Algebra.Proofs AlgebraicCurves.Foundations.Algebra.Proofs.RingHom_finiteDimensional_adjoin_range_of_finite_of_forall_mem_range
theorem RingHom.finiteDimensional_adjoin_range_of_finite_of_forall_mem_range
    {R S E K : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [Field E] [Field K] [Algebra E K]
    (χ' : S →+* K) (h : ∀ r : R, χ' (algebraMap R S r) ∈ (algebraMap E K).range) :
    FiniteDimensional E (IntermediateField.adjoin E (Set.range χ')) := by
  apply AlgebraicCurves.Foundations.Algebra.Proofs.RingHom_finiteDimensional_adjoin_range_of_finite_of_forall_mem_range.finiteDimensional_adjoin_range_of_finite_of_forall_mem_range_s6aux (R := R) (S := S) (E := E) (K := K) (χ' := χ') (h := h) <;> assumption
end
end ProofImplementation

end Src_DotTwoChevalleyPort048

section Src_DotTwoImageNYLL08

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace P2mReducedInduced

open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

theorem isRadical_vanishingIdeal_ideal (Z : Closeds X) (U : X.affineOpens) :
    ((vanishingIdeal Z).ideal U).IsRadical := by
  rw [vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem isReduced_subscheme_vanishingIdeal (Z : Closeds X) :
    IsReduced (vanishingIdeal Z).subscheme := by
  let I := vanishingIdeal Z
  have h : ∀ U : X.affineOpens, IsReduced (I.subschemeCover.openCover.X U) := by
    intro U
    have : IsReduced (Γ(X, U) ⧸ I.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_vanishingIdeal_ideal Z U)
    change IsReduced (Spec (.of (Γ(X, U) ⧸ I.ideal U)))
    infer_instance
  exact (IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr h

theorem range_subschemeι_vanishingIdeal (Z : Closeds X) :
    Set.range (vanishingIdeal Z).subschemeι = (Z : Set X) := by
  rw [range_subschemeι]
  rfl

theorem basicOpen_inter_eq_empty_of_mem_vanishingIdeal (Z : Closeds X) (U : X.affineOpens)
    {s : Γ(X, U)} (hs : s ∈ (vanishingIdeal Z).ideal U) :
    (X.basicOpen s : Set X) ∩ Z = ∅ := by
  rw [vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal] at hs
  ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz hzZ
  have hzU : z ∈ (U : Set X) := X.basicOpen_le s hz
  rw [← U.2.range_fromSpec] at hzU
  obtain ⟨p, rfl⟩ := hzU
  have hp : s ∈ p.asIdeal := hs p hzZ
  have hp' : p ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen s := hz
  rw [U.2.fromSpec_preimage_basicOpen] at hp'
  exact absurd hp ((PrimeSpectrum.mem_basicOpen _ _).mp hp')

theorem vanishingIdeal_le_ker {T : Scheme.{u}} [IsReduced T] (Z : Closeds X) (f : T ⟶ X)
    (hf : Set.range f ⊆ Z) : vanishingIdeal Z ≤ f.ker := by
  rw [Scheme.Hom.ker, le_ofIdeals_iff]
  intro U s hs
  rw [RingHom.mem_ker]
  have hb : T.basicOpen ((f.app U).hom s) = ⊥ := by
    rw [← Scheme.preimage_basicOpen]
    ext t
    simp only [Scheme.Hom.coe_preimage, Set.mem_preimage, SetLike.mem_coe, Opens.coe_bot,
      Set.mem_empty_iff_false, iff_false]
    intro ht
    have hmem : f t ∈ (X.basicOpen s : Set X) ∩ Z := ⟨ht, hf ⟨t, rfl⟩⟩
    rw [basicOpen_inter_eq_empty_of_mem_vanishingIdeal Z U hs] at hmem
    exact hmem
  exact (basicOpen_eq_bot_iff _).mp hb

theorem exists_lift_subschemeι_vanishingIdeal {T : Scheme.{u}} [IsReduced T] (Z : Closeds X)
    (f : T ⟶ X) (hf : Set.range f ⊆ Z) :
    ∃! g : T ⟶ (vanishingIdeal Z).subscheme, g ≫ (vanishingIdeal Z).subschemeι = f := by
  refine ⟨IsClosedImmersion.lift (vanishingIdeal Z).subschemeι f ?_,
    IsClosedImmersion.lift_fac _ _ _, ?_⟩
  · rw [ker_subschemeι]
    exact vanishingIdeal_le_ker Z f hf
  · intro g hg
    rw [← cancel_mono (vanishingIdeal Z).subschemeι, hg, IsClosedImmersion.lift_fac]

end P2mReducedInduced

end Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u
open P2mReducedInduced AlgebraicGeometry.Scheme.IdealSheafData in
theorem
  AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker {X :
  Scheme.{u}} (Z : TopologicalSpace.Closeds X) :
    IsReduced (vanishingIdeal Z).subscheme ∧
      ∀ {T : Scheme.{u}} [IsReduced T] (f : T ⟶ X), Set.range f ⊆ Z →
        vanishingIdeal Z ≤ f.ker :=
  ⟨isReduced_subscheme_vanishingIdeal Z, fun f hf => vanishingIdeal_le_ker Z f hf⟩
end
end ProofImplementation

end Src_DotTwoImageNYLL08

section Src_DotTwoMatchedRationalInertiaGLDraft

open scoped TensorProduct

namespace DotTwoMerel

noncomputable section

variable {R K M G : Type*} [CommRing R] [Field K] [Algebra R K]
variable [AddCommGroup M] [Module R M] [Group G]

def rationalInertiaGL (ρ : G →* Module.End R M) :
    G →* (K ⊗[R] M ≃ₗ[K] K ⊗[R] M) :=
  let ρQ := (Module.End.baseChangeHom R K M).toMonoidHom.comp ρ
  (LinearMap.GeneralLinearGroup.generalLinearEquiv K (K ⊗[R] M)).toMonoidHom.comp
    ρQ.toHomUnits

theorem rationalInertiaGL_toLinearMap (ρ : G →* Module.End R M) (F : G) :
    (rationalInertiaGL (K := K) ρ F).toLinearMap = (ρ F).baseChange K :=
  rfl

theorem rationalInertiaGL_symm_toLinearMap (ρ : G →* Module.End R M) (F : G) :
    (rationalInertiaGL (K := K) ρ F).symm.toLinearMap = (ρ F⁻¹).baseChange K := by
  change ((rationalInertiaGL (K := K) ρ F)⁻¹).toLinearMap = _
  rw [← map_inv]
  exact rationalInertiaGL_toLinearMap ρ F⁻¹

theorem rationalInertiaGL_ker_stable
    (ρ : G →* Module.End R M) (s F : G) (P : G → Prop)
    (hP : ∀ u g : G, P g → P (u⁻¹ * g * u))
    (hcommon : ∀ x : K ⊗[R] M, x ∈ ((ρ s - 1).baseChange K).ker ↔
      ∀ g : G, P g → (ρ g).baseChange K x = x) :
    let U := (ρ s - 1).baseChange K
    let e := rationalInertiaGL (K := K) ρ F
    U.ker ≤ U.ker.comap e.toLinearMap ∧ U.ker ≤ U.ker.comap e.symm.toLinearMap := by
  intro U e
  let ρQ := (Module.End.baseChangeHom R K M).toMonoidHom.comp ρ
  have hStable (u : G) : U.ker ≤ U.ker.comap (ρQ u) := by
    intro x hx
    change ρQ u x ∈ U.ker
    apply (hcommon _).2
    intro g hg
    let δ := u⁻¹ * g * u
    have hδ := (hcommon x).1 hx δ (hP u g hg)
    have hgu : g * u = u * δ := by simp [δ, ← mul_assoc]
    change ρQ g (ρQ u x) = ρQ u x
    calc
      _ = ρQ (g * u) x := (DFunLike.congr_fun (map_mul ρQ g u) x).symm
      _ = ρQ (u * δ) x := congrArg (fun a => ρQ a x) hgu
      _ = ρQ u (ρQ δ x) := DFunLike.congr_fun (map_mul ρQ u δ) x
      _ = _ := congrArg (ρQ u) hδ
  refine ⟨?_, ?_⟩
  · rw [rationalInertiaGL_toLinearMap]
    exact hStable F
  · rw [rationalInertiaGL_symm_toLinearMap]
    exact hStable F⁻¹

theorem rationalInertiaGL_conj_sub_one
    (ρ : G →* Module.End R M) (s F : G) (q : ℕ)
    (h : ρ (F * s * F⁻¹) = (ρ s) ^ q) :
    let U := (ρ s - 1).baseChange K
    let e := rationalInertiaGL (K := K) ρ F
    e.toLinearMap * U * e.symm.toLinearMap = (1 + U) ^ q - 1 := by
  intro U e
  let Φ := Module.End.baseChangeHom R K M
  let ρQ := Φ.toMonoidHom.comp ρ
  have hU : U = ρQ s - 1 := by
    change (ρ s - 1).baseChange K = (ρ s).baseChange K - 1
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_one]
  have eF : e.toLinearMap = ρQ F := rfl
  have eInv : e.symm.toLinearMap = ρQ F⁻¹ := rationalInertiaGL_symm_toLinearMap ρ F
  have hQ : ρQ F * ρQ s * ρQ F⁻¹ = (ρQ s) ^ q := by
    have h' : ρQ (F * s * F⁻¹) = (ρQ s) ^ q := by
      change Φ (ρ (F * s * F⁻¹)) = (Φ (ρ s)) ^ q
      rw [h, map_pow]
    simpa only [map_mul] using h'
  have hInv : ρQ F * ρQ F⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hsu : 1 + U = ρQ s := by rw [hU]; abel
  rw [eF, eInv, hsu, hU]
  calc
    ρQ F * (ρQ s - 1) * ρQ F⁻¹ = (ρQ F * ρQ s - ρQ F * 1) * ρQ F⁻¹ :=
      congrArg (fun t : Module.End K (K ⊗[R] M) => t * ρQ F⁻¹) (mul_sub (ρQ F) (ρQ s) 1)
    _ = (ρQ F * ρQ s) * ρQ F⁻¹ - (ρQ F * 1) * ρQ F⁻¹ := by
      apply LinearMap.ext
      intro x
      rfl
    _ = (ρQ s) ^ q - 1 := congrArg₂ (· - ·) hQ
      ((congrArg (fun t : Module.End K (K ⊗[R] M) => t * ρQ F⁻¹) (mul_one (ρQ F))).trans hInv)

end

end DotTwoMerel

end Src_DotTwoMatchedRationalInertiaGLDraft

section Src_DotTwoNYLL01

universe u

namespace AlgebraicGeometry.SmoothDimensionCharts

open AlgebraicGeometry CategoryTheory RingHom

section Localization

variable {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}

theorem appLE_basicOpen_basicOpen
    (hPa : StableUnderCompositionWithLocalizationAwayTarget P) (hPl : LocalizationAwayPreserves P)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.affineOpens) (V : X.affineOpens)
    (e : V.1 ≤ f ⁻¹ᵁ U.1) (h : P (f.appLE U V e).hom)
    (r : Γ(Y, U)) (s : Γ(X, X.basicOpen (f.appLE U V e r)))
    (e' : X.basicOpen s ≤ f ⁻¹ᵁ Y.basicOpen r) :
    P (f.appLE (Y.basicOpen r) (X.basicOpen s) e').hom := by
  have ha : IsAffineOpen (X.basicOpen (f.appLE U V e r)) := V.2.basicOpen _
  have := V.2.isLocalization_basicOpen (f.appLE U V e r)
  have := U.2.isLocalization_basicOpen r
  have := ha.isLocalization_basicOpen s
  have hle : X.basicOpen (f.appLE U V e r) ≤ f ⁻¹ᵁ Y.basicOpen r := by
    rw [Scheme.basicOpen_appLE]
    exact inf_le_right
  have heq : f.appLE (Y.basicOpen r) (X.basicOpen s) e' =
      f.appLE (Y.basicOpen r) (X.basicOpen (f.appLE U V e r)) hle ≫
        CommRingCat.ofHom (algebraMap _ _) :=
    (f.appLE_map hle (homOfLE (X.basicOpen_le s)).op).symm
  rw [heq]
  apply hPa _ s _
  rw [U.2.appLE_eq_away_map f V.2]
  exact hPl _ _ _ _ h

end Localization

theorem eq_of_isStandardSmoothOfRelativeDimension_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    {n n' : ℕ}
    (U : Y.affineOpens) (V : X.affineOpens) (hx : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U.1)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n)
    (U' : Y.affineOpens) (V' : X.affineOpens) (hx' : x ∈ V'.1) (e' : V'.1 ≤ f ⁻¹ᵁ U'.1)
    (h' : (f.appLE U' V' e').hom.IsStandardSmoothOfRelativeDimension n') : n = n' := by
  have hPa : ∀ m : ℕ, StableUnderCompositionWithLocalizationAwayTarget
      (IsStandardSmoothOfRelativeDimension m) :=
    fun m => (isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway m).2
  have hPl : ∀ m : ℕ, LocalizationAwayPreserves (IsStandardSmoothOfRelativeDimension m) :=
    fun m => (isStandardSmoothOfRelativeDimension_localizationPreserves m).away
  obtain ⟨r, s, hxs, ers, hA⟩ := exists_basicOpen_le_appLE_of_appLE_of_isAffine (hPa n) (hPl n)
    x U' U V' V hx' hx e h (e' hx')
  let Br : Y.affineOpens := ⟨Y.basicOpen r, U'.2.basicOpen r⟩
  let Bs : X.affineOpens := ⟨X.basicOpen s, V'.2.basicOpen s⟩
  have hfx : f x ∈ Br.1 := ers hxs
  obtain ⟨r₂, s₂, hxs₂, ers₂, hB⟩ := exists_basicOpen_le_appLE_of_appLE_of_isAffine (hPa n')
    (hPl n') x Br U' Bs V' hxs hx' e' h' hfx
  let B' : X.Opens := X.basicOpen (f.appLE Br.1 Bs.1 ers r₂)
  have hle : X.basicOpen s₂ ≤ B' := by
    change X.basicOpen s₂ ≤ X.basicOpen (f.appLE Br.1 Bs.1 ers r₂)
    rw [Scheme.basicOpen_appLE]
    exact le_inf (X.basicOpen_le s₂) ers₂
  have hB'le : B' ≤ X.basicOpen s := X.basicOpen_le _
  let s₂' : Γ(X, B') := X.presheaf.map (homOfLE hB'le).op s₂
  have hBs₂ : X.basicOpen s₂' = X.basicOpen s₂ := by
    rw [Scheme.basicOpen_res]
    exact inf_eq_right.mpr hle
  have ers₂' : X.basicOpen s₂' ≤ f ⁻¹ᵁ Y.basicOpen r₂ := hBs₂ ▸ ers₂
  have hC : (f.appLE (Y.basicOpen r₂) (X.basicOpen s₂')
      ers₂').hom.IsStandardSmoothOfRelativeDimension n :=
    appLE_basicOpen_basicOpen (hPa n) (hPl n) f Br Bs ers hA r₂ s₂' ers₂'
  have hC' : (f.appLE (Y.basicOpen r₂) (X.basicOpen s₂)
      ers₂).hom.IsStandardSmoothOfRelativeDimension n :=
    (f.appLE_congr ers₂' rfl hBs₂ (fun g => g.hom.IsStandardSmoothOfRelativeDimension n)).mp hC
  have : Nonempty (X.basicOpen s₂) := ⟨⟨x, hxs₂⟩⟩
  have : Nontrivial Γ(X, X.basicOpen s₂) := inferInstance
  algebraize [(f.appLE (Y.basicOpen r₂) (X.basicOpen s₂) ers₂).hom]
  have h1 : Module.rank Γ(X, X.basicOpen s₂) Ω[Γ(X, X.basicOpen s₂)⁄Γ(Y, Y.basicOpen r₂)] = n :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n
  have h2 : Module.rank Γ(X, X.basicOpen s₂) Ω[Γ(X, X.basicOpen s₂)⁄Γ(Y, Y.basicOpen r₂)] = n' :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n'
  exact_mod_cast h1.symm.trans h2

theorem exists_chart {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (n : ℕ) (U : Y.affineOpens) (V : X.affineOpens) (_ : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U.1),
      (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n := by
  obtain ⟨U, hU, V, hV, hx, e, hstd⟩ := Smooth.exists_isStandardSmooth f x
  algebraize [(f.appLE U V e).hom]
  obtain ⟨ι, σ, _, hfin, ⟨P⟩⟩ := hstd.out
  exact ⟨P.dimension, ⟨U, hU⟩, ⟨V, hV⟩, hx, e, ⟨⟨ι, σ, ‹_›, hfin, P, rfl⟩⟩⟩

end AlgebraicGeometry.SmoothDimensionCharts

end Src_DotTwoNYLL01

section Src_DotTwoNYLL02

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace NeronModelInfra

abbrev SchemeHomOver {B Y X : Scheme.{u}} (g : Y ⟶ B) (f : X ⟶ B) :=
  {φ : Y ⟶ X // φ ≫ f = g}

namespace SchemeHomOver

def castBase {B Y X : Scheme.{u}} {s s' : Y ⟶ B} {f : X ⟶ B}
    (e : s = s') (a : SchemeHomOver s f) : SchemeHomOver s' f :=
  ⟨a.1, a.2.trans e⟩

theorem castBase_coe {B Y X : Scheme.{u}} {s s' : Y ⟶ B} {f : X ⟶ B}
    (e : s = s') (a : SchemeHomOver s f) : (castBase e a).1 = a.1 := rfl

end SchemeHomOver

variable {B Y X W : Scheme.{u}}

def schemeHomOverId (f : X ⟶ B) : SchemeHomOver f f :=
  ⟨𝟙 X, Category.id_comp f⟩
@[simp]
theorem schemeHomOverId_coe (f : X ⟶ B) : (schemeHomOverId f).1 = 𝟙 X :=
  rfl

def schemeHomOverComp {g : Y ⟶ B} {f : X ⟶ B} {e : W ⟶ B}
    (φ : SchemeHomOver g f) (ψ : SchemeHomOver f e) : SchemeHomOver g e :=
  ⟨φ.1 ≫ ψ.1, by rw [Category.assoc, ψ.2, φ.2]⟩
@[simp]
theorem schemeHomOverComp_coe {g : Y ⟶ B} {f : X ⟶ B} {e : W ⟶ B}
    (φ : SchemeHomOver g f) (ψ : SchemeHomOver f e) :
    (schemeHomOverComp φ ψ).1 = φ.1 ≫ ψ.1 :=
  rfl

def mapPt {T A A' : Scheme.{u}} {t : T ⟶ B} {f : A ⟶ B} {f' : A' ⟶ B}
    (φ : A ⟶ A') (hφ : φ ≫ f' = f) (P : SchemeHomOver t f) : SchemeHomOver t f' :=
  ⟨P.1 ≫ φ, by rw [Category.assoc, hφ]; exact P.2⟩
@[simp]
theorem mapPt_coe {T A A' : Scheme.{u}} {t : T ⟶ B} {f : A ⟶ B} {f' : A' ⟶ B}
    (φ : A ⟶ A') (hφ : φ ≫ f' = f) (P : SchemeHomOver t f) :
    (mapPt φ hφ P).1 = P.1 ≫ φ :=
  rfl

theorem schemeHomOverComp_assoc {V : Scheme.{u}} {g : Y ⟶ B} {f : X ⟶ B} {e : W ⟶ B}
    {d : V ⟶ B} (φ : SchemeHomOver g f) (ψ : SchemeHomOver f e) (χ : SchemeHomOver e d) :
    schemeHomOverComp (schemeHomOverComp φ ψ) χ =
      schemeHomOverComp φ (schemeHomOverComp ψ χ) := by
  apply Subtype.ext
  exact Category.assoc φ.1 ψ.1 χ.1
@[simp]
theorem schemeHomOverComp_id_left {g : Y ⟶ B} {f : X ⟶ B} (φ : SchemeHomOver g f) :
    schemeHomOverComp (schemeHomOverId g) φ = φ := by
  apply Subtype.ext
  exact Category.id_comp φ.1
@[simp]
theorem schemeHomOverComp_id_right {g : Y ⟶ B} {f : X ⟶ B} (φ : SchemeHomOver g f) :
    schemeHomOverComp φ (schemeHomOverId f) = φ := by
  apply Subtype.ext
  exact Category.comp_id φ.1

def schemeHomOverToOverHom {g : Y ⟶ B} {f : X ⟶ B}
    (φ : SchemeHomOver g f) : Over.mk g ⟶ Over.mk f :=
  Over.homMk φ.1 φ.2
@[simp]
theorem schemeHomOverToOverHom_left {g : Y ⟶ B} {f : X ⟶ B}
    (φ : SchemeHomOver g f) : (schemeHomOverToOverHom φ).left = φ.1 :=
  rfl

def overHomToSchemeHomOver {g : Y ⟶ B} {f : X ⟶ B}
    (h : Over.mk g ⟶ Over.mk f) : SchemeHomOver g f :=
  ⟨h.left, Over.w h⟩
@[simp]
theorem overHomToSchemeHomOver_coe {g : Y ⟶ B} {f : X ⟶ B}
    (h : Over.mk g ⟶ Over.mk f) : (overHomToSchemeHomOver h).1 = h.left :=
  rfl
@[simp]
theorem overHomToSchemeHomOver_schemeHomOverToOverHom {g : Y ⟶ B} {f : X ⟶ B}
    (φ : SchemeHomOver g f) : overHomToSchemeHomOver (schemeHomOverToOverHom φ) = φ :=
  Subtype.ext
    ((overHomToSchemeHomOver_coe (schemeHomOverToOverHom φ)).trans
      (schemeHomOverToOverHom_left φ))
@[simp]
theorem schemeHomOverToOverHom_overHomToSchemeHomOver {g : Y ⟶ B} {f : X ⟶ B}
    (h : Over.mk g ⟶ Over.mk f) : schemeHomOverToOverHom (overHomToSchemeHomOver h) = h :=
  Over.OverMorphism.ext
    ((schemeHomOverToOverHom_left (overHomToSchemeHomOver h)).trans
      (overHomToSchemeHomOver_coe h))

def schemeHomOverEquivOverHom (g : Y ⟶ B) (f : X ⟶ B) :
    SchemeHomOver g f ≃ (Over.mk g ⟶ Over.mk f) where
  toFun := schemeHomOverToOverHom
  invFun := overHomToSchemeHomOver
  left_inv := overHomToSchemeHomOver_schemeHomOverToOverHom
  right_inv := schemeHomOverToOverHom_overHomToSchemeHomOver
@[simp]
theorem schemeHomOverEquivOverHom_apply {g : Y ⟶ B} {f : X ⟶ B}
    (φ : SchemeHomOver g f) : schemeHomOverEquivOverHom g f φ = schemeHomOverToOverHom φ :=
  rfl
@[simp]
theorem schemeHomOverEquivOverHom_symm_apply {g : Y ⟶ B} {f : X ⟶ B}
    (h : Over.mk g ⟶ Over.mk f) :
    (schemeHomOverEquivOverHom g f).symm h = overHomToSchemeHomOver h :=
  rfl

theorem subsingleton_schemeHomOver_of_isIso (g : Y ⟶ B) (f : X ⟶ B)
    [IsIso f] : Subsingleton (SchemeHomOver g f) := by
  constructor
  intro a b
  apply Subtype.ext
  have ha : a.1 = g ≫ inv f := by
    have h0 : a.1 = (a.1 ≫ f) ≫ inv f := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [a.2] at h0
    exact h0
  have hb : b.1 = g ≫ inv f := by
    have h0 : b.1 = (b.1 ≫ f) ≫ inv f := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [b.2] at h0
    exact h0
  rw [ha, hb]

theorem nonempty_schemeHomOver_of_isIso (g : Y ⟶ B) (f : X ⟶ B)
    [IsIso f] : Nonempty (SchemeHomOver g f) :=
  ⟨⟨g ≫ inv f, by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩

end NeronModelInfra

namespace GoodReductionJacobian

open NeronModelInfra

def schemeHomOverComp {B T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {f : A ⟶ B}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) : SchemeHomOver t' f :=
  ⟨ψ ≫ x.1, by rw [Category.assoc, x.2, hψ]⟩
@[simp]
theorem schemeHomOverComp_coe {B T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {f : A ⟶ B}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    (schemeHomOverComp ψ hψ x).1 = ψ ≫ x.1 :=
  rfl

end GoodReductionJacobian

end

end Src_DotTwoNYLL02

section Src_DotTwoNYLLUFD09

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace UniqueFactorizationMonoid_of_isLocalization_away_of_prime

namespace P2mNagata

open IsLocalization

variable {R : Type*} [CommRing R] [IsDomain R]

variable {x : R} (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away x S]

lemma algebraMap_injective (hx0 : x ≠ 0) : Function.Injective (algebraMap R S) :=
  IsLocalization.injective S (M := Submonoid.powers x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)

lemma prime_of_prime_algebraMap (hx : Prime x) {r₀ : R} (hr₀ : ¬x ∣ r₀) (hunit : ¬IsUnit r₀)
    (hprime : Prime (algebraMap R S r₀)) : Prime r₀ := by
  have hinj := algebraMap_injective S hx.ne_zero
  refine ⟨fun h => hprime.ne_zero (by rw [h, map_zero]), hunit, fun a b hab => ?_⟩
  have key : ∀ a : R, algebraMap R S r₀ ∣ algebraMap R S a → r₀ ∣ a := by
    intro a ⟨d, hd⟩
    obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) d
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (s : R) x).mp s.2
    have h1 : algebraMap R S (a * x ^ n) = algebraMap R S (r₀ * c) := by
      rw [map_mul, map_mul, hd, hn, mul_assoc, IsLocalization.mk'_spec]
    have h2 : a * x ^ n = r₀ * c := hinj h1
    have h3 : x ^ n ∣ r₀ * c := ⟨a, by rw [← h2, mul_comm]⟩
    obtain ⟨c', rfl⟩ := hx.pow_dvd_of_dvd_mul_left n hr₀ h3
    refine ⟨c', mul_right_cancel₀ (pow_ne_zero n hx.ne_zero) ?_⟩
    rw [h2]; ring
  have : algebraMap R S r₀ ∣ algebraMap R S a * algebraMap R S b := by
    rw [← map_mul]; exact map_dvd (algebraMap R S) hab
  rcases hprime.dvd_or_dvd this with h | h
  · exact Or.inl (key a h)
  · exact Or.inr (key b h)

theorem main [IsNoetherianRing R] (hx : Prime x) [IsDomain S] [UniqueFactorizationMonoid S] :
    UniqueFactorizationMonoid R := by
  classical
  have hinj := algebraMap_injective S hx.ne_zero
  refine UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr fun P hP0 hP => ?_
  by_cases hxP : x ∈ P
  · exact ⟨x, hxP, hx⟩
  have hdisj : Disjoint (Submonoid.powers x : Set R) (P : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hxP (hP.mem_of_pow_mem n hn)
  have hPS : (P.map (algebraMap R S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers x) S P hP hdisj
  have hPS0 : P.map (algebraMap R S) ≠ ⊥ := by
    intro h
    apply hP0
    rw [eq_bot_iff]
    intro r hr
    have : algebraMap R S r ∈ P.map (algebraMap R S) := Ideal.mem_map_of_mem _ hr
    rw [h, Ideal.mem_bot] at this
    exact (Ideal.mem_bot).mpr (hinj (by rw [this, map_zero]))
  obtain ⟨π, hπP, hπ⟩ :=
    (UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mp ‹_›) _ hPS0 hPS
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) π
  have hunit_s : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
  have hr_assoc : Associated (IsLocalization.mk' S r s) (algebraMap R S r) := by
    refine ⟨hunit_s.unit, ?_⟩
    rw [IsUnit.unit_spec, IsLocalization.mk'_spec]
  have hrS : Prime (algebraMap R S r) := hr_assoc.prime hπ
  have hrP : r ∈ P := by
    have hmem : algebraMap R S r ∈ P.map (algebraMap R S) := by
      have := Ideal.mul_mem_right (algebraMap R S s) _ hπP
      rwa [IsLocalization.mk'_spec] at this
    have : r ∈ (P.map (algebraMap R S)).under R := Ideal.mem_comap.mpr hmem
    rwa [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) S hP hdisj] at this
  have hr0 : r ≠ 0 := fun h => hrS.ne_zero (by rw [h, map_zero])
  obtain ⟨e, r₀, hxr₀, rfl⟩ := WfDvdMonoid.max_power_factor' hr0 hx.not_isUnit
  have hr₀P : r₀ ∈ P :=
    (hP.mem_or_mem hrP).resolve_left fun h => hxP (hP.mem_of_pow_mem e h)
  have hr₀S : Prime (algebraMap R S r₀) := by
    have hassoc : Associated (algebraMap R S (x ^ e * r₀)) (algebraMap R S r₀) := by
      refine ⟨((IsLocalization.map_units S
        (⟨x ^ e, (Submonoid.mem_powers_iff _ _).mpr ⟨e, rfl⟩⟩ : Submonoid.powers x)).unit)⁻¹, ?_⟩
      rw [map_mul, mul_comm (algebraMap R S (x ^ e)), mul_assoc, IsUnit.mul_val_inv, mul_one]
    exact hassoc.prime hrS
  have hr₀unit : ¬IsUnit r₀ := fun h => hP.ne_top (P.eq_top_of_isUnit_mem hr₀P h)
  exact ⟨r₀, hr₀P, prime_of_prime_algebraMap S hx hxr₀ hr₀unit hr₀S⟩

end P2mNagata

end UniqueFactorizationMonoid_of_isLocalization_away_of_prime
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.UniqueFactorizationMonoid_of_isLocalization_away_of_prime
theorem UniqueFactorizationMonoid.of_isLocalization_away_of_prime
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {x : R} (hx : Prime x)
    (S : Type*) [CommRing S] [IsDomain S] [Algebra R S] [IsLocalization.Away x S]
    [UniqueFactorizationMonoid S] : UniqueFactorizationMonoid R :=
  P2mNagata.main S hx
end
end ProofImplementation

end Src_DotTwoNYLLUFD09

section Src_DotTwoNeronPort039

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace isRegularLocalRing_localization_atPrime_of_etale_of_comap

noncomputable section

open IsLocalRing Localization

namespace ChildB

private theorem isNoetherianRing_of_essFiniteType (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [Algebra.EssFiniteType R S] :
    IsNoetherianRing S := by
  have hN : IsNoetherianRing (Algebra.EssFiniteType.subalgebra R S) :=
    Algebra.FiniteType.isNoetherianRing R _
  exact IsLocalization.isNoetherianRing (Algebra.EssFiniteType.submonoid R S) S hN

end ChildB

end
end isRegularLocalRing_localization_atPrime_of_etale_of_comap
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.isRegularLocalRing_localization_atPrime_of_etale_of_comap
open IsLocalRing Localization
theorem isRegularLocalRing_localization_atPrime_of_etale_of_comap
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (q : Ideal B) [q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap A B)))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have := hreg
  have hlo : q.LiesOver (q.comap (algebraMap A B)) := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver (q.comap (algebraMap A B)) q
  have : Algebra.FormallyUnramified A B := inferInstance
  have hIU : Algebra.IsUnramifiedAt A q := by
    unfold Algebra.IsUnramifiedAt
    infer_instance
  have hEFTa : Algebra.EssFiniteType A (Localization.AtPrime q) := inferInstance
  have hEFT : Algebra.EssFiniteType (Localization.AtPrime (q.comap (algebraMap A B)))
      (Localization.AtPrime q) := Algebra.EssFiniteType.of_comp A _ _
  have hNoeth : IsNoetherianRing (Localization.AtPrime q) :=
    ChildB.isNoetherianRing_of_essFiniteType (Localization.AtPrime (q.comap (algebraMap A B))) _
  have hmap : (maximalIdeal (Localization.AtPrime (q.comap (algebraMap A B)))).map
      (algebraMap _ (Localization.AtPrime q)) = maximalIdeal (Localization.AtPrime q) :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have h1 : (maximalIdeal (Localization.AtPrime q)).spanFinrank ≤
      (maximalIdeal (Localization.AtPrime (q.comap (algebraMap A B)))).spanFinrank := by
    rw [← hmap]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
  have : Module.Flat A B := inferInstance
  have hflat : Module.Flat (Localization.AtPrime (q.comap (algebraMap A B)))
      (Localization.AtPrime q) := inferInstance
  have hlom2 : (maximalIdeal (Localization.AtPrime q)).LiesOver
      (maximalIdeal (Localization.AtPrime (q.comap (algebraMap A B)))) := by
    constructor
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    exact not_iff_not.mpr
      ⟨fun h => IsLocalHom.map_nonunit x h, fun h => h.map (algebraMap _ _)⟩ |>.symm
  have h2 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (R := Localization.AtPrime (q.comap (algebraMap A B))) (S := Localization.AtPrime q)
    (maximalIdeal (Localization.AtPrime (q.comap (algebraMap A B))))
    (maximalIdeal (Localization.AtPrime q))
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  calc ((maximalIdeal (Localization.AtPrime q)).spanFinrank : WithBot ℕ∞)
      ≤ ((maximalIdeal (Localization.AtPrime
          (q.comap (algebraMap A B)))).spanFinrank : WithBot ℕ∞) := by exact_mod_cast h1
    _ = ringKrullDim (Localization.AtPrime (q.comap (algebraMap A B))) :=
        hreg.spanFinrank_maximalIdeal
    _ = ((maximalIdeal (Localization.AtPrime
          (q.comap (algebraMap A B)))).height : WithBot ℕ∞) :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim.symm
    _ ≤ ((maximalIdeal (Localization.AtPrime q)).height : WithBot ℕ∞) := by
        rw [h2]
        exact_mod_cast le_self_add
    _ = ringKrullDim (Localization.AtPrime q) :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim
end
end ProofImplementation

end Src_DotTwoNeronPort039

section Src_DotTwoNeronPort095

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ValuativePartialMap

variable {X Y S : Scheme.{u}}

theorem fromSpecStalkOfMem_eq_of_specializes (U : X.Opens) {ξ x : X} (h : ξ ⤳ x)
    (hx : x ∈ U) (hξ : ξ ∈ U) :
    U.fromSpecStalkOfMem ξ hξ =
      Spec.map (X.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem x hx := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem partialMap_fromSpecStalkOfMem_eq_of_specializes (f : X.PartialMap Y) {ξ x : X}
    (h : ξ ⤳ x) (hx : x ∈ f.domain) (hξ : ξ ∈ f.domain) :
    f.fromSpecStalkOfMem hξ =
      Spec.map (X.presheaf.stalkSpecializes h) ≫ f.fromSpecStalkOfMem hx := by
  change f.domain.fromSpecStalkOfMem ξ hξ ≫ f.hom =
    Spec.map (X.presheaf.stalkSpecializes h) ≫ f.domain.fromSpecStalkOfMem x hx ≫ f.hom
  rw [fromSpecStalkOfMem_eq_of_specializes f.domain h hx hξ, Category.assoc]

theorem partialMap_fromFunctionField_eq_of_mem [IrreducibleSpace X] (f : X.PartialMap Y)
    {x : X} (hx : x ∈ f.domain) :
    f.fromFunctionField =
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
        f.fromSpecStalkOfMem hx :=
  partialMap_fromSpecStalkOfMem_eq_of_specializes f (genericPoint_specializes x) hx
    ((genericPoint_specializes _).mem_open f.domain.2 f.dense_domain.nonempty.choose_spec)

theorem ofHom_algebraMap_stalk_functionField [IrreducibleSpace X] (x : X) :
    CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) =
      X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) := by
  simp_rw [RingHom.algebraMap_toAlgebra]
  exact CommRingCat.ofHom_hom _

theorem existence_of_universallyClosed (f : Y ⟶ S) [hf : UniversallyClosed f] :
    ValuativeCriterion.Existence f := by
  apply ValuativeCriterion.Existence.of_specializingMap
  intro X' Y' i₁ i₂ f' hpb
  exact IsClosedMap.specializingMap (hf.universally_isClosedMap i₁ i₂ f' hpb)

end ValuativePartialMap

end
end Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_PartialMap_mem_domain_toRationalMap_of_valuationRing_stalk
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ValuativePartialMap in
theorem AlgebraicGeometry.Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk
  {X Y S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [LocallyOfFiniteType sY] (hY : ValuativeCriterion.Existence sY) (f : X.PartialMap Y)
    (hf : f.hom ≫ sY = f.domain.ι ≫ sX) (x : X) (hx : ValuationRing (X.presheaf.stalk x)) :
    x ∈ f.toRationalMap.domain := by
  have := hx
  have hcomm : f.fromFunctionField ≫ sY =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
        (X.fromSpecStalk x ≫ sX) := by
    rw [ofHom_algebraMap_stalk_functionField]
    change (f.domain.fromSpecStalkOfMem (genericPoint X) _ ≫ f.hom) ≫ sY = _
    rw [Category.assoc, hf, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  obtain ⟨l, hl₁, hl₂⟩ := (hY
    { R := X.presheaf.stalk x
      commRing := inferInstance
      domain := (inferInstance : IsDomain (X.presheaf.stalk x))
      valuationRing := hx
      K := X.functionField
      field := inferInstance
      algebra := (inferInstance : Algebra (X.presheaf.stalk x) X.functionField)
      isFractionRing := (inferInstance : IsFractionRing (X.presheaf.stalk x) X.functionField)
      i₁ := f.fromFunctionField
      i₂ := X.fromSpecStalk x ≫ sX
      commSq := ⟨hcomm⟩ }).exists_lift
  have hl₂' : l ≫ sY = X.fromSpecStalk x ≫ sX := hl₂
  have hl₁' : Spec.map (X.presheaf.stalkSpecializes
      ((genericPoint_spec X).specializes trivial)) ≫ l = f.fromFunctionField := by
    rw [← ofHom_algebraMap_stalk_functionField]
    exact hl₁
  refine Scheme.RationalMap.mem_domain.mpr
    ⟨Scheme.PartialMap.ofFromSpecStalk sX sY l hl₂',
     Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY l hl₂', ?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap,
    partialMap_fromFunctionField_eq_of_mem _
      (Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY l hl₂'),
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk sX sY l hl₂']
  exact hl₁'
end
end ProofImplementation

end Src_DotTwoNeronPort095

section Src_DotTwoNeronPort098

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

theorem QuasiCompact.isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@QuasiCompact : MorphismProperty Scheme.{u}) :=
  (HasAffineProperty.iff.mp
    instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat).1

local instance s4n098UCRI :
    MorphismProperty.RespectsIso (@UniversallyClosed : MorphismProperty Scheme.{u}) :=
  universallyClosed_respectsIso

theorem IsSeparated.iff_universallyClosed_diagonal {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsSeparated f ↔ UniversallyClosed (pullback.diagonal f) := by
  refine ⟨fun _ => inferInstance, fun _ => ⟨?_⟩⟩
  exact IsClosedImmersion.of_isPreimmersion _ (pullback.diagonal f).isClosedMap.isClosed_range

theorem IsSeparated.eq_diagonal_universallyClosed :
    @IsSeparated = MorphismProperty.diagonal (@UniversallyClosed : MorphismProperty Scheme.{u}) :=
      by
  ext X Y f
  exact IsSeparated.iff_universallyClosed_diagonal f

theorem IsSeparated.descendsAlong_fpqc :
    MorphismProperty.DescendsAlong (@IsSeparated : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have : MorphismProperty.DescendsAlong
      (@AlgebraicGeometry.UniversallyClosed : MorphismProperty Scheme.{u})
      (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
        @AlgebraicGeometry.QuasiCompact) :=
    AlgebraicGeometry.descendsAlong_universallyClosed_surjective_inf_flat_inf_quasicompact
  have : MorphismProperty.RespectsIso
      (@AlgebraicGeometry.UniversallyClosed : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.universallyClosed_respectsIso
  have : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) := inferInstance
  have : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.Flat.isStableUnderBaseChange
  have : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.quasiCompact_isStableUnderBaseChange
  have : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat :
        MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.inf
      (P := @AlgebraicGeometry.Surjective) (Q := @AlgebraicGeometry.Flat)
  have : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
        @AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.inf
      (P := @AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat)
      (Q := @AlgebraicGeometry.QuasiCompact)
  rw [IsSeparated.eq_diagonal_universallyClosed]
  have diagonal_descent (P Q : MorphismProperty Scheme.{u})
      [MorphismProperty.DescendsAlong P Q] [MorphismProperty.RespectsIso P]
      [MorphismProperty.IsStableUnderBaseChange Q] :
      MorphismProperty.DescendsAlong (MorphismProperty.diagonal P) Q := inferInstance
  exact diagonal_descent @AlgebraicGeometry.UniversallyClosed
    (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
      @AlgebraicGeometry.QuasiCompact)

theorem QuasiCompact.of_pullback_snd {X S S' : Scheme.{u}} (f : X ⟶ S) (σ : S' ⟶ S) [Surjective σ]
    [QuasiCompact σ] [hq : QuasiCompact (pullback.snd f σ)] : QuasiCompact f := by
  refine ⟨fun U hUo hUc => ?_⟩
  have h1 : IsCompact ((pullback.snd f σ) ⁻¹' (σ ⁻¹' U)) :=
    QuasiCompact.isCompact_preimage _ (hUo.preimage σ.continuous) (QuasiCompact.isCompact_preimage
      _ hUo hUc)
  have h2 : (pullback.fst f σ) '' ((pullback.snd f σ) ⁻¹' (σ ⁻¹' U)) = f ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change f (pullback.fst f σ z) ∈ U
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact hz
    · intro hx
      obtain ⟨s', hs'⟩ := σ.surjective (f x)
      obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := σ) x s'
        hs'.symm
      refine ⟨z, ?_, hz1⟩
      change σ (pullback.snd f σ z) ∈ U
      rw [hz2, hs']
      exact hx
  rw [← h2]
  exact h1.image (pullback.fst f σ).continuous

theorem QuasiCompact.descendsAlong_fpqc :
    MorphismProperty.DescendsAlong (@QuasiCompact : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) where
  of_isPullback {A X Y Z fst snd f g} h hf hfst := by
    have : Surjective f := hf.1.1
    have : QuasiCompact f := hf.2
    have : QuasiCompact (pullback.snd g f) := by
      have : QuasiCompact fst := hfst
      have hq : QuasiCompact (h.flip.isoPullback.inv ≫ fst) := inferInstance
      rw [h.flip.isoPullback_inv_snd] at hq
      exact hq
    exact QuasiCompact.of_pullback_snd g f

end AlgebraicGeometry

end

end Src_DotTwoNeronPort098

section Src_DotTwoNeronPort157

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (φ : X ⟶ Y)

section

variable {L : Y.Modules} {U : Y.Opens}

def pullbackLocalSection (s : Γ(L, U)) : Γ((Modules.pullback φ).obj L, φ ⁻¹ᵁ U) :=
  ((Modules.pullbackPushforwardAdjunction φ).unit.app L).app U s

lemma pullbackLocalSection_def (s : Γ(L, U)) :
    pullbackLocalSection φ s = ((Modules.pullbackPushforwardAdjunction φ).unit.app L).app U s := rfl

@[simp] lemma pullbackLocalSection_add (s s' : Γ(L, U)) :
    pullbackLocalSection φ (s + s') = pullbackLocalSection φ s + pullbackLocalSection φ s' :=
  map_add (((Modules.pullbackPushforwardAdjunction φ).unit.app L).app U).hom s s'

@[simp] lemma pullbackLocalSection_zero : pullbackLocalSection φ (0 : Γ(L, U)) = 0 :=
  map_zero (((Modules.pullbackPushforwardAdjunction φ).unit.app L).app U).hom

@[simp] lemma pullbackLocalSection_neg (s : Γ(L, U)) : pullbackLocalSection φ (-s) =
    -pullbackLocalSection φ s :=
  map_neg (((Modules.pullbackPushforwardAdjunction φ).unit.app L).app U).hom s

@[simp] lemma pullbackLocalSection_sub (s s' : Γ(L, U)) :
    pullbackLocalSection φ (s - s') = pullbackLocalSection φ s - pullbackLocalSection φ s' :=
  map_sub (((Modules.pullbackPushforwardAdjunction φ).unit.app L).app U).hom s s'

lemma pullbackLocalSection_sum {ι : Type*} (S : Finset ι) (s : ι → Γ(L, U)) :
    pullbackLocalSection φ (∑ i ∈ S, s i) = ∑ i ∈ S, pullbackLocalSection φ (s i) :=
  map_sum (((Modules.pullbackPushforwardAdjunction φ).unit.app L).app U).hom s S

lemma pullbackLocalSection_smul (g : Γ(Y, U)) (s : Γ(L, U)) :
    pullbackLocalSection φ (g • s) = φ.app U g • pullbackLocalSection φ s := by
  rw [pullbackLocalSection_def, Scheme.Modules.Hom.app_smul]
  rfl

lemma map_pullbackLocalSection {V : Y.Opens} (i : V ⟶ U) (s : Γ(L, U)) :
    ((Modules.pullback φ).obj L).presheaf.map ((Opens.map φ.base).map i).op (pullbackLocalSection φ
        s) =
      pullbackLocalSection φ (L.presheaf.map i.op s) := by
  have h := (((Modules.pullbackPushforwardAdjunction φ).unit.app L).mapPresheaf).naturality i.op
  exact (congrFun (congrArg (fun f => (ConcreteCategory.hom f :
    Γ(L, U) → Γ((Modules.pullback φ).obj L, φ ⁻¹ᵁ V))) h) s).symm

lemma map_homOfLE_pullbackLocalSection {V : Y.Opens} (hVU : V ≤ U) (s : Γ(L, U)) :
    ((Modules.pullback φ).obj L).presheaf.map
        (homOfLE (show φ ⁻¹ᵁ V ≤ φ ⁻¹ᵁ U from fun _ hx => hVU hx)).op (pullbackLocalSection φ s) =
      pullbackLocalSection φ (L.presheaf.map (homOfLE hVU).op s) :=
  map_pullbackLocalSection φ (homOfLE hVU) s

lemma pullbackLocalSection_app {L' : Y.Modules} (θ : L ⟶ L') (s : Γ(L, U)) :
    pullbackLocalSection φ (θ.app U s) = ((Modules.pullback φ).map θ).app (φ ⁻¹ᵁ U)
        (pullbackLocalSection φ s) := by
  have h := congrArg (fun k => Scheme.Modules.Hom.app k U s)
    ((Modules.pullbackPushforwardAdjunction φ).unit.naturality θ)
  simp only [Functor.id_map, Functor.comp_map, Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply] at h
  exact h

lemma app_pullbackLocalSection {N : X.Modules} (g : (Modules.pullback φ).obj L ⟶ N) (s : Γ(L, U)) :
    g.app (φ ⁻¹ᵁ U) (pullbackLocalSection φ s) =
      (((Modules.pullbackPushforwardAdjunction φ).homEquiv L N g).app U s : Γ(N, φ ⁻¹ᵁ U)) := by
  rw [Adjunction.homEquiv_unit]
  rfl

lemma homEquiv_symm_app_pullbackLocalSection {N : X.Modules} (k : L ⟶ (Modules.pushforward φ).obj N)
    (s : Γ(L, U)) :
    (((Modules.pullbackPushforwardAdjunction φ).homEquiv L N).symm k).app (φ ⁻¹ᵁ U)
        (pullbackLocalSection φ s) =
      (k.app U s : Γ(N, φ ⁻¹ᵁ U)) := by
  rw [app_pullbackLocalSection, Equiv.apply_symm_apply]

end

lemma counit_app_pullbackLocalSection {N : X.Modules} {U : Y.Opens} (n : Γ((Modules.pushforward
  φ).obj N, U)) :
    ((Modules.pullbackPushforwardAdjunction φ).counit.app N).app (φ ⁻¹ᵁ U) (pullbackLocalSection φ
        n) =
      (n : Γ(N, φ ⁻¹ᵁ U)) := by
  have h := congrArg (fun k => Scheme.Modules.Hom.app k U n)
    ((Modules.pullbackPushforwardAdjunction φ).right_triangle_components N)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
  exact h

theorem pullback_hom_ext {L : Y.Modules} {N : X.Modules} {g₁ g₂ : (Modules.pullback φ).obj L ⟶ N}
    (h : ∀ (U : Y.Opens) (s : Γ(L, U)),
      g₁.app (φ ⁻¹ᵁ U) (pullbackLocalSection φ s) = g₂.app (φ ⁻¹ᵁ U) (pullbackLocalSection φ s)) :
    g₁ = g₂ := by
  apply ((Modules.pullbackPushforwardAdjunction φ).homEquiv L N).injective
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  have h₁ := app_pullbackLocalSection φ g₁ s
  have h₂ := app_pullbackLocalSection φ g₂ s
  rw [h U s] at h₁
  exact h₁.symm.trans h₂

end AlgebraicGeometry.Scheme.Modules

end

end Src_DotTwoNeronPort157

section Src_DotTwoNeronPort170

universe v v₁ v₂ u₁ u₂ u

open CategoryTheory Functor

namespace PresheafOfModules

section NatTrans

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F G H : C ⥤ D} {T : Cᵒᵖ ⥤ RingCat.{u}} {S : Dᵒᵖ ⥤ RingCat.{u}}
  (φ : T ⟶ G.op ⋙ S)

noncomputable def pushforwardNatTrans (α : F ⟶ G) :
    pushforward.{v} φ ⟶ pushforward.{v} (F := F) (φ ≫ whiskerRight (NatTrans.op α) S) where
  app M :=
  { app U := (ModuleCat.restrictScalars (φ.app U).hom).map (M.map (α.app U.unop).op)
    naturality {U V} i := by
      ext x
      dsimp
      change (M.presheaf.map (G.map i.unop).op ≫ M.presheaf.map (α.app V.unop).op) _ =
        (M.presheaf.map (α.app U.unop).op ≫ M.presheaf.map (F.map i.unop).op) _
      simp only [← CategoryTheory.Functor.map_comp, ← op_comp, α.naturality] }
  naturality {M N} f := by
    ext U x
    exact (congrArg (fun zq => zq x) (f.naturality (α.app U.unop).op)).symm

@[simp] lemma pushforwardNatTrans_app_app_apply (α : F ⟶ G) (M : PresheafOfModules.{v} S) (U x) :
    ((pushforwardNatTrans φ α).app M).app U x = M.map (α.app U.unop).op x := rfl

noncomputable def pushforwardCongr {φ ψ : T ⟶ G.op ⋙ S} (e : φ = ψ) :
    pushforward.{v} φ ≅ pushforward.{v} ψ :=
  NatIso.ofComponents
    (fun M ↦ isoMk
      (fun U ↦ (ModuleCat.restrictScalarsCongr (by subst e; rfl)).app _)
      fun _ _ _ ↦ by subst e; rfl)
    fun _ ↦ by subst e; rfl

@[simp] lemma pushforwardCongr_hom_app_app_apply {φ ψ : T ⟶ G.op ⋙ S} (e : φ = ψ)
    (M : PresheafOfModules.{v} S) (U x) :
    ((pushforwardCongr e).hom.app M).app U x = x := by subst e; rfl

@[simp] lemma pushforwardCongr_inv_app_app_apply {φ ψ : T ⟶ G.op ⋙ S} (e : φ = ψ)
    (M : PresheafOfModules.{v} S) (U x) :
    ((pushforwardCongr e).inv.app M).app U x = x := by subst e; rfl

end NatTrans

section Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C} {S : Cᵒᵖ ⥤ RingCat.{u}} {R : Dᵒᵖ ⥤ RingCat.{u}}
  (adj : F ⊣ G) (φ : S ⟶ F.op ⋙ R) (ψ : R ⟶ G.op ⋙ S)
  (H₁ : whiskerRight (NatTrans.op adj.counit) R = ψ ≫ G.op.whiskerLeft φ)
  (H₂ : φ ≫ F.op.whiskerLeft ψ ≫ whiskerRight (NatTrans.op adj.unit) S = 𝟙 S)

noncomputable def pushforwardPushforwardAdj : pushforward.{v} φ ⊣ pushforward.{v} ψ where
  unit :=
    (pushforwardId _).inv ≫ pushforwardNatTrans (𝟙 _) adj.counit ≫
      (pushforwardCongr (by simpa using H₁)).hom ≫ (pushforwardComp _ _).inv
  counit :=
    (pushforwardComp _ _).hom ≫ pushforwardNatTrans _ adj.unit ≫
      (pushforwardCongr (by simpa using H₂)).hom ≫ (pushforwardId _).hom
  left_triangle_components X := by
    ext U x
    change (X.presheaf.map (adj.counit.app (F.obj U.unop)).op ≫
      X.presheaf.map (F.map (adj.unit.app U.unop)).op) _ = _
    dsimp only [id_obj]
    rw [← Functor.map_comp, ← op_comp, adj.left_triangle_components]
    have hid := X.presheaf.map_id (Opposite.op (F.obj U.unop))
    exact congrArg
      (fun k : X.presheaf.obj (Opposite.op (F.obj U.unop)) ⟶
        X.presheaf.obj (Opposite.op (F.obj U.unop)) => k.hom
          (id x : X.presheaf.obj (Opposite.op (F.obj U.unop)))) hid
  right_triangle_components X := by
    ext U x
    change (X.presheaf.map (G.map (adj.counit.app U.unop)).op ≫
      X.presheaf.map (adj.unit.app (G.obj U.unop)).op) _ = _
    rw [← Functor.map_comp, ← op_comp, adj.right_triangle_components]
    have hid := X.presheaf.map_id (Opposite.op (G.obj U.unop))
    exact congrArg
      (fun k : X.presheaf.obj (Opposite.op (G.obj U.unop)) ⟶
        X.presheaf.obj (Opposite.op (G.obj U.unop)) => k.hom
          (id x : X.presheaf.obj (Opposite.op (G.obj U.unop)))) hid

lemma pushforwardPushforwardAdj_unit_app_app_apply (M U x) :
    ((pushforwardPushforwardAdj adj φ ψ H₁ H₂).unit.app M).app U x =
      M.map (adj.counit.app U.unop).op x := rfl

lemma pushforwardPushforwardAdj_counit_app_app_apply (M U x) :
    ((pushforwardPushforwardAdj adj φ ψ H₁ H₂).counit.app M).app U x =
      M.map (adj.unit.app U.unop).op x := rfl

end Adjunction

end PresheafOfModules

end Src_DotTwoNeronPort170

section Src_DotTwoNeronPort182

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.HomGluing

open CategoryTheory Opposite AlgebraicGeometry

universe u v

private theorem existsUnique_hom_app_eq_of_iSup_eq_top_s6aux
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (f : ∀ (W : X.Opens), (∃ i, W ≤ U i) → (Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)))
    (hf : ∀ (W W' : X.Opens) (hW : ∃ i, W ≤ U i) (h : W' ≤ W) (x : Γ(M, W)),
      N.presheaf.map (homOfLE h).op (f W hW x) = f W' (hW.imp fun _ hi => h.trans hi)
        (M.presheaf.map (homOfLE h).op x)) :
    ∃! F : M ⟶ N, ∀ (W : X.Opens) (hW : ∃ i, W ≤ U i) (x : Γ(M, W)), F.app W x = f W hW x := by
  classical
  let β : Type u := {W : X.Opens // ∃ i, W ≤ U i}
  let B : β → X.Opens := fun b => b.1
  have hB : TopologicalSpace.Opens.IsBasis (Set.range B) :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {W} {x} hx => by
      have hx' : x ∈ (⨆ i, U i) := by rw [hU]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
      exact ⟨W ⊓ U i, ⟨⟨W ⊓ U i, i, inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩
  let N' : TopCat.Sheaf Ab X := ⟨N.val.presheaf, N.isSheaf⟩
  have hext : ∀ (V : X.Opens) (a c : Γ(N, V)),
      (∀ (b : β) (hbV : B b ≤ V),
        N.presheaf.map (homOfLE hbV).op a = N.presheaf.map (homOfLE hbV).op c) → a = c := by
    intro V a c h
    have hcov : V ≤ iSup (fun k : {b : β // B b ≤ V} => B k.1) := by
      intro x hx
      obtain ⟨W', ⟨b, rfl⟩, hxW', hW'V⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp hB hx
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨b, hW'V⟩, hxW'⟩
    exact N'.eq_of_locally_eq' (fun k : {b : β // B b ≤ V} => B k.1) V (fun k => homOfLE k.2) hcov
      a c
      (fun k => h k.1 k.2)
  let α : (inducedFunctor B).op ⋙ M.val.presheaf ⟶ (inducedFunctor B).op ⋙ N.val.presheaf :=
    { app := fun b => AddCommGrpCat.ofHom (f (B b.unop) b.unop.2).toAddMonoidHom
      naturality := fun {b b'} g => by
        ext x
        exact (hf (B b.unop) (B b'.unop) b.unop.2 g.unop.hom.le x).symm }
  obtain ⟨φ, hφ⟩ : ∃ φ : M.val.presheaf ⟶ N.val.presheaf, ∀ b : β, φ.app (op (B b)) = α.app (op b)
    :=
    ⟨TopCat.Sheaf.restrictHomEquivHom M.val.presheaf N' hB α, TopCat.Sheaf.extend_hom_app
      M.val.presheaf N' hB α⟩
  let φ' : ∀ V : X.Opens, Γ(M, V) → Γ(N, V) := fun V x => φ.app (op V) x
  have hφ' : ∀ (b : β) (x : Γ(M, B b)), φ' (B b) x = f (B b) b.2 x := fun b x => by
    change φ.app (op (B b)) x = _
    rw [hφ b]; rfl
  have hnat : ∀ (V V' : X.Opens) (h : V' ≤ V) (x : Γ(M, V)),
      N.presheaf.map (homOfLE h).op (φ' V x) = φ' V' (M.presheaf.map (homOfLE h).op x) :=
    fun V V' h x => (NatTrans.naturality_apply φ (homOfLE h).op x).symm
  have hlin : ∀ (V : X.Opens) (r : Γ(X, V)) (m : Γ(M, V)), φ' V (r • m) = r • φ' V m := by
    intro V r m
    apply hext V
    intro b hbV
    rw [hnat, Scheme.Modules.map_smul, hφ', map_smul, Scheme.Modules.map_smul, hnat, hφ']
  let F : M ⟶ N := ⟨PresheafOfModules.homMk φ fun W r m => hlin W.unop r m⟩
  have hF : ∀ (W : X.Opens) (hW : ∃ i, W ≤ U i) (x : Γ(M, W)), F.app W x = f W hW x :=
    fun W hW x => hφ' ⟨W, hW⟩ x
  refine ⟨F, hF, fun G hG => ?_⟩
  apply (Scheme.Modules.toPresheaf X).map_injective
  refine TopCat.Sheaf.hom_ext M.val.presheaf N' hB fun b => ?_
  ext x
  change G.app (B b) x = F.app (B b) x
  rw [hG (B b) b.2 x, hF (B b) b.2 x]
end HomGluing
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.HomGluing
open CategoryTheory Opposite AlgebraicGeometry
universe u v
theorem AlgebraicGeometry.Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (f : ∀ (W : X.Opens), (∃ i, W ≤ U i) → (Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)))
    (hf : ∀ (W W' : X.Opens) (hW : ∃ i, W ≤ U i) (h : W' ≤ W) (x : Γ(M, W)),
      N.presheaf.map (homOfLE h).op (f W hW x) = f W' (hW.imp fun _ hi => h.trans hi)
        (M.presheaf.map (homOfLE h).op x)) :
    ∃! F : M ⟶ N, ∀ (W : X.Opens) (hW : ∃ i, W ≤ U i) (x : Γ(M, W)), F.app W x = f W hW x := by
  apply AlgebraicCurves.Geometry.Sheaves.Proofs.HomGluing.existsUnique_hom_app_eq_of_iSup_eq_top_s6aux (X := X) (M := M) (N := N) (ι := ι) (U := U) (hU := hU) (f := f) (hf := hf) <;> assumption
end
end ProofImplementation

end Src_DotTwoNeronPort182

section Src_DotTwoNeronPort191

section

namespace AbelianVarieties
namespace NOSProofs
namespace Reduction_Support_Schemes_SchemeExistsGlueForallIsOpenImmersionOfForallIsOpenImmersion

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace E86WPS

theorem some_hom_eq {J : Type u} {k i : J}
    (a : WidePushoutShape.Hom (some k) (some i)) : k = i := by
  match a with
  | .id _ => rfl

end E86WPS

end Reduction_Support_Schemes_SchemeExistsGlueForallIsOpenImmersionOfForallIsOpenImmersion
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.Reduction_Support_Schemes_SchemeExistsGlueForallIsOpenImmersionOfForallIsOpenImmersion
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.exists_glue_forall_isOpenImmersion_of_forall_isOpenImmersion
    (W : Scheme.{u}) {ι : Type u} [Nonempty ι] (U : ι → Scheme.{u}) (f : ∀ i, W ⟶ U i)
    [∀ i, IsOpenImmersion (f i)] :
    ∃ (Y : Scheme.{u}) (g : ∀ i, U i ⟶ Y),
      (∀ i, IsOpenImmersion (g i)) ∧
      (∀ i j, f i ≫ g i = f j ≫ g j) ∧
      (⋃ i, Set.range (g i).base = Set.univ) ∧
      (∀ i j, i ≠ j → Set.range (g i).base ∩ Set.range (g j).base = Set.range (f i ≫ g i).base) ∧
      (∀ (Z : Scheme.{u}) (h : ∀ i, U i ⟶ Z), (∀ i j, f i ≫ h i = f j ≫ h j) →
        ∃! k : Y ⟶ Z, ∀ i, g i ≫ k = h i) := by
  classical
  let F : WidePushoutShape ι ⥤ Scheme.{u} := WidePushoutShape.wideSpan W U f
  have hF : ∀ {i j : WidePushoutShape ι} (a : i ⟶ j), IsOpenImmersion (F.map a) := by
    rintro i j ⟨⟩
    · exact inferInstanceAs (IsOpenImmersion (𝟙 _))
    · exact inferInstanceAs (IsOpenImmersion (f _))
  let Y : Scheme.{u} := colimit F
  let g : ∀ i, U i ⟶ Y := fun i => colimit.ι F (some i)
  have hgW : ∀ i, f i ≫ g i = colimit.ι F none := fun i => colimit.w F (WidePushoutShape.Hom.init i)
  refine ⟨Y, g, fun i => inferInstanceAs (IsOpenImmersion (colimit.ι F (some i))), ?_, ?_, ?_, ?_⟩
  · intro i j; rw [hgW, hgW]
  · apply Set.eq_univ_of_forall
    intro y
    obtain ⟨(_ | i), x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
    · obtain ⟨i⟩ := ‹Nonempty ι›
      refine Set.mem_iUnion.mpr ⟨i, (f i).base x, ?_⟩
      rw [← Scheme.Hom.comp_apply, hgW]; exact hx
    · exact Set.mem_iUnion.mpr ⟨i, x, hx⟩
  · intro i j hij
    ext y; constructor
    · rintro ⟨⟨xi, rfl⟩, ⟨xj, hxj⟩⟩
      obtain ⟨k, fi, fj, x, hfi, hfj⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp hxj.symm
      rcases k with (_ | k)
      · obtain rfl : fi = WidePushoutShape.Hom.init i := Subsingleton.elim _ _
        refine ⟨x, ?_⟩
        rw [Scheme.Hom.comp_apply]
        exact congrArg (g i).base hfi
      · exact absurd ((E86WPS.some_hom_eq fi).symm.trans (E86WPS.some_hom_eq fj)) hij
    · rintro ⟨w, rfl⟩
      refine ⟨⟨(f i).base w, by rw [← Scheme.Hom.comp_apply]⟩, ⟨(f j).base w, ?_⟩⟩
      rw [← Scheme.Hom.comp_apply, hgW, hgW]
  · intro Z h hh
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let c : Cocone F := WidePushoutShape.mkCocone (f i₀ ≫ h i₀) h (fun i => hh i i₀)
    refine ⟨colimit.desc F c, fun i => colimit.ι_desc c (some i), ?_⟩
    intro k hk
    apply colimit.hom_ext
    intro j
    erw [colimit.ι_desc]
    rcases j with (_ | i)
    · change colimit.ι F none ≫ k = f i₀ ≫ h i₀
      rw [← hgW i₀]
      exact (Category.assoc _ _ _).trans (congrArg (fun t => f i₀ ≫ t) (hk i₀))
    · exact hk i
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace Reduction_Support_Schemes_SchemeExistsOpensExtensionOfFromSpecStalk

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

end Reduction_Support_Schemes_SchemeExistsOpensExtensionOfFromSpecStalk
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.Reduction_Support_Schemes_SchemeExistsOpensExtensionOfFromSpecStalk
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
theorem AlgebraicGeometry.Scheme.exists_opens_extension_of_fromSpecStalk
    {S G H : Scheme.{u}} (sG : G ⟶ S) (sH : H ⟶ S) [LocallyOfFiniteType sH]
    (η : G) [G.IsGermInjectiveAt η]
    (w : Spec (G.presheaf.stalk η) ⟶ H) (hw : w ≫ sH = G.fromSpecStalk η ≫ sG) :
    ∃ (U : G.Opens) (hη : η ∈ U) (v : (U : Scheme.{u}) ⟶ H),
      v ≫ sH = U.ι ≫ sG ∧ U.fromSpecStalkOfMem η hη ≫ v = w := by
  obtain ⟨U, hη, v, h1, h2⟩ := spread_out_of_isGermInjective' sG sH w hw
  exact ⟨U, hη, v, h2, h1.symm⟩
end
end

end Src_DotTwoNeronPort191

section Src_DotTwoNilpotentFrobeniusPowersDraft

open Polynomial

namespace DotTwoMerel

theorem pow_mul_of_mul_eq_commuting_factor
    {M : Type*} [Monoid M] {U P H : M} (hUP : Commute U P)
    (hUH : U * H = H * (U * P)) (n : ℕ) : U ^ n * H = H * (U ^ n * P ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      U ^ (n + 1) * H = U ^ n * (U * H) := by rw [pow_succ, mul_assoc]
      _ = (U ^ n * H) * (U * P) := by rw [hUH]; simp only [mul_assoc]
      _ = H * (U ^ n * ((P ^ n * U) * P)) := by rw [ih]; simp only [mul_assoc]
      _ = H * (U ^ (n + 1) * P ^ (n + 1)) := by
        rw [(hUP.pow_right n).eq.symm, pow_succ U n, pow_succ P n]
        simp only [mul_assoc]

section Linear

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem exists_frobenius_unipotent_factor (U : Module.End k V) (q : ℕ) :
    ∃ P : Module.End k V, Commute U P ∧
      (∀ x, U x = 0 → P x = (q : k) • x) ∧ U * P = (1 + U) ^ q - 1 := by
  let T : k[X] := (1 + X) ^ q - 1
  let R : k[X] := T.divX
  let P : Module.End k V := aeval U R
  have hT0 : T.coeff 0 = 0 := by
    simp [T, coeff_one_add_X_pow]
  have hR0 : R.coeff 0 = (q : k) := by
    simp [R, T, coeff_one_add_X_pow, Polynomial.coeff_one, Nat.choose_one_right]
  have hRT : X * R = T := by
    simpa only [R, hT0, C_0, add_zero] using (X_mul_divX_add T)
  refine ⟨P, ?_, ?_, ?_⟩
  · change U * aeval U R = aeval U R * U
    calc
      _ = aeval U (X * R) := by rw [map_mul, aeval_X]
      _ = aeval U (R * X) := congrArg (fun t : k[X] => aeval U t) (mul_comm _ _)
      _ = _ := by rw [map_mul, aeval_X]
  · intro x hx
    have hR : R = R.divX * X + C (q : k) := by
      rw [mul_comm R.divX X, ← hR0]
      exact (X_mul_divX_add R).symm
    have hP := congrArg (fun t : k[X] => aeval U t) hR
    simp only [map_add, map_mul, aeval_X, aeval_C] at hP
    change (aeval U R) x = _
    rw [hP]
    change (aeval U R.divX) (U x) + (q : k) • x = _
    rw [hx, map_zero, zero_add]
  · have h := congrArg (fun t : k[X] => aeval U t) hRT
    simpa only [T, P, map_mul, aeval_X, map_sub, map_pow, map_add, map_one] using h

theorem unipotent_inverse_frobenius_powers
    (U P : Module.End k V) (F : V ≃ₗ[k] V) (hUP : Commute U P)
    (hF : F.toLinearMap * U * F.symm.toLinearMap = U * P) (j : ℕ) :
    U ^ j * F.symm.toLinearMap = F.symm.toLinearMap * (U ^ j * P ^ j) := by
  let a := F.toLinearMap
  let b := F.symm.toLinearMap
  have hInv : b * a = 1 := by
    apply LinearMap.ext
    exact F.symm_apply_apply
  have hUH : U * b = b * (U * P) := calc
    _ = (b * a) * (U * b) := by rw [hInv, one_mul]
    _ = b * ((a * U) * b) := by simp only [mul_assoc]
    _ = _ := congrArg (fun x : Module.End k V => b * x) hF
  exact pow_mul_of_mul_eq_commuting_factor hUP hUH j

theorem exists_last_nonzero_iterate (U : Module.End k V) (hU : IsNilpotent U)
    (x : V) (hx : U x ≠ 0) :
    ∃ j : ℕ, 0 < j ∧ (U ^ j) x ≠ 0 ∧ (U ^ (j + 1)) x = 0 := by
  classical
  let p (n : ℕ) : Prop := (U ^ n) x = 0
  have hp : ∃ n, p n := by
    obtain ⟨n, hn⟩ := hU
    exact ⟨n, by simp [p, hn]⟩
  have hmin : 1 < Nat.find hp := by
    by_contra h
    have hle : Nat.find hp ≤ 1 := Nat.le_of_not_gt h
    have he : Nat.find hp = 0 ∨ Nat.find hp = 1 := by omega
    rcases he with h0 | h1
    · have hx0 : x = 0 := by simpa [p, h0] using Nat.find_spec hp
      exact hx (by rw [hx0, map_zero])
    · exact hx (by simpa [p, h1] using Nat.find_spec hp)
  let j := Nat.find hp - 1
  have hpos : 0 < j := by omega
  have hjlt : j < Nat.find hp := by omega
  have hj : j + 1 = Nat.find hp := by omega
  refine ⟨j, hpos, Nat.find_min hp hjlt, ?_⟩
  change p (j + 1)
  rw [hj]
  exact Nat.find_spec hp

theorem unipotent_inverse_on_last_iterate
    (U P : Module.End k V) (F : V ≃ₗ[k] V) (q : ℕ)
    (hUP : Commute U P) (hP : ∀ y, U y = 0 → P y = (q : k) • y)
    (hF : F.toLinearMap * U * F.symm.toLinearMap = U * P)
    (x : V) (j : ℕ) (hj : (U ^ (j + 1)) x = 0) :
    (U ^ j) (F.symm x) = (q : k) ^ j • F.symm ((U ^ j) x) := by
  let y := (U ^ j) x
  have hy : U y = 0 := by
    rw [pow_succ'] at hj
    exact hj
  have hp (n : ℕ) : (P ^ n) y = (q : k) ^ n • y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change P ((P ^ n) y) = _
      rw [ih, map_smul, hP y hy, smul_smul, pow_succ]
  have hprod := unipotent_inverse_frobenius_powers U P F hUP hF j
  have hswap : (U ^ j) ((P ^ j) x) = (P ^ j) y :=
    LinearMap.congr_fun ((hUP.pow_pow j j).eq) x
  calc
    _ = F.symm ((U ^ j) ((P ^ j) x)) := LinearMap.congr_fun hprod x
    _ = F.symm ((P ^ j) y) := congrArg F.symm hswap
    _ = _ := by rw [hp, map_smul]

end Linear

end DotTwoMerel

end Src_DotTwoNilpotentFrobeniusPowersDraft

section Src_DotTwoQuotientInertiaPort08

noncomputable section

open MulAction
open scoped Pointwise

namespace SchemeTheory

private theorem kernel_smulCommClass
    {R S G G' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Group G'] [MulSemiringAction G S] [MulSemiringAction G' R]
    (f : G →* G') (H : Subgroup G) (hH : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    SMulCommClass H R S := by
  constructor
  intro h r s
  have hkill : f (h : G) = 1 := hH h.property
  have hfix : (h : G) • algebraMap R S r = algebraMap R S r :=
    (hf (h : G) r).symm.trans (by rw [hkill, one_smul])
  rw [Algebra.smul_def, H.smul_def, H.smul_def, Algebra.smul_def, smul_mul', hfix]

private theorem exists_inertia_correction_of_profinite
    {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [MulSemiringAction G S]
    (H : Subgroup G) [SMulCommClass H R S] [Algebra.IsInvariant R S H]
    [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H]
    [IsTopologicalGroup H] [TopologicalSpace S] [DiscreteTopology S] [ContinuousSMul H S]
    (p : Ideal R) (q : Ideal S) [q.LiesOver p] [q.IsPrime]
    (g : stabilizer G q)
    (hg : ∀ x : R, (g : G) • algebraMap R S x - algebraMap R S x ∈ q) :
    ∃ h : H, (h : G)⁻¹ * (g : G) ∈ q.inertia G := by
  let φ : (S ⧸ q) ≃ₐ[R ⧸ p] (S ⧸ q) :=
    { toRingEquiv := (Ideal.Quotient.stabilizerHom q (q.under ℤ) G g).toRingEquiv
      commutes' x := by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hx := hg x
        rw [← Ideal.Quotient.eq] at hx
        change (Ideal.Quotient.stabilizerHom q (q.under ℤ) G g)
            (algebraMap (R ⧸ p) (S ⧸ q) (Ideal.Quotient.mk p x)) =
          algebraMap (R ⧸ p) (S ⧸ q) (Ideal.Quotient.mk p x)
        rw [Ideal.Quotient.algebraMap_mk_of_liesOver,
          Ideal.Quotient.stabilizerHom_apply]
        exact hx }
  obtain ⟨h, hh⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) p q φ
  let v : stabilizer G q := ⟨(h.val : G), h.property⟩⁻¹ * g
  refine ⟨h.val, ?_⟩
  change (v : G) ∈ q.inertia G
  rw [Ideal.coe_mem_inertia, ← Ideal.Quotient.ker_stabilizerHom q (q.under ℤ) G,
    MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  rw [AlgEquiv.ext_iff] at hh ⊢
  exact hh

section Maps

variable {R S G G' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Group G] [Group G'] [MulSemiringAction G S] [MulSemiringAction G' R]
  (f : G →* G') (H : Subgroup G) [Algebra.IsInvariant R S H]
  [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H]
  [IsTopologicalGroup H] [TopologicalSpace S] [DiscreteTopology S] [ContinuousSMul H S]
  (p : Ideal R) (q : Ideal S) [q.LiesOver p] [q.IsPrime]

theorem map_stabilizer_of_surjective_of_profinite
    (hf_surj : Function.Surjective f) (hf_ker : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    (stabilizer G q).map f = stabilizer G' p := by
  have : SMulCommClass H R S := kernel_smulCommClass f H hf_ker hf
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    ext x
    rw [SetLike.mem_coe, mem_stabilizer_iff] at hg
    simp_rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, q.over_def p, Ideal.mem_under,
      ← map_inv, hf, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hg]
  · intro g hg
    obtain ⟨g, rfl⟩ := hf_surj g
    have h : (g • q).under R = q.under R := by
      ext x
      rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hf,
        ← Ideal.mem_under, ← q.over_def p, map_inv,
        ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hg]
    obtain ⟨g', hg'⟩ :=
      Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := H) (g • q) q h
    refine ⟨(g' : G) * g, ?_, ?_⟩
    · change ((g' : G) * g) • q = q
      rw [mul_smul]
      exact hg'.symm
    · rw [map_mul, show f (g' : G) = 1 from hf_ker g'.property, one_mul]

theorem map_inertia_of_surjective_of_profinite
    (hf_surj : Function.Surjective f) (hf_ker : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    (q.inertia G).map f = p.inertia G' := by
  have hstab := (map_stabilizer_of_surjective_of_profinite f H p q hf_surj hf_ker hf).ge
  have : SMulCommClass H R S := kernel_smulCommClass f H hf_ker hf
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩ x
    change f g • x - x ∈ p
    rw [q.over_def p, Ideal.mem_under, map_sub, hf]
    exact hg (algebraMap R S x)
  · intro g hg
    obtain ⟨g, hgq, rfl⟩ := hstab (p.inertia_le_stabilizer hg)
    let s : stabilizer G q := ⟨g, hgq⟩
    have hbase : ∀ x : R, (s : G) • algebraMap R S x - algebraMap R S x ∈ q := by
      intro x
      have hx : f g • x - x ∈ p := hg x
      rw [q.over_def p, Ideal.mem_under, map_sub, hf] at hx
      exact hx
    obtain ⟨h, hh⟩ := exists_inertia_correction_of_profinite H p q s hbase
    refine ⟨(h : G)⁻¹ * (s : G), hh, ?_⟩
    change f ((h : G)⁻¹ * g) = f g
    rw [map_mul, map_inv, show f (h : G) = 1 from hf_ker h.property, inv_one, one_mul]

end Maps

end SchemeTheory

end

end Src_DotTwoQuotientInertiaPort08

section Src_DotTwoRationalDivision

open scoped TensorProduct nonZeroDivisors

namespace MerelRationalDivision

universe u v

theorem isDomainOfCentralIntLocalization {R B : Type*} [Ring R] [Ring B]
    [IsDomain R] [Module.IsTorsionFree ℤ R] (f : R →+* B)
    [IsLocalizedModule (nonZeroDivisors ℤ) f.toAddMonoidHom.toIntLinearMap] :
    IsDomain B := by
  let g : R →ₗ[ℤ] B := f.toAddMonoidHom.toIntLinearMap
  let _ : IsLocalizedModule (nonZeroDivisors ℤ) g := inferInstanceAs
    (IsLocalizedModule (nonZeroDivisors ℤ) f.toAddMonoidHom.toIntLinearMap)
  have hg : Function.Injective g :=
    (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors ℤ) g).2
      (fun s => (isRegular_iff_mem_nonZeroDivisors.mpr s.2).isSMulRegular)
  have hf : Function.Injective f := hg
  let _ : Nontrivial B := hf.nontrivial
  let _ : NoZeroDivisors B := by
    constructor
    intro x y hxy
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) g x
    obtain ⟨⟨b, t⟩, ht⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) g y
    have hs' : (s : ℤ) • x = f a := hs
    have ht' : (t : ℤ) • y = f b := ht
    have h : f (a * b) = 0 := calc
      f (a * b) = f a * f b := f.map_mul a b
      _ = ((s : ℤ) • x) * ((t : ℤ) • y) := by rw [hs', ht']
      _ = 0 := by rw [smul_mul_smul_comm, hxy, smul_zero]
    rcases mul_eq_zero.mp (hf (h.trans f.map_zero.symm)) with ha | hb
    · left
      apply IsLocalizedModule.smul_injective g s
      change (s : ℤ) • x = (s : ℤ) • (0 : B)
      rw [smul_zero, hs', ha, map_zero]
    · right
      apply IsLocalizedModule.smul_injective g t
      change (t : ℤ) • y = (t : ℤ) • (0 : B)
      rw [smul_zero, ht', hb, map_zero]
  exact NoZeroDivisors.to_isDomain B

theorem isDomainOfRationalBaseChange {R B : Type*} [Ring R] [Ring B] [Algebra ℚ B]
    [IsDomain R] [Module.IsTorsionFree ℤ R] (f : R →+* B)
    (hbc : IsBaseChange ℚ f.toAddMonoidHom.toIntLinearMap) : IsDomain B := by
  let _ : IsLocalizedModule (nonZeroDivisors ℤ) f.toAddMonoidHom.toIntLinearMap :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr hbc
  exact isDomainOfCentralIntLocalization f

theorem isDomainRatTensor (R : Type u) [Ring R] [IsDomain R] [Module.IsTorsionFree ℤ R] :
    IsDomain (ℚ ⊗[ℤ] R) := by
  let f : R →+* (ℚ ⊗[ℤ] R) := (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] _).toRingHom
  have hmap : f.toAddMonoidHom.toIntLinearMap = TensorProduct.mk ℤ ℚ R 1 := by
    apply LinearMap.ext
    intro r
    rfl
  apply isDomainOfRationalBaseChange f
  rw [hmap]
  exact TensorProduct.isBaseChange ℤ R ℚ

noncomputable abbrev divisionRingRatTensorOfRank (R : Type u) [Ring R] [IsDomain R]
    [Module.IsTorsionFree ℤ R] {n : ℕ}
    (hr : Module.rank ℚ (ℚ ⊗[ℤ] R) = (n : Cardinal)) :
    DivisionRing (ℚ ⊗[ℤ] R) := by
  letI := isDomainRatTensor R
  letI := Module.finite_of_rank_eq_nat hr
  exact divisionRingOfFiniteDimensional ℚ _

theorem isUnitRatTensorOfRank (R : Type u) [Ring R] [IsDomain R]
    [Module.IsTorsionFree ℤ R] {n : ℕ}
    (hr : Module.rank ℚ (ℚ ⊗[ℤ] R) = (n : Cardinal))
    {x : ℚ ⊗[ℤ] R} (hx : x ≠ 0) : IsUnit x := by
  let _ := isDomainRatTensor R
  let _ := Module.finite_of_rank_eq_nat hr
  exact FiniteDimensional.isUnit ℚ hx

theorem intTorsionFreeOfCharZeroDomain (R : Type u) [Ring R] [IsDomain R] [CharZero R] :
    Module.IsTorsionFree ℤ R := by
  constructor
  intro z hz x y hxy
  have hz0 : z ≠ 0 := isRegular_iff_ne_zero.mp hz
  have hcast : (z : R) ≠ 0 := Int.cast_ne_zero.mpr hz0
  exact (mul_right_inj' hcast).mp (by simpa only [zsmul_eq_mul] using hxy)

noncomputable abbrev divisionRingOfRationalBaseChangeOfRank {R : Type u} {B : Type v}
    [Ring R] [Ring B] [Algebra ℚ B] [IsDomain R] [Module.IsTorsionFree ℤ R]
    (f : R →+* B) (hbc : IsBaseChange ℚ f.toAddMonoidHom.toIntLinearMap) {n : ℕ}
    (hr : Module.rank ℚ B = (n : Cardinal)) : DivisionRing B := by
  letI := isDomainOfRationalBaseChange f hbc
  letI := Module.finite_of_rank_eq_nat hr
  exact divisionRingOfFiniteDimensional ℚ _

theorem divisionRingRatTensorOfRank_toRing (R : Type u) [Ring R] [IsDomain R]
    [Module.IsTorsionFree ℤ R] {n : ℕ}
    (hr : Module.rank ℚ (ℚ ⊗[ℤ] R) = (n : Cardinal)) :
    (divisionRingRatTensorOfRank R hr).toRing = (inferInstance : Ring (ℚ ⊗[ℤ] R)) := rfl

end MerelRationalDivision

end Src_DotTwoRationalDivision

section Src_DotTwoSeparatePolynomialGridDraft

open scoped BigOperators

namespace DotTwoSeparatePolynomialGrid

theorem exists_eval_eq_of_separately_polynomial (d n : ℕ)
    (f : (Fin n → ℤ) → ℚ)
    (h : ∀ (i : Fin n) (x : Fin n → ℤ), ∃ P : Polynomial ℚ,
      P.natDegree ≤ d ∧
        ∀ t : ℤ, P.eval (t : ℚ) = f (Function.update x i t)) :
    ∃ D : MvPolynomial (Fin n) ℚ,
      ∀ x : Fin n → ℤ, MvPolynomial.eval (fun i => (x i : ℚ)) D = f x := by
  classical
  induction n with
  | zero =>
    refine ⟨MvPolynomial.C (f (fun _ => 0)), fun x => ?_⟩
    have hx : x = (fun _ => 0) := funext (fun i => Fin.elim0 i)
    rw [MvPolynomial.eval_C, hx]
  | succ n ih =>
    let v : Fin (d + 1) → ℚ := fun j => (j.val : ℚ)
    have hv : Function.Injective v := fun _ _ he => Fin.ext (Nat.cast_injective he)
    have ht (j : Fin (d + 1)) : ∃ D : MvPolynomial (Fin n) ℚ,
        ∀ y : Fin n → ℤ, MvPolynomial.eval (fun i => (y i : ℚ)) D =
          f (Fin.cons (j.val : ℤ) y) := by
      apply ih
      intro i y
      obtain ⟨P, hd, he⟩ := h i.succ (Fin.cons (j.val : ℤ) y)
      exact ⟨P, hd, fun t => by simpa only [← Fin.cons_update] using he t⟩
    choose D hD using ht
    let Q : Polynomial (MvPolynomial (Fin n) ℚ) :=
      ∑ j : Fin (d + 1),
        Polynomial.C (D j) *
          (Lagrange.basis Finset.univ v j).map MvPolynomial.C
    let B : MvPolynomial (Fin (n + 1)) ℚ := (MvPolynomial.finSuccEquiv ℚ n).symm Q
    refine ⟨B, fun x => ?_⟩
    let t : ℤ := x 0
    let y : Fin n → ℤ := Fin.tail x
    let z : Fin n → ℚ := fun i => (y i : ℚ)
    have hhead : Fin.cons t y = x := Fin.cons_self_tail x
    have hx : (fun i => (x i : ℚ)) = Fin.cases (t : ℚ) z := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [t]
      · simp [z, y, Fin.tail]
    have hup (u : ℤ) : Function.update x 0 u = Fin.cons u y := by
      calc
        _ = Function.update (Fin.cons t y) 0 u := by rw [hhead]
        _ = _ := by rw [Fin.update_cons_zero]
    obtain ⟨P, hPd, hPe⟩ := h 0 x
    have hPdeg :
        P.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.mp hPd)
        (Nat.cast_lt.mpr (Nat.lt_succ_self d))
    have hp :
        P = Lagrange.interpolate Finset.univ v (fun j => f (Fin.cons (j.val : ℤ) y)) := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hv.injOn hPdeg ?_
      intro j _
      simpa only [v, Int.cast_natCast, hup] using hPe (j.val : ℤ)
    calc
      MvPolynomial.eval (fun i => (x i : ℚ)) B =
          MvPolynomial.eval z (Q.eval (MvPolynomial.C (t : ℚ))) := by
        rw [hx]
        simpa only [B, AlgEquiv.apply_symm_apply, MvPolynomial.eval_C] using
          (MvPolynomial.eval_polynomial_eval_finSuccEquiv (x := z)
            B (MvPolynomial.C (t : ℚ))).symm
      _ = (Lagrange.interpolate Finset.univ v
          (fun j => f (Fin.cons (j.val : ℤ) y))).eval (t : ℚ) := by
        simp only [Q, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply,
          map_sum, map_mul, MvPolynomial.eval_C, z, hD]
      _ = P.eval (t : ℚ) := by rw [← hp]
      _ = f x := by rw [hPe t, hup t, hhead]

theorem eq_of_eval_eq_on_progression {σ : Type*} (q : ℕ) (hq : 0 < q)
    {P Q : MvPolynomial σ ℚ}
    (he : ∀ x : σ → ℕ,
      MvPolynomial.eval (fun i => 1 + (q : ℚ) * (x i : ℚ)) P =
        MvPolynomial.eval (fun i => 1 + (q : ℚ) * (x i : ℚ)) Q) :
    P = Q := by
  classical
  let v : ℕ → ℚ := fun j => 1 + (q : ℚ) * (j : ℚ)
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hv : Function.Injective v := by
    intro a b hab
    exact Nat.cast_injective (mul_left_cancel₀ hq' (add_left_cancel hab))
  refine MvPolynomial.funext_set (fun _ : σ => Set.range v)
    (fun _ => Set.infinite_range_of_injective hv) ?_
  intro x hx
  have hmem (i : σ) : ∃ j : ℕ, v j = x i := hx i (Set.mem_univ i)
  choose y hy using hmem
  have hxy : (fun i => v (y i)) = x := funext hy
  rw [← hxy]
  exact he y

end DotTwoSeparatePolynomialGrid

end Src_DotTwoSeparatePolynomialGridDraft

section Src_DotTwoStacksHomogeneous

public noncomputable section

open Finset

namespace MvPolynomial

variable {σ : Type*} {R : Type*} [CommRing R]

theorem IsHomogeneous.eval_smul' [Finite σ] {P : MvPolynomial σ R} {N : ℕ} (hP : P.IsHomogeneous N)
    (c : R) (x : σ → R) : eval (c • x) P = c ^ N * eval x P := by
  rw [eval_eq, eval_eq, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = N := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hdeg]
  ring

theorem eq_zero_of_eval_intCast_eq_zero [Finite σ] {P : MvPolynomial σ ℚ}
    (h : ∀ c : σ → ℤ, eval (fun i => (c i : ℚ)) P = 0) : P = 0 := by
  classical
  refine eq_zero_of_eval_zero_at_prod_finset P
    (fun _ => (range (P.totalDegree + 1)).image (fun n : ℕ => (n : ℚ))) (fun i => ?_) ?_
  · rw [card_image_of_injective _ Nat.cast_injective, card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree P i)
  · intro x hx
    choose n _ hn using fun i => mem_image.mp (hx i)
    have : x = fun i => ((n i : ℤ) : ℚ) := by funext i; rw [← hn i]; simp
    rw [this]
    exact h fun i => (n i : ℤ)

theorem isHomogeneous_of_eval_intCast_mul [Finite σ] {P : MvPolynomial σ ℚ} {N : ℕ}
    (h : ∀ (m : ℤ) (c : σ → ℤ),
      eval (fun i => ((m * c i : ℤ) : ℚ)) P = (m : ℚ) ^ N * eval (fun i => (c i : ℚ)) P) :
    P.IsHomogeneous N := by
  classical
  set T := P.totalDegree
  have hout : ∀ d, d ∉ range (T + 1) → homogeneousComponent d P = 0 := fun d hd =>
    homogeneousComponent_eq_zero d P (by simp at hd; omega)
  have hvan : ∀ d, d ≠ N → ∀ c : σ → ℤ,
      eval (fun i => (c i : ℚ)) (homogeneousComponent d P) = 0 := by
    intro d hd c
    let Q : Polynomial ℚ :=
      ∑ e ∈ range (T + 1), Polynomial.C (eval (fun i => (c i : ℚ)) (homogeneousComponent e P)) *
        Polynomial.X ^ e - Polynomial.C (eval (fun i => (c i : ℚ)) P) * Polynomial.X ^ N
    have hQ : ∀ m : ℤ, Q.eval (m : ℚ) = 0 := by
      intro m
      have h1 : eval (fun i => ((m * c i : ℤ) : ℚ)) P =
          ∑ e ∈ range (T + 1),
            (m : ℚ) ^ e * eval (fun i => (c i : ℚ)) (homogeneousComponent e P) := by
        conv_lhs => rw [← sum_homogeneousComponent P]
        rw [map_sum]
        refine sum_congr rfl fun e _ => ?_
        have : (fun i => ((m * c i : ℤ) : ℚ)) = (m : ℚ) • fun i => (c i : ℚ) := by
          funext i; simp
        rw [this, (homogeneousComponent_isHomogeneous e P).eval_smul']
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_zero, mul_comm (eval _ P), ← h m c, h1]
      exact sum_congr rfl fun e _ => mul_comm _ _
    have hQ0 : Q = 0 := by
      refine Polynomial.eq_of_infinite_eval_eq Q 0 ?_
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℤ => (m : ℚ)) Int.cast_injective ?_
      intro m
      simp [hQ m]
    by_cases hdT : d ∈ range (T + 1)
    · have hc := congrArg (fun F : Polynomial ℚ => F.coeff d) hQ0
      simp only [Q, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
      rw [sum_eq_single d (fun e _ he => by simp [Ne.symm he]) (fun h' => absurd hdT h'),
        ite_eq_left rfl, ite_eq_right hd, mul_zero, sub_zero, mul_one] at hc
      exact hc
    · rw [hout d hdT]
      simp
  have hzero : ∀ d, d ≠ N → homogeneousComponent d P = 0 := fun d hd =>
    eq_zero_of_eval_intCast_eq_zero (hvan d hd)
  have hP : P = homogeneousComponent N P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    exact sum_eq_single N (fun d _ hd => hzero d hd) (hout N)
  rw [hP]
  exact homogeneousComponent_isHomogeneous N P

end MvPolynomial

end

end Src_DotTwoStacksHomogeneous

section Src_DotTwoTamePort001

noncomputable section

namespace RamificationTheory.HilbertRamification.DiscreteValuationRing

open IsLocalRing

universe u v

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (G : Type v) [Group G] [MulSemiringAction G R]

def uniformizerRatioUnit (π : R) (hπ : Irreducible π) (g : G) : Rˣ :=
  (IsDiscreteValuationRing.associated_of_irreducible R hπ
    (hπ.map (MulDistribMulAction.toMulEquiv R g))).choose

theorem uniformizerRatioUnit_spec (π : R) (hπ : Irreducible π) (g : G) :
    π * (uniformizerRatioUnit R G π hπ g : R) = g • π :=
  (IsDiscreteValuationRing.associated_of_irreducible R hπ
    (hπ.map (MulDistribMulAction.toMulEquiv R g))).choose_spec

theorem uniformizerRatioUnit_one (π : R) (hπ : Irreducible π) :
    uniformizerRatioUnit R G π hπ (1 : G) = 1 := by
  apply Units.ext
  apply mul_left_cancel₀ hπ.ne_zero
  rw [uniformizerRatioUnit_spec]
  exact (one_smul G π).trans (mul_one π).symm

theorem uniformizerRatioUnit_mul (π : R) (hπ : Irreducible π) (g h : G) :
    uniformizerRatioUnit R G π hπ (g * h) =
      uniformizerRatioUnit R G π hπ g *
        Units.map (MulSemiringAction.toRingHom G R g).toMonoidHom
          (uniformizerRatioUnit R G π hπ h) := by
  apply Units.ext
  apply mul_left_cancel₀ hπ.ne_zero
  change π * (uniformizerRatioUnit R G π hπ (g * h) : R) =
    π * ((uniformizerRatioUnit R G π hπ g : R) *
      (g • (uniformizerRatioUnit R G π hπ h : R)))
  rw [uniformizerRatioUnit_spec, mul_smul,
    ← uniformizerRatioUnit_spec R G π hπ h, smul_mul',
    ← uniformizerRatioUnit_spec R G π hπ g, mul_assoc]

theorem uniformizerRatioUnit_change (π π' : R)
    (hπ : Irreducible π) (hπ' : Irreducible π')
    (a : Rˣ) (ha : π' = π * (a : R)) (g : G) :
    uniformizerRatioUnit R G π' hπ' g * a =
      uniformizerRatioUnit R G π hπ g *
        Units.map (MulSemiringAction.toRingHom G R g).toMonoidHom a := by
  apply Units.ext
  apply mul_left_cancel₀ hπ.ne_zero
  change π * ((uniformizerRatioUnit R G π' hπ' g : R) * (a : R)) =
    π * ((uniformizerRatioUnit R G π hπ g : R) * (g • (a : R)))
  calc
    _ = (π * (a : R)) * (uniformizerRatioUnit R G π' hπ' g : R) := by
      rw [mul_assoc, mul_comm (a : R)]
    _ = g • π' := by rw [← ha, uniformizerRatioUnit_spec]
    _ = (g • π) * (g • (a : R)) := by rw [ha, smul_mul']
    _ = _ := by rw [← uniformizerRatioUnit_spec R G π hπ g, mul_assoc]

theorem inertia_residue_fixed
    (σ : (maximalIdeal R).inertia G) (x : R) :
    residue R ((σ : G) • x) = residue R x := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (residue_eq_zero_iff _).mpr (σ.property x)

theorem inertia_residueUnits_fixed
    (σ : (maximalIdeal R).inertia G) (a : Rˣ) :
    Units.map (residue R).toMonoidHom
        (Units.map (MulSemiringAction.toRingHom G R (σ : G)).toMonoidHom a) =
      Units.map (residue R).toMonoidHom a := by
  apply Units.ext
  exact inertia_residue_fixed R G σ (a : R)

def inertiaUniformizerCharacter (π : R) (hπ : Irreducible π) :
    (maximalIdeal R).inertia G →* (ResidueField R)ˣ where
  toFun σ := Units.map (residue R).toMonoidHom
    (uniformizerRatioUnit R G π hπ (σ : G))
  map_one' := by
    rw [Subgroup.coe_one, uniformizerRatioUnit_one, map_one]
  map_mul' σ τ := by
    rw [Subgroup.coe_mul, uniformizerRatioUnit_mul, map_mul,
      inertia_residueUnits_fixed]

theorem inertiaUniformizerCharacter_eq
    (π π' : R) (hπ : Irreducible π) (hπ' : Irreducible π') :
    inertiaUniformizerCharacter R G π hπ = inertiaUniformizerCharacter R G π' hπ' := by
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.associated_of_irreducible R hπ hπ'
  apply MonoidHom.ext
  intro σ
  have hc := uniformizerRatioUnit_change R G π π' hπ hπ' a ha.symm (σ : G)
  have hr := congrArg (Units.map (residue R).toMonoidHom) hc
  rw [map_mul, map_mul, inertia_residueUnits_fixed] at hr
  exact (mul_right_cancel hr).symm

def inertiaResidueCharacter :
    (maximalIdeal R).inertia G →* (ResidueField R)ˣ :=
  inertiaUniformizerCharacter R G
    (IsDiscreteValuationRing.exists_irreducible R).choose
    (IsDiscreteValuationRing.exists_irreducible R).choose_spec

theorem inertiaResidueCharacter_eq_uniformizer (π : R) (hπ : Irreducible π) :
    inertiaResidueCharacter R G = inertiaUniformizerCharacter R G π hπ :=
  inertiaUniformizerCharacter_eq R G
    (IsDiscreteValuationRing.exists_irreducible R).choose π
    (IsDiscreteValuationRing.exists_irreducible R).choose_spec hπ

end RamificationTheory.HilbertRamification.DiscreteValuationRing

end

end Src_DotTwoTamePort001

section Src_DotTwoTamePort038

namespace ProCGroups

universe u

variable (M : Type u) [AddCommGroup M]

def torsionLevel (n : ℕ+) : AddSubgroup M where
  carrier := {x : M | (n : ℕ) • x = 0}
  zero_mem' := nsmul_zero (n : ℕ); add_mem' := by
    intro x y hx hy
    change (n : ℕ) • (x + y) = 0
    rw [nsmul_add, hx, hy, zero_add]
  neg_mem' := by
    intro x hx
    change (n : ℕ) • (-x) = 0
    rw [smul_neg, hx, neg_zero]

def torsionTransition (n m : ℕ+) : torsionLevel M (n * m) →+ torsionLevel M n where
  toFun x := ⟨(m : ℕ) • x.val, by
    change (n : ℕ) • ((m : ℕ) • x.val) = 0
    rw [← mul_nsmul, Nat.mul_comm]
    exact x.property⟩
  map_zero' := by
    apply Subtype.ext
    exact nsmul_zero (m : ℕ)
  map_add' := by
    intro x y
    apply Subtype.ext
    exact nsmul_add x.val y.val (m : ℕ)

def compatibleTorsionFamilies : AddSubgroup (∀ n : ℕ+, torsionLevel M n) where
  carrier := {x | ∀ n m : ℕ+, torsionTransition M n m (x (n * m)) = x n}; add_mem' := by
    intro x y hx hy n m
    change torsionTransition M n m (x (n * m) + y (n * m)) = x n + y n
    rw [map_add, hx n m, hy n m]
  zero_mem' := by
    intro n m
    exact (torsionTransition M n m).map_zero
  neg_mem' := by
    intro x hx n m
    change torsionTransition M n m (-x (n * m)) = -x n
    rw [map_neg, hx n m]

def FullTateModule : Type u := ↥(compatibleTorsionFamilies M)

namespace FullTateModule

instance : AddCommGroup (FullTateModule M) :=
  inferInstanceAs (AddCommGroup ↥(compatibleTorsionFamilies M))

def projection (n : ℕ+) : FullTateModule M →+ torsionLevel M n where
  toFun x := x.val n
  map_zero' := rfl
  map_add' _ _ := rfl

def evaluation (n : ℕ+) : FullTateModule M →+ M :=
  (torsionLevel M n).subtype.comp (projection M n)

variable {M}

theorem ext {x y : FullTateModule M}
    (h : ∀ n : ℕ+, evaluation M n x = evaluation M n y) : x = y := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  exact h n

theorem ext_iff {x y : FullTateModule M} :
    x = y ↔ ∀ n : ℕ+, evaluation M n x = evaluation M n y :=
  ⟨fun h _ => h ▸ rfl, ext⟩

theorem evaluation_annihilated (x : FullTateModule M) (n : ℕ+) :
    (n : ℕ) • evaluation M n x = 0 :=
  (projection M n x).property

theorem evaluation_compatible (x : FullTateModule M) (n m : ℕ+) :
    (m : ℕ) • evaluation M (n * m) x = evaluation M n x :=
  congrArg (fun z : torsionLevel M n => z.val) (x.property n m)

theorem eq_zero_of_nsmul_eq_zero (x : FullTateModule M) {n : ℕ}
    (hn : 0 < n) (hx : n • x = 0) : x = 0 := by
  apply ext
  intro k
  let np : ℕ+ := ⟨n, hn⟩
  have hCoordinate : n • evaluation M (k * np) x = 0 := by
    have h := congrArg (evaluation M (k * np)) hx
    rw [map_nsmul, map_zero] at h
    exact h
  rw [map_zero]
  exact (evaluation_compatible x k np).symm.trans hCoordinate

instance : IsAddTorsionFree (FullTateModule M) where
  eq_of_nsmul_eq_nsmul_of_addCommute := by
    intro n hn x y _ hxy
    change n • x = n • y at hxy
    apply sub_eq_zero.mp
    apply eq_zero_of_nsmul_eq_zero (x - y) (Nat.pos_of_ne_zero hn)
    rw [nsmul_sub, hxy, sub_self]

variable (M)

abbrev torsionLevelTopology (n : ℕ+) : TopologicalSpace (torsionLevel M n) := ⊥

private local instance s5TLT (n : ℕ+) : TopologicalSpace (torsionLevel M n) :=
  torsionLevelTopology M n

local instance (n : ℕ+) : DiscreteTopology (torsionLevel M n) := ⟨rfl⟩

instance : TopologicalSpace (FullTateModule M) :=
  inferInstanceAs (TopologicalSpace ↥(compatibleTorsionFamilies M))

instance : IsTopologicalAddGroup (FullTateModule M) :=
  inferInstanceAs (IsTopologicalAddGroup ↥(compatibleTorsionFamilies M))

instance : T2Space (FullTateModule M) :=
  inferInstanceAs (T2Space ↥(compatibleTorsionFamilies M))

instance : TotallyDisconnectedSpace (FullTateModule M) :=
  inferInstanceAs (TotallyDisconnectedSpace ↥(compatibleTorsionFamilies M))

theorem continuous_projection (n : ℕ+) : Continuous (projection M n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem isClosed_compatibleTorsionFamilies :
    IsClosed (compatibleTorsionFamilies M : Set (∀ n : ℕ+, torsionLevel M n)) := by
  change IsClosed {x : ∀ n : ℕ+, torsionLevel M n |
    ∀ n m : ℕ+, torsionTransition M n m (x (n * m)) = x n}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun m => ?_
  exact isClosed_eq
    ((continuous_of_discreteTopology : Continuous (torsionTransition M n m)).comp
      (continuous_apply (n * m))) (continuous_apply n)

instance [∀ n : ℕ+, Finite (torsionLevel M n)] : CompactSpace (FullTateModule M) :=
  (isClosed_compatibleTorsionFamilies M).isClosedEmbedding_subtypeVal.compactSpace

end FullTateModule

end ProCGroups

end Src_DotTwoTamePort038

section Src_DotTwoTatePrimePowerCore

universe u v

def TateModule (p : ℕ) (M : Type u) [AddCommGroup M] : AddSubgroup (ℕ → M) where
  carrier := {x | ∀ n, ((p ^ n : ℕ) : ℤ) • x n = 0 ∧ ((p : ℕ) : ℤ) • x (n + 1) = x n}; add_mem' := fun {x y} hx hy n =>
    ⟨by rw [Pi.add_apply, smul_add, (hx n).1, (hy n).1, add_zero],
     by rw [Pi.add_apply, Pi.add_apply, smul_add, (hx n).2, (hy n).2]⟩
  zero_mem' := fun n => ⟨smul_zero _, by rw [Pi.zero_apply, Pi.zero_apply, smul_zero]⟩
  neg_mem' := fun {x} hx n =>
    ⟨by rw [Pi.neg_apply, smul_neg, (hx n).1, neg_zero],
     by rw [Pi.neg_apply, Pi.neg_apply, smul_neg, (hx n).2]⟩

namespace TateModule

variable {p : ℕ} {M : Type u} [AddCommGroup M]

theorem torsion (x : TateModule p M) (n : ℕ) : ((p ^ n : ℕ) : ℤ) • (x : ℕ → M) n = 0 := (x.2 n).1

theorem compat (x : TateModule p M) (n : ℕ) : ((p : ℕ) : ℤ) • (x : ℕ → M) (n + 1) = (x : ℕ → M) n :=
  (x.2 n).2
@[simp] theorem coe_add (x y : TateModule p M) : ((x + y : TateModule p M) : ℕ → M) = x + y := rfl
@[simp] theorem coe_zero : ((0 : TateModule p M) : ℕ → M) = 0 := rfl
@[simp] theorem coe_neg (x : TateModule p M) : ((-x : TateModule p M) : ℕ → M) = -x := rfl
@[simp] theorem coe_sub (x y : TateModule p M) : ((x - y : TateModule p M) : ℕ → M) = x - y := rfl
theorem natCast_smul_eq_mod {n c : ℕ} {m : M} (hm : ((p ^ n : ℕ) : ℤ) • m = 0) :
    (c : ℤ) • m = ((c % p ^ n : ℕ) : ℤ) • m := by
  conv_lhs => rw [← Nat.div_add_mod c (p ^ n)]
  rw [Nat.cast_add, add_smul, Nat.cast_mul, mul_comm, mul_smul, hm, smul_zero, zero_add]

theorem natCast_smul_eq_of_zmod_eq {n c d : ℕ} {m : M} (hm : ((p ^ n : ℕ) : ℤ) • m = 0)
    (h : (c : ZMod (p ^ n)) = d) : (c : ℤ) • m = (d : ℤ) • m := by
  rw [natCast_smul_eq_mod hm, natCast_smul_eq_mod (c := d) hm,
    (ZMod.natCast_eq_natCast_iff' c d _).1 h]

section Padic

variable [Fact p.Prime]

theorem toZModPow_eq_appr (n : ℕ) (a : ℤ_[p]) :
    PadicInt.toZModPow n a = (a.appr n : ZMod (p ^ n)) := rfl

theorem appr_succ_smul_eq (a : ℤ_[p]) (x : TateModule p M) (n : ℕ) :
    ((a.appr (n + 1) : ℕ) : ℤ) • (x : ℕ → M) n = ((a.appr n : ℕ) : ℤ) • (x : ℕ → M) n := by
  refine natCast_smul_eq_of_zmod_eq (torsion x n) ?_
  rw [← toZModPow_eq_appr, ← PadicInt.zmod_cast_comp_toZModPow n (n + 1) n.le_succ,
    RingHom.comp_apply,
    toZModPow_eq_appr, ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow p n.le_succ)]

noncomputable instance instSMul : SMul ℤ_[p] (TateModule p M) :=
  ⟨fun a x => ⟨fun n => ((a.appr n : ℕ) : ℤ) • (x : ℕ → M) n, fun n =>
    ⟨by rw [smul_comm, torsion, smul_zero], by rw [smul_comm, compat, appr_succ_smul_eq]⟩⟩⟩

@[simp] theorem smul_apply (a : ℤ_[p]) (x : TateModule p M) (n : ℕ) :
    ((a • x : TateModule p M) : ℕ → M) n = ((a.appr n : ℕ) : ℤ) • (x : ℕ → M) n := rfl

noncomputable instance instModule : Module ℤ_[p] (TateModule p M) where
  one_smul x := by
    refine Subtype.ext (funext fun n => ?_)
    rw [smul_apply]
    have h : (((1 : ℤ_[p]).appr n : ℕ) : ZMod (p ^ n)) = ((1 : ℕ) : ZMod (p ^ n)) := by
      rw [← toZModPow_eq_appr, map_one, Nat.cast_one]
    rw [natCast_smul_eq_of_zmod_eq (torsion x n) h, Nat.cast_one, one_smul]
  mul_smul a b x := by
    refine Subtype.ext (funext fun n => ?_)
    rw [smul_apply, smul_apply, smul_apply, smul_smul, ← Nat.cast_mul]
    refine natCast_smul_eq_of_zmod_eq (torsion x n) ?_
    rw [← toZModPow_eq_appr, map_mul, toZModPow_eq_appr, toZModPow_eq_appr, Nat.cast_mul]
  smul_zero a := Subtype.ext (funext fun n => by
    rw [smul_apply, coe_zero, Pi.zero_apply, smul_zero])
  smul_add a x y := Subtype.ext (funext fun n => by
    rw [smul_apply, coe_add, Pi.add_apply, smul_add, coe_add, Pi.add_apply, smul_apply, smul_apply]); add_smul a b x := by
    refine Subtype.ext (funext fun n => ?_)
    rw [smul_apply, coe_add, Pi.add_apply, smul_apply, smul_apply, ← add_smul, ← Nat.cast_add]
    refine natCast_smul_eq_of_zmod_eq (torsion x n) ?_
    rw [← toZModPow_eq_appr, map_add, toZModPow_eq_appr, toZModPow_eq_appr, Nat.cast_add]
  zero_smul x := by
    refine Subtype.ext (funext fun n => ?_)
    rw [smul_apply, coe_zero, Pi.zero_apply]
    have h : (((0 : ℤ_[p]).appr n : ℕ) : ZMod (p ^ n)) = ((0 : ℕ) : ZMod (p ^ n)) := by
      rw [← toZModPow_eq_appr, map_zero, Nat.cast_zero]
    rw [natCast_smul_eq_of_zmod_eq (torsion x n) h, Nat.cast_zero, zero_smul]

end Padic

end TateModule

namespace TateModule

variable (p : ℕ) [Fact p.Prime] {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]

def map (f : M →+ N) : TateModule p M →ₗ[ℤ_[p]] TateModule p N where
  toFun x := ⟨fun n => f ((x : ℕ → M) n), fun n =>
    ⟨by rw [← map_zsmul, torsion, map_zero],
      by rw [← map_zsmul, compat]⟩⟩
  map_add' x y := Subtype.ext (funext fun n => f.map_add _ _)
  map_smul' a x := Subtype.ext (funext fun n =>
    map_zsmul f (((a.appr n : ℕ) : ℤ)) ((x : ℕ → M) n))

@[simp] theorem map_apply (f : M →+ N) (x : TateModule p M) (n : ℕ) :
    ((map p f x : TateModule p N) : ℕ → N) n = f ((x : ℕ → M) n) := rfl

def congr (e : M ≃+ N) : TateModule p M ≃ₗ[ℤ_[p]] TateModule p N :=
  { map p e.toAddMonoidHom with
    invFun := map p e.symm.toAddMonoidHom
    left_inv := fun x => Subtype.ext (funext fun n => e.symm_apply_apply ((x : ℕ → M) n))
    right_inv := fun x => Subtype.ext (funext fun n => e.apply_symm_apply ((x : ℕ → N) n)) }

end TateModule

end Src_DotTwoTatePrimePowerCore

section Src_DotTwoTorusNYLL05

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GroupSchemes

variable {S : Scheme.{u}} {X Y : Over S}

theorem hom_ext_geometricPoints [IsReduced X.left] [IsSeparated Y.hom]
    (f g : X ⟶ Y)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (a : Spec (CommRingCat.of Ω) ⟶ S) (x : Over.mk a ⟶ X), x ≫ f = x ≫ g) :
    f = g := by
  apply Over.OverMorphism.ext
  apply ext_of_fromSpecResidueField_eq f.left g.left Y.hom Set.univ dense_univ
  · intro x _
    let Ω := AlgebraicClosure (X.left.residueField x)
    let j : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (X.left.residueField x)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (X.left.residueField x) Ω))
    have : Surjective j := by
      constructor
      intro y
      exact ⟨default, Subsingleton.elim _ _⟩
    let p := X.left.fromSpecResidueField x
    have hp : (p ≫ f.left) ≫ Y.hom = (p ≫ g.left) ≫ Y.hom := by
      rw [Category.assoc, Category.assoc, f.w, g.w]
    apply ext_of_isDominant_of_isSeparated Y.hom hp j
    have he := congrArg Over.Hom.left
      (h Ω (j ≫ p ≫ X.hom)
        (Over.homMk (j ≫ p) (Category.assoc j p X.hom)))
    exact (Category.assoc j p f.left).symm.trans
      (he.trans (Category.assoc j p g.left))
  · exact f.w.trans g.w.symm

variable {K : Type u} [Field K]
  (G H : CommGrp (Over (Spec (CommRingCat.of K))))

theorem isMonHom_of_geometricPoints [IsReduced (G.X ⊗ G.X).left] [IsSeparated H.X.hom]
    (f : G.X ⟶ H.X)
    (hmul : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (a : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K))
      (x y : Over.mk a ⟶ G.X), (x * y) ≫ f = (x ≫ f) * (y ≫ f)) :
    IsMonHom f := by
  have hone (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (a : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K)) :
      (1 : Over.mk a ⟶ G.X) ≫ f = 1 := by
    have h := hmul Ω a 1 1
    rw [one_mul] at h
    exact (mul_left_cancel (show
      ((1 : Over.mk a ⟶ G.X) ≫ f) * 1 =
        ((1 : Over.mk a ⟶ G.X) ≫ f) * ((1 : Over.mk a ⟶ G.X) ≫ f) from
          (mul_one _).trans h)).symm
  have : IsReduced (𝟙_ (Over (Spec (CommRingCat.of K)))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of K)))
  constructor
  · apply hom_ext_geometricPoints
    intro Ω _ _ a x
    rw [show x = toUnit (Over.mk a) from toUnit_unique _ _]
    simpa only [Hom.one_def, Category.assoc] using hone Ω a
  · apply hom_ext_geometricPoints
    intro Ω _ _ a x
    have h := hmul Ω a (x ≫ fst G.X G.X) (x ≫ snd G.X G.X)
    simp only [Hom.mul_def] at h
    rw [← lift_map (x ≫ fst G.X G.X) (x ≫ snd G.X G.X) f f,
      lift_comp_fst_snd] at h
    simpa only [Category.assoc] using h

theorem isMonHom_of_algebraicGeometricPoints
    [IsReduced (G.X ⊗ G.X).left] [IsSeparated H.X.hom] (f : G.X ⟶ H.X)
    (hmul : ∀ (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
      (x y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ G.X),
      (x * y) ≫ f = (x ≫ f) * (y ≫ f)) : IsMonHom f := by
  apply isMonHom_of_geometricPoints G H f
  intro Ω _ _ a x y
  let : Algebra K Ω := (Spec.preimage a).hom.toAlgebra
  have ha : Spec.map (CommRingCat.ofHom (algebraMap K Ω)) = a := Spec.map_preimage a
  have h := hmul Ω
  rw [ha] at h
  exact h x y

def homOfGeometricPoints [IsReduced (G.X ⊗ G.X).left] [IsSeparated H.X.hom]
    (f : G.X ⟶ H.X)
    (hmul : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (a : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K))
      (x y : Over.mk a ⟶ G.X), (x * y) ≫ f = (x ≫ f) * (y ≫ f)) : G ⟶ H := by
  have := isMonHom_of_geometricPoints G H f hmul
  exact InducedCategory.homMk (Grp.homMk f)

theorem homOfGeometricPoints_hom [IsReduced (G.X ⊗ G.X).left] [IsSeparated H.X.hom]
    (f : G.X ⟶ H.X)
    (hmul : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (a : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K))
      (x y : Over.mk a ⟶ G.X), (x * y) ≫ f = (x ≫ f) * (y ≫ f)) :
    (homOfGeometricPoints G H f hmul).hom.hom.hom = f := rfl

end AlgebraicGeometry.GroupSchemes

end

end Src_DotTwoTorusNYLL05

section Src_DotTwoTorusNYLL06

noncomputable section

open scoped TensorProduct

namespace Algebra.Etale
end Etale
end Algebra
section
open Algebra Algebra.Etale
private theorem Algebra.Etale.isReduced_of_field
    {K B : Type*} [Field K] [CommRing B] [Algebra K B] [Algebra.Etale K B] :
    IsReduced B := by
  have : Algebra.FormallyUnramified K B :=
    ((Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth).mp
      Algebra.Etale.formallyEtale).1
  have : Algebra.EssFiniteType K B := inferInstance
  exact Algebra.FormallyUnramified.isReduced_of_field K B
end

theorem Algebra.Etale.isReduced_of_isDomain
    {R B : Type*} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B] [Algebra.Etale R B] :
    IsReduced B := by
  let K := FractionRing R
  have : Algebra.Etale K (TensorProduct R K B) := inferInstance
  have : IsReduced (TensorProduct R K B) := Algebra.Etale.isReduced_of_field (K := K)
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : B →ₐ[R] TensorProduct R K B) := by
    have hRK : Function.Injective (Algebra.linearMap R K) := IsFractionRing.injective R K
    have hrT : Function.Injective (LinearMap.rTensor B (Algebra.linearMap R K)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap R K) hRK
    intro b₁ b₂ hb
    have key : ∀ b : B, (Algebra.TensorProduct.includeRight : B →ₐ[R] _) b
        = LinearMap.rTensor B (Algebra.linearMap R K) (1 ⊗ₜ[R] b) := by
      intro b
      simp only [Algebra.TensorProduct.includeRight_apply, LinearMap.rTensor_tmul,
        Algebra.linearMap_apply, map_one]
    rw [key, key] at hb
    simpa only [TensorProduct.lid_tmul, one_smul] using
      congrArg (TensorProduct.lid R B) (hrT hb)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[R] TensorProduct R K B) hinj

namespace Algebra.Smooth

end Smooth
end Algebra
section
open Algebra Algebra.Smooth
theorem Algebra.Smooth.isReduced_of_field
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Algebra.Smooth K A] :
    IsReduced A := by
  have hfp : Algebra.FinitePresentation K A := Algebra.Smooth.finitePresentation
  constructor
  intro a ha
  set J : Ideal A := (Ideal.span {a}).annihilator with hJ
  suffices h1 : (1 : A) ∈ J by
    have := (Submodule.mem_annihilator_span_singleton a 1).mp h1
    simpa only [one_smul] using this
  by_contra h1
  have hJne : J ≠ ⊤ := fun h => h1 (h ▸ Submodule.mem_top)
  obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal J hJne
  have : m.IsPrime := hm.isPrime
  have hsa : Algebra.IsSmoothAt K m := by
    have : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus K A := by
      rw [(Algebra.smoothLocus_eq_univ_iff).mpr Algebra.Smooth.formallySmooth]
      exact Set.mem_univ _
    exact this
  have := hsa
  obtain ⟨f, hfm, n, _, hST, hse⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (S := A) (p := m)
  have : Algebra.Etale (MvPolynomial (Fin n) K) (Localization.Away f) := inferInstance
  have hAf : IsReduced (Localization.Away f) :=
    Algebra.Etale.isReduced_of_isDomain (R := MvPolynomial (Fin n) K)
  have hzero : algebraMap A (Localization.Away f) a = 0 :=
    (ha.map (algebraMap A (Localization.Away f))).eq_zero
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ a).mp hzero
  have hfk : f ^ k ∈ J := by
    rw [hJ, Submodule.mem_annihilator_span_singleton]
    rw [smul_eq_mul, hk]
  exact hfm (hm.isPrime.mem_of_pow_mem k (hsub hfk))
end

end

end Src_DotTwoTorusNYLL06
