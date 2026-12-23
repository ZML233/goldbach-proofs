import Conjectures.JoshiAbc.AlpogeAbelianFinitelyManyBadPlaces.Model
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Regular.SMul
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.SuccPred
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.Ext
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.JacobsonSpace

section Src_DotTwoAlpogeCofinitePrimeSupportDraft

open IsDedekindDomain
open scoped NumberField

namespace DotTwoMerel.AlpogeCofinitePrimeSupportDraft

theorem finite_exception_places
    {L : Type} [Field L] [NumberField L] (a : 𝓞 L) (ha : a ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    {P : HeightOneSpectrum (𝓞 L) | a ∈ P.asIdeal ∨ (ℓ : 𝓞 L) ∈ P.asIdeal}.Finite :=
  (AbelianBadPlaces.finite_places_containing a ha).union
    (AbelianBadPlaces.finite_places_containing (ℓ : 𝓞 L) (Nat.cast_ne_zero.mpr hℓ))

theorem exists_prime_residue_characteristic
    {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 L) ∈ P.asIdeal := by
  letI : P.asIdeal.IsMaximal := P.isMaximal
  let k := (𝓞 L) ⧸ P.asIdeal
  letI : Field k := Ideal.Quotient.field P.asIdeal
  letI : Finite k := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  refine ⟨p, hp, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_natCast]
  exact CharP.cast_eq_zero k p

end DotTwoMerel.AlpogeCofinitePrimeSupportDraft

end Src_DotTwoAlpogeCofinitePrimeSupportDraft

section Src_DotTwoIdentityNYLL02

section ProofImplementation

namespace AlgebraicCurves.Geometry.Curves.Proofs.GeometricallyIrreducible_geometricallyConnected

universe u

open CategoryTheory AlgebraicGeometry

end GeometricallyIrreducible_geometricallyConnected
end Proofs
end Curves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Curves AlgebraicCurves.Geometry.Curves.Proofs AlgebraicCurves.Geometry.Curves.Proofs.GeometricallyIrreducible_geometricallyConnected
universe u
open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected {X Y :
    Scheme.{u}} (f : X ⟶ Y)
    [GeometricallyIrreducible f] : GeometricallyConnected f := by
  refine ⟨?_⟩
  have h := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f)
  rw [geometrically_eq_universally] at h ⊢
  refine MorphismProperty.universally_mono ?_ _ h
  intro X' Y' g hg hI hS
  have : IrreducibleSpace X' := hg hI hS
  infer_instance
end
end ProofImplementation

end Src_DotTwoIdentityNYLL02

section Src_DotTwoNYLLUFD02

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs.isSMulRegular_iff_of_free

end isSMulRegular_iff_of_free
end Proofs
end Algebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.Algebra AlgebraicCurves.Foundations.Algebra.Proofs AlgebraicCurves.Foundations.Algebra.Proofs.isSMulRegular_iff_of_free
theorem isSMulRegular_iff_of_free {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Nontrivial M] {r : R} :
    IsSMulRegular M r ↔ IsSMulRegular R r := by
  let I := Module.Free.ChooseBasisIndex R M
  let b : Module.Basis I R M := Module.Free.chooseBasis R M
  constructor
  · intro H m n h
    have i : I := Nonempty.some inferInstance
    have := @H (m • b i) (n • b i) (by
      change r • (m • b i) = r • (n • b i)
      rw [← mul_smul, ← mul_smul]
      exact congrArg (fun a : R => a • b i) h)
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single_one,
      Finsupp.single_eq_same] using congr(b.repr $this i)
  · intro H m n h
    apply b.repr.injective
    ext i
    replace h := congr(b.repr $h i)
    simp only [map_smul] at h
    exact H h
end
end ProofImplementation

end Src_DotTwoNYLLUFD02

section Src_DotTwoNaturalFamily

open CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel

universe v u

def NaturalPointFamily {C : Type u} [Category.{v} C] (B X : C) :=
  { F : ∀ T : C, (T ⟶ B) → (T ⟶ X) → (T ⟶ X) //
    ∀ (T U : C) (a : T ⟶ U) (p : U ⟶ B) (x : U ⟶ X),
    a ≫ F U p x = F T (a ≫ p) (a ≫ x) }

noncomputable def naturalPointFamilyEquiv {C : Type u} [Category.{v} C]
    (B X : C) [HasBinaryProduct B X] :
    NaturalPointFamily B X ≃ ((B ⨯ X) ⟶ X) where
  toFun F := F.1 (B ⨯ X) prod.fst prod.snd
  invFun f := ⟨fun _ p x => prod.lift p x ≫ f, by
    intro T U a p x
    rw [← Category.assoc]
    have h : a ≫ prod.lift p x = prod.lift (a ≫ p) (a ≫ x) := by
      apply prod.hom_ext <;> simp
    rw [h]⟩
  left_inv F := by
    apply Subtype.ext
    funext T p x
    simpa using F.2 T (B ⨯ X) (prod.lift p x) prod.fst prod.snd
  right_inv f := by
    simp

end DotTwoMerel

end Src_DotTwoNaturalFamily

section Src_DotTwoNeronPort021

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

noncomputable section

def constToPresheaf : (Functor.const (X.Opens)ᵒᵖ).obj (CommRingCat.of A) ⟶ X.presheaf where
  app U := (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appLE ⊤ U.unop le_top
  naturality U V i := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc]
    erw [Scheme.Hom.appLE_map]

abbrev sectionsAlgebra (U : X.Opens) : Algebra A Γ(X, U) :=
  (f.constToPresheaf.app (op U)).hom.toAlgebra

end

end AlgebraicGeometry.Scheme.Hom

end Src_DotTwoNeronPort021

section Src_DotTwoNeronPort043

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
namespace Algebra_IsStandardSmooth_exists_isStandardSmoothOfRelativeDimension_of_field

end Algebra_IsStandardSmooth_exists_isStandardSmoothOfRelativeDimension_of_field
end Proofs
end Algebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.Algebra AlgebraicCurves.Foundations.Algebra.Proofs AlgebraicCurves.Foundations.Algebra.Proofs.Algebra_IsStandardSmooth_exists_isStandardSmoothOfRelativeDimension_of_field
theorem Algebra.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension_of_field
    {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B]
    [Algebra.IsStandardSmooth k B] :
    ∃ n, Algebra.IsStandardSmoothOfRelativeDimension n k B := by
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth k B).out
  exact ⟨P.dimension, ⟨ι, σ, hσ, hι, P, rfl⟩⟩
end
end ProofImplementation

end Src_DotTwoNeronPort043

section Src_DotTwoNeronPort044

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace isRegularLocalRing_localization_atPrime_mvPolynomial

end isRegularLocalRing_localization_atPrime_mvPolynomial
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.isRegularLocalRing_localization_atPrime_mvPolynomial
theorem isRegularLocalRing_localization_atPrime_mvPolynomial (k : Type*) [Field k] (n : ℕ)
  (q : Ideal (MvPolynomial (Fin n) k)) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) :=
  IsRegularRing.isRegularLocalRing_localization q
end
end ProofImplementation

end Src_DotTwoNeronPort044

section Src_DotTwoNeronPort067

open IsLocalRing

namespace IsLocalRing

class IsAdicTopology (R : Type*) [CommRing R] [IsLocalRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : Prop where

  isAdic : IsAdic (maximalIdeal R)

end IsLocalRing

class Algebra.TopologicallyFG (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
    [TopologicalSpace S] [IsTopologicalRing S] : Prop where

  out : ∃ s : Finset S, Dense (Algebra.adjoin R (s : Set S) : Set S)

instance (priority := 100) {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    [TopologicalSpace S] [IsTopologicalRing S] [Algebra.FiniteType R S] :
    Algebra.TopologicallyFG R S where
  out := have ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := S); ⟨s, by simp [hs]⟩

open RingTheory in

noncomputable def Module.depth (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] : ℕ∞ :=
  sSup { List.length s | (s : List R)
    (_ : Sequence.IsWeaklyRegular M s)
    (_ : ∀ r ∈ s, r ∈ maximalIdeal R) }

end Src_DotTwoNeronPort067

section Src_DotTwoNeronPort082

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs
namespace Ideal_height_eq_one_of_isDiscreteValuationRing_localization_atPrime

end Ideal_height_eq_one_of_isDiscreteValuationRing_localization_atPrime
end Proofs
end Valuations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Valuations AlgebraicCurves.Valuations.Proofs AlgebraicCurves.Valuations.Proofs.Ideal_height_eq_one_of_isDiscreteValuationRing_localization_atPrime
theorem Ideal.height_eq_one_of_isDiscreteValuationRing_localization_atPrime {R : Type*}
  [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime]
    (h : IsDiscreteValuationRing (Localization.AtPrime p)) : p.height = 1 := by
  have := h
  have hnf : ¬ IsField (Localization.AtPrime p) := fun hF =>
    IsDiscreteValuationRing.not_a_field (R := Localization.AtPrime p)
      ((IsLocalRing.isField_iff_maximalIdeal_eq).mp hF)
  have hd1 : ringKrullDim (Localization.AtPrime p) = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one (Localization.AtPrime p) hnf
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)] at hd1
  exact_mod_cast hd1
end
end ProofImplementation

end Src_DotTwoNeronPort082

section Src_DotTwoNeronPort148

namespace SchemeTheory

open scoped nonZeroDivisors

universe u v

theorem isLocalizationAway_fractionField_of_isDiscreteValuationRing
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (a : R) (ha0 : a ≠ 0) (ha : ¬ IsUnit a) :
    IsLocalization.Away a K := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπa : π ∣ a := by
    apply Ideal.mem_span_singleton.mp
    rw [← hπ.maximalIdeal_eq]
    exact ha
  have hcofinal : ∀ b ∈ nonZeroDivisors R,
      ∃ c ∈ Submonoid.powers a, b ∣ c := by
    intro b hb
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp hb) hπ
    exact ⟨a ^ n, ⟨n, rfl⟩, hn.dvd.trans (pow_dvd_pow_of_dvd hπa n)⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd (S := K)
    (Submonoid.powers a) (nonZeroDivisors R)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha0) hcofinal).mpr inferInstance

end SchemeTheory

end Src_DotTwoNeronPort148

section Src_DotTwoNeronPort195

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.dense_setOf_exists_section_of_isAlgClosed

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end dense_setOf_exists_section_of_isAlgClosed
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.dense_setOf_exists_section_of_isAlgClosed
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem AlgebraicGeometry.dense_setOf_exists_section_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] :
    Dense {x : X | ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _ ∧ s (IsLocalRing.closedPoint k) = x} := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hsub : closedPoints X ⊆
      {x : X | ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _ ∧ s (IsLocalRing.closedPoint k) = x} :=
    fun x hx => ⟨pointOfClosedPoint f x hx, pointOfClosedPoint_comp f x hx,
      pointOfClosedPoint_apply f x hx _⟩
  exact Dense.mono hsub (dense_iff_closure_eq.mpr (closure_closedPoints (X := X)))
end
end ProofImplementation

end Src_DotTwoNeronPort195

section Src_DotTwoNeronPort204

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

theorem le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens) :
    U ≤ f ⁻¹ᵁ ⊤ :=
  (le_top : U ≤ ⊤).trans f.preimage_top.ge

theorem appLE_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ (le_preimage_top f ⊤) = f.appTop :=
  f.appLE_eq_app

end AlgebraicGeometry.Scheme.Hom

end Src_DotTwoNeronPort204

section Src_DotTwoNeronPort212

public section

open CategoryTheory

namespace AlgebraicGeometry

theorem LocallyOfFiniteType.isNoetherian {X Y : Scheme} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsNoetherian Y] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

end AlgebraicGeometry

end

end Src_DotTwoNeronPort212

section Src_DotTwoNeronPort218

theorem Fin.succAbove_comp_succAbove_of_le {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    Fin.succAbove j.succ ∘ Fin.succAbove i = Fin.succAbove i.castSucc ∘ Fin.succAbove j := by
  funext k
  have hj : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr h)
  simpa only [Function.comp_apply, hj, Fin.predAbove_castSucc_of_le j i h] using
    Fin.succAbove_succAbove_succAbove_predAbove i.castSucc j k

end Src_DotTwoNeronPort218

section Src_DotTwoNeronPort281

section MvPowerSeries_isNoetherianRing_of_finite

universe u v

theorem MvPowerSeries.isNoetherianRing_of_finite {σ : Type u} {R : Type v} [Finite σ]
  [CommRing R]
    [IsNoetherianRing R] : IsNoetherianRing (MvPowerSeries σ R) :=
  inferInstance

end MvPowerSeries_isNoetherianRing_of_finite

section MvPowerSeries_isNoetherianRing_fin

theorem MvPowerSeries.isNoetherianRing_fin
    (R : Type*) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (MvPowerSeries (Fin n) R) :=
  inferInstance

end MvPowerSeries_isNoetherianRing_fin

end Src_DotTwoNeronPort281

section Src_DotTwoNeronPort290

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry

def schemeFibreEndo {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X) (hcomm : h ≫ f = f)
    (s : S) :
    Limits.pullback f (S.fromSpecResidueField s)
      ⟶ Limits.pullback f (S.fromSpecResidueField s) :=
  Limits.pullback.lift (Limits.pullback.fst _ _ ≫ h) (Limits.pullback.snd _ _)
    (by rw [Category.assoc, hcomm, Limits.pullback.condition])

@[simp] theorem schemeFibreEndo_fst {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    schemeFibreEndo f h hcomm s ≫ Limits.pullback.fst _ _ =
      Limits.pullback.fst _ _ ≫ h :=
  Limits.pullback.lift_fst _ _ _

@[simp] theorem schemeFibreEndo_snd {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    schemeFibreEndo f h hcomm s ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
  Limits.pullback.lift_snd _ _ _

end AlgebraicGeometry

end

end Src_DotTwoNeronPort290

section Src_DotTwoSpecialFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DotTwoMerel

universe u

theorem model_baseChange_properties {X B T : Scheme.{u}}
    (f : X ⟶ B) (j : T ⟶ B) [Smooth f] [IsProper f] [GeometricallyConnected f] :
    Smooth (pullback.snd f j) ∧ IsProper (pullback.snd f j) ∧
      GeometricallyConnected (pullback.snd f j) := by
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem model_fiber_properties {X B : Scheme.{u}}
    (f : X ⟶ B) (b : B) [Smooth f] [IsProper f] [GeometricallyConnected f] :
    Smooth (f.fiberToSpecResidueField b) ∧ IsProper (f.fiberToSpecResidueField b) ∧
      GeometricallyConnected (f.fiberToSpecResidueField b) := by
  exact model_baseChange_properties f (B.fromSpecResidueField b)

end DotTwoMerel

end Src_DotTwoSpecialFibre

section Src_DotTwoTamePort020

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace LocallyQuasiFinite_of_formallyUnramified_of_locallyOfFiniteType

open AlgebraicGeometry CategoryTheory

end LocallyQuasiFinite_of_formallyUnramified_of_locallyOfFiniteType
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.LocallyQuasiFinite_of_formallyUnramified_of_locallyOfFiniteType
open AlgebraicGeometry CategoryTheory
theorem AlgebraicGeometry.LocallyQuasiFinite.of_formallyUnramified_of_locallyOfFiniteType
    {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y)
    [AlgebraicGeometry.FormallyUnramified f] [AlgebraicGeometry.LocallyOfFiniteType f] :
    AlgebraicGeometry.LocallyQuasiFinite f := by
  rw [locallyQuasiFinite_iff]
  intro U hU V hV e
  have hu : (f.appLE U V e).hom.FormallyUnramified := f.formallyUnramified_appLE hU hV e
  have hft : (f.appLE U V e).hom.FiniteType := f.finiteType_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))
end
end ProofImplementation

end Src_DotTwoTamePort020

section Src_DotTwoTamePort021

universe u v

open TensorProduct

open CategoryTheory Limits MorphismProperty

lemma RingHom.Flat.isOpenMap_comap_of_finitePresentation
    {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} (hf : f.Flat)
    (hfin : f.FinitePresentation) :
    IsOpenMap (PrimeSpectrum.comap f) := by
  algebraize [f]
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

namespace AlgebraicGeometry

instance (priority := low) Flat.isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [QuasiCompact f] [Surjective f] [Mono f] : IsIso f :=
  isIso_of_surjective_of_mono f

instance (priority := low) Flat.isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [LocallyOfFinitePresentation f] [Mono f] : IsOpenImmersion f :=
  IsOpenImmersion.of_flat_of_mono f

end AlgebraicGeometry

end Src_DotTwoTamePort021

section Src_DotTwoTamePort023

open TensorProduct

universe u

lemma Algebra.FormallySmooth.of_bijective_algebraMap {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (h : Function.Bijective (algebraMap R S)) :
    Algebra.FormallySmooth R S :=
  Algebra.FormallySmooth.of_equiv
    { __ := RingEquiv.ofBijective (algebraMap R S) h
      commutes' := fun r ↦ by
        change algebraMap R S (algebraMap R R r) = algebraMap R S r
        rw [Algebra.algebraMap_self_apply] }

namespace Algebra

instance formallySmooth_fractionRing_mvPolynomial {k ι : Type u} [Field k] :
    FormallySmooth k (FractionRing (MvPolynomial ι k)) :=
  have : FormallySmooth k (MvPolynomial ι k) := inferInstance
  have : FormallySmooth (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) :=
    .of_isLocalization (nonZeroDivisors _)
  .comp k (MvPolynomial ι k) (FractionRing (MvPolynomial ι k))

end Algebra

end Src_DotTwoTamePort023

section Src_DotTwoTamePort024

@[simp]
lemma Ideal.quotientInfRingEquivPiQuotient_mk {R ι : Type*} [Finite ι] [CommRing R]
    (I : ι → Ideal R) (hI : Pairwise (Function.onFun IsCoprime I)) (x : R) :
    Ideal.quotientInfRingEquivPiQuotient I hI x = fun _ ↦ Ideal.Quotient.mk _ x := rfl

end Src_DotTwoTamePort024

section Src_DotTwoTamePort025

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

namespace IsFinite

instance : HasOfPostcompProperty @IsFinite @IsFinite where
  of_postcomp f g _ _ := .of_comp f g

end IsFinite

end AlgebraicGeometry

end Src_DotTwoTamePort025

section Src_DotTwoTamePort094

namespace ValuationSubring

universe u

theorem isAlgClosed_residueField
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (A : ValuationSubring Ω) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hlifts : p ∈ Polynomial.lifts (IsLocalRing.residue A) :=
    Polynomial.mem_lifts_of_surjective IsLocalRing.residue_surjective p
  obtain ⟨q, hqmap, hqdegree, hqmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlifts hp
  have hqdegree_ne_zero : q.degree ≠ 0 := by
    rw [hqdegree]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hirr)
  have hinj : Function.Injective (algebraMap A Ω) := by
    intro a b hab
    exact Subtype.ext hab
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective
    Ω hinj q hqdegree_ne_zero
  have hxintegral : IsIntegral A x := ⟨q, hqmonic, hx⟩
  obtain ⟨a, ha⟩ :=
    IsIntegrallyClosed.algebraMap_eq_of_integral (R := A) (K := Ω) hxintegral
  have hqa : q.eval a = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ha]
    exact hx
  refine ⟨IsLocalRing.residue A a, ?_⟩
  rw [← hqmap, Polynomial.eval_map_apply, hqa, map_zero]

end ValuationSubring

end Src_DotTwoTamePort094

section Src_DotTwoWholeSubmoduleIntertwinerDraft

namespace DotTwoMerel

theorem exists_wholeIntertwiner_of_zero_kernel
    {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (U a : M →ₗ[R] M) (hU : U = 0) (ha : U.ker ≤ U.ker.comap a)
    (b : N →ₗ[R] N) (e : ↥U.ker ≃ₗ[R] N)
    (he : e.toLinearMap.comp (a.restrict ha) = b.comp e.toLinearMap)
    (c : P →ₗ[R] P) (q : N ≃ₗ[R] P)
    (hq : q.toLinearMap.comp b = c.comp q.toLinearMap) :
    ∃ E : M ≃ₗ[R] P, E.toLinearMap.comp a = c.comp E.toLinearMap := by
  have hx (x : M) : x ∈ U.ker := by
    rw [LinearMap.mem_ker, hU]
    rfl
  let i : M →ₗ[R] ↥U.ker := LinearMap.id.codRestrict U.ker hx
  have hi : Function.Bijective i :=
    ⟨fun _ _ h => congrArg (fun z : ↥U.ker => (z : M)) h,
      fun z => ⟨z.1, Subtype.ext rfl⟩⟩
  let j := LinearEquiv.ofBijective i hi
  refine ⟨j.trans (e.trans q), ?_⟩
  apply LinearMap.ext
  intro x
  change q (e (j (a x))) = c (q (e (j x)))
  have hja : j (a x) = (a.restrict ha) (j x) := Subtype.ext rfl
  exact (congrArg (fun y => q (e y)) hja).trans
    ((congrArg q (DFunLike.congr_fun he (j x))).trans
      (DFunLike.congr_fun hq (e (j x))))

end DotTwoMerel

end Src_DotTwoWholeSubmoduleIntertwinerDraft
