import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructible
import Mathlib.Topology.JacobsonSpace
import Conjectures.Erdos.MerelMaximalWeil.M001
import Conjectures.Erdos.MerelMaximalWeil.M003
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014

section Src_DotTwoChevalleyPort017

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace SchemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced_of_flat

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra

open Topology CategoryTheory.Limits

namespace RigKerGeomPoints

variable {R L : Type u} [CommRing R] [IsDomain R] [Field L] [IsAlgClosed L] [Algebra R L]


omit [IsAlgClosed L] in
theorem range_specMap_eq (hinj : Function.Injective (algebraMap R L)) :
    Set.range ((Spec.map (CommRingCat.ofHom (algebraMap R L)))).base = {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)} := by
  ext p
  simp only [Set.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    rw [Spec.map_base]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R L) q.asIdeal = ⊥
    have hq : q.asIdeal = ⊥ := by
      let _ := q.isPrime
      exact Ideal.eq_bot_of_prime q.asIdeal
    rw [hq, Ideal.comap_bot_of_injective _ hinj]
  · rintro rfl
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    rw [Spec.map_base]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R L) ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ hinj
omit [IsAlgClosed L] [Algebra R L] in
theorem dense_preimage_genericPoint {D : Scheme.{u}} (t : D ⟶ Spec (CommRingCat.of R)) [Flat t] :
    Dense (t.base ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)}) := by
  intro p
  let η : Spec (CommRingCat.of R) := ⟨⊥, Ideal.isPrime_bot⟩
  have hgen : η ⤳ t.base p :=
    (PrimeSpectrum.le_iff_specializes (R := R) η (t.base p)).mp bot_le
  obtain ⟨q, hq, htq⟩ := Flat.generalizingMap t hgen
  have hqmem : q ∈ t.base ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)} := htq
  apply closure_mono (Set.singleton_subset_iff.mpr hqmem)
  exact hq.mem_closure

theorem dense_range_of_points (hinj : Function.Injective (algebraMap R L))
    {D : Scheme.{u}} (t : D ⟶ Spec (CommRingCat.of R)) [Flat t] [LocallyOfFiniteType t] :
    Dense (⋃ x : {x : Spec (CommRingCat.of L) ⟶ D // x ≫ t = (Spec.map (CommRingCat.ofHom (algebraMap R L)))},
      Set.range x.1.base) := by
  let P := pullback t (Spec.map (CommRingCat.ofHom (algebraMap R L)))
  let _ : LocallyOfFiniteType (pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R L)))) := inferInstance
  let _ : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R L))))
  have hsub : (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap R L)))).base '' closedPoints P ⊆
      ⋃ x : {x : Spec (CommRingCat.of L) ⟶ D // x ≫ t = (Spec.map (CommRingCat.ofHom (algebraMap R L)))}, Set.range x.1.base := by
    rintro _ ⟨p, hp, rfl⟩
    let y := (pointEquivClosedPoint (pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R L))))).symm ⟨p, hp⟩
    have hy : y.1 ≫ pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap R L))) ≫ t = (Spec.map (CommRingCat.ofHom (algebraMap R L))) := by
      rw [pullback.condition, ← Category.assoc, y.2, Category.id_comp]
    refine Set.mem_iUnion.mpr ⟨⟨y.1 ≫ pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap R L))), by rw [Category.assoc]; exact hy⟩,
      ⟨IsLocalRing.closedPoint L, ?_⟩⟩
    change (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap R L)))).base (y.1.base (IsLocalRing.closedPoint L)) = _
    congr 1
    exact congrArg Subtype.val ((pointEquivClosedPoint (pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap R L))))).apply_symm_apply ⟨p,
      hp⟩)
  have hdenseP : Dense (closedPoints P) := by
    rw [dense_iff_closure_eq]
    have := JacobsonSpace.closure_inter_closedPoints_eq_closure (X := P) isOpen_univ.isLocallyClosed
    rw [Set.univ_inter, closure_univ] at this
    exact this
  have hrange : Set.range (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap R L)))).base = t.base ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ :
    PrimeSpectrum R)} := by
    rw [Scheme.Pullback.range_fst, range_specMap_eq hinj]
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro d
  have h1 : d ∈ closure (t.base ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)}) :=
    dense_preimage_genericPoint t d
  have h2 : t.base ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)} ⊆
      closure ((pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap R L)))).base '' closedPoints P) := by
    rw [← hrange]
    rintro _ ⟨p, rfl⟩
    have : p ∈ closure (closedPoints P) := hdenseP p
    exact (map_mem_closure (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap R L)))).base.hom.continuous this fun q hq => ⟨q, hq, rfl⟩)
  have h3 := closure_mono h2
  rw [closure_closure] at h3
  exact closure_mono hsub (h3 h1)

theorem ext_of_forall_geometric_point (hinj : Function.Injective (algebraMap R L))
    {Y X : Scheme.{u}} (t : Y ⟶ Spec (CommRingCat.of R)) (s : X ⟶ Spec (CommRingCat.of R))
    [Flat t] [LocallyOfFiniteType t] [IsSeparated s] [IsReduced Y]
    (φ ψ : Y ⟶ X) (hφ : φ ≫ s = t) (hψ : ψ ≫ s = t)
    (h : ∀ x : Spec (CommRingCat.of L) ⟶ Y, x ≫ t = (Spec.map (CommRingCat.ofHom (algebraMap R L))) → x ≫ φ = x ≫ ψ) : φ = ψ := by
  let I := {x : Spec (CommRingCat.of L) ⟶ Y // x ≫ t = (Spec.map (CommRingCat.ofHom (algebraMap R L)))}
  let W : Scheme.{u} := ∐ fun _ : I => Spec (CommRingCat.of L)
  let ι : W ⟶ Y := Sigma.desc fun x : I => x.1
  let _ : IsDominant ι := by
    rw [isDominant_iff]
    have hd := dense_range_of_points (L := L) hinj t
    refine Dense.mono ?_ hd
    intro d hd'
    obtain ⟨x, ⟨p, rfl⟩⟩ := Set.mem_iUnion.mp hd'
    refine ⟨(Sigma.ι (fun _ : I => Spec (CommRingCat.of L)) x).base p, ?_⟩
    change (Sigma.ι (fun _ : I => Spec (CommRingCat.of L)) x ≫ ι).base p = _
    rw [Sigma.ι_comp_desc]
  refine ext_of_isDominant_of_isSeparated s (hφ.trans hψ.symm) ι ?_
  apply Sigma.hom_ext
  intro x
  rw [← Category.assoc, ← Category.assoc, Sigma.ι_comp_desc]
  exact h x.1 x.2

end RigKerGeomPoints

end SchemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced_of_flat
end AlgebraicCurves.Geometry.Schemes.Proofs
end ProofImplementation

universe u
open AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.SchemeHomOver_ext_of_forall_algebraicClosure_point_of_isReduced_of_flat CategoryTheory AlgebraicGeometry NeronModelInfra Topology CategoryTheory.Limits in
theorem AlgebraicGeometry.SchemeHomOver.ext_of_forall_algebraicClosure_point_of_isReduced_of_flat
    {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (Kbar : Type u) [Field Kbar] [Algebra K Kbar] [IsAlgClosure K Kbar] [Algebra R Kbar]
      [IsScalarTower R K Kbar]
    {Y X : Scheme.{u}} {gY : Y ⟶ Spec (CommRingCat.of R)} {gX : X ⟶ Spec (CommRingCat.of R)}
    [Flat gY] [LocallyOfFiniteType gY] [IsReduced Y] [IsSeparated gX]
    (φ ψ : SchemeHomOver gY gX)
    (h : ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R Kbar))) gY, x.1 ≫ φ.1 = x.1
      ≫ ψ.1) :
    φ = ψ := by
  let _ : IsAlgClosed Kbar := IsAlgClosure.isAlgClosed K
  have hinj : Function.Injective (algebraMap R Kbar) := by
    rw [IsScalarTower.algebraMap_eq R K Kbar]
    exact (algebraMap K Kbar).injective.comp (IsFractionRing.injective R K)
  apply Subtype.ext
  exact RigKerGeomPoints.ext_of_forall_geometric_point (L := Kbar) hinj gY gX φ.1 ψ.1 φ.2 ψ.2
    (fun x hx => h ⟨x, hx⟩)

end Src_DotTwoChevalleyPort017

section Src_DotTwoNYLL03

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory NeronModelInfra

open scoped CategoryTheory.MonObj

namespace GoodReductionJacobian

structure RelativeGroupLaw (R : Type u) [CommRing R] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) where

  mul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
    SchemeHomOver t f → SchemeHomOver t f → SchemeHomOver t f

  one : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)), SchemeHomOver t f

  inv : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
    SchemeHomOver t f → SchemeHomOver t f

  mul_assoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x y z : SchemeHomOver t f), mul t (mul t x y) z = mul t x (mul t y z)

  one_mul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
    mul t (one t) x = x

  mul_one : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
    mul t x (one t) = x

  inv_mul_cancel : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t f), mul t (inv t x) x = one t

  mul_natural : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x y : SchemeHomOver t f),
    schemeHomOverComp ψ hψ (mul t x y) =
      mul t' (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y)

namespace RelativeGroupLaw

def IsCommutative {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
    G.mul t x y = G.mul t y x

theorem IsCommutative.mul_comm {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} {G : RelativeGroupLaw R f} (hc : G.IsCommutative)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f) :
    G.mul t x y = G.mul t y x :=
  hc t x y
abbrev pointGroup {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Group (SchemeHomOver t f) where
  mul x y := G.mul t x y
  one := G.one t
  inv x := G.inv t x
  mul_assoc := G.mul_assoc t
  one_mul := G.one_mul t
  mul_one := G.mul_one t
  inv_mul_cancel := G.inv_mul_cancel t

theorem mul_inv_cancel {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.mul t x (G.inv t x) = G.one t := by
  calc G.mul t x (G.inv t x)
      = G.mul t (G.one t) (G.mul t x (G.inv t x)) := (G.one_mul t _).symm
    _ = G.mul t (G.mul t (G.inv t (G.inv t x)) (G.inv t x)) (G.mul t x (G.inv t x)) := by
        rw [G.inv_mul_cancel t (G.inv t x)]
    _ = G.mul t (G.inv t (G.inv t x)) (G.mul t (G.inv t x) (G.mul t x (G.inv t x))) := by
        rw [G.mul_assoc]
    _ = G.mul t (G.inv t (G.inv t x)) (G.mul t (G.mul t (G.inv t x) x) (G.inv t x)) := by
        rw [G.mul_assoc]
    _ = G.mul t (G.inv t (G.inv t x)) (G.mul t (G.one t) (G.inv t x)) := by
        rw [G.inv_mul_cancel]
    _ = G.mul t (G.inv t (G.inv t x)) (G.inv t x) := by rw [G.one_mul]
    _ = G.one t := G.inv_mul_cancel t (G.inv t x)

theorem one_natural {R : Type u} [CommRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    schemeHomOverComp ψ hψ (G.one t) = G.one t' := by
  have h : G.mul t' (schemeHomOverComp ψ hψ (G.one t)) (schemeHomOverComp ψ hψ (G.one t)) =
      schemeHomOverComp ψ hψ (G.one t) := by
    rw [← G.mul_natural t t' ψ hψ, G.one_mul]
  calc schemeHomOverComp ψ hψ (G.one t)
      = G.mul t' (G.one t') (schemeHomOverComp ψ hψ (G.one t)) := (G.one_mul t' _).symm
    _ = G.mul t' (G.mul t' (G.inv t' (schemeHomOverComp ψ hψ (G.one t)))
          (schemeHomOverComp ψ hψ (G.one t))) (schemeHomOverComp ψ hψ (G.one t)) := by
        rw [G.inv_mul_cancel]
    _ = G.mul t' (G.inv t' (schemeHomOverComp ψ hψ (G.one t)))
          (G.mul t' (schemeHomOverComp ψ hψ (G.one t)) (schemeHomOverComp ψ hψ (G.one t))) := by
        rw [G.mul_assoc]
    _ = G.mul t' (G.inv t' (schemeHomOverComp ψ hψ (G.one t)))
          (schemeHomOverComp ψ hψ (G.one t)) := by rw [h]
    _ = G.one t' := G.inv_mul_cancel t' _

theorem mul_castBase {R : Type u} [CommRing R] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {s s' : T ⟶ Spec (CommRingCat.of R)} (e : s = s')
    (a b : SchemeHomOver s f) :
    G.mul s' (SchemeHomOver.castBase e a) (SchemeHomOver.castBase e b) =
      SchemeHomOver.castBase e (G.mul s a b) := by
  subst e; rfl

theorem one_castBase {R : Type u} [CommRing R] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {s s' : T ⟶ Spec (CommRingCat.of R)} (e : s = s') :
    SchemeHomOver.castBase e (G.one s) = G.one s' := by
  subst e; rfl

section PointEvaluation

variable {R : Type u} [CommRing R] {A : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)


theorem pointEval_mul {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (z : SchemeHomOver t f)
    (β δ : SchemeHomOver f f) :
    (NeronModelInfra.schemeHomOverComp z (L.mul f β δ)) = L.mul t ((NeronModelInfra.schemeHomOverComp z β)) ((NeronModelInfra.schemeHomOverComp z δ)) := by
  have h := L.mul_natural f t z.1 z.2 β δ
  have e : ∀ δ : SchemeHomOver f f, GoodReductionJacobian.schemeHomOverComp z.1 z.2 δ = (NeronModelInfra.schemeHomOverComp z δ) :=
    fun δ => Subtype.ext rfl
  rw [e, e, e] at h
  exact h

theorem pointEval_one {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (z : SchemeHomOver t f) :
    (NeronModelInfra.schemeHomOverComp z (L.one f)) = L.one t := by
  have h := L.one_natural f t z.1 z.2
  have e : GoodReductionJacobian.schemeHomOverComp z.1 z.2 (L.one f) = (NeronModelInfra.schemeHomOverComp z (L.one f)) := Subtype.ext
    rfl
  rw [e] at h
  exact h

def pointEvalHom {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (z : SchemeHomOver t f) :
    let _ : Group (SchemeHomOver f f) := L.pointGroup f
    let _ : Group (SchemeHomOver t f) := L.pointGroup t
    SchemeHomOver f f →* SchemeHomOver t f := by
  intro sourceGroup targetGroup
  exact
    { toFun := fun δ => NeronModelInfra.schemeHomOverComp z δ
      map_one' := pointEval_one L z
      map_mul' := fun β δ => pointEval_mul L z β δ }

end PointEvaluation

end RelativeGroupLaw

def trivialRelativeGroupLaw (R : Type u) [CommRing R] :
    RelativeGroupLaw R (𝟙 (Spec (CommRingCat.of R))) where
  mul := fun _ x _ => x
  one := fun t => ⟨t, Category.comp_id t⟩
  inv := fun _ x => x
  mul_assoc := fun _ _ _ _ => rfl
  one_mul := fun t _ =>
    (subsingleton_schemeHomOver_of_isIso t (𝟙 (Spec (CommRingCat.of R)))).allEq _ _
  mul_one := fun _ _ => rfl
  inv_mul_cancel := fun t _ =>
    (subsingleton_schemeHomOver_of_isIso t (𝟙 (Spec (CommRingCat.of R)))).allEq _ _
  mul_natural := fun _ _ _ _ _ _ => rfl

theorem relativeGroupLaw_pointwise_eq_of_isIso {R : Type u} [CommRing R] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of R)) [IsIso f]
    (G G' : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t f) :
    G.mul t x y = G'.mul t x y ∧ G.one t = G'.one t ∧ G.inv t x = G'.inv t x :=
  ⟨(subsingleton_schemeHomOver_of_isIso t f).allEq _ _,
    (subsingleton_schemeHomOver_of_isIso t f).allEq _ _,
    (subsingleton_schemeHomOver_of_isIso t f).allEq _ _⟩

end GoodReductionJacobian

end

end Src_DotTwoNYLL03

section Src_DotTwoNeronPort053

noncomputable section

open scoped TensorProduct

universe u v w

namespace TwoChartCech

structure Cover (R : Type u) [CommRing R] where

  A0 : Type v

  A1 : Type v

  A01 : Type v

  [A0_commRing : CommRing A0]

  [A0_algebra : Algebra R A0]

  [A1_commRing : CommRing A1]

  [A1_algebra : Algebra R A1]

  [A01_commRing : CommRing A01]

  [A01_algebra : Algebra R A01]

  ρ0 : A0 →ₐ[R] A01

  ρ1 : A1 →ₐ[R] A01

instance Cover.s4inst0 {R : Type u} [CommRing R] (T : Cover.{u, v} R) :
    CommRing T.A0 := T.A0_commRing

instance Cover.s4inst1 {R : Type u} [CommRing R] (T : Cover.{u, v} R) :
    Algebra R T.A0 := T.A0_algebra

instance Cover.s4inst2 {R : Type u} [CommRing R] (T : Cover.{u, v} R) :
    CommRing T.A1 := T.A1_commRing

instance Cover.s4inst3 {R : Type u} [CommRing R] (T : Cover.{u, v} R) :
    Algebra R T.A1 := T.A1_algebra

instance Cover.s4inst4 {R : Type u} [CommRing R] (T : Cover.{u, v} R) :
    CommRing T.A01 := T.A01_commRing

instance Cover.s4inst5 {R : Type u} [CommRing R] (T : Cover.{u, v} R) :
    Algebra R T.A01 := T.A01_algebra

structure Sections {R : Type u} [CommRing R] (𝒰 : Cover.{u, v} R) where

  M0 : Type w

  M1 : Type w

  M01 : Type w

  [M0_addCommGroup : AddCommGroup M0]

  [M0_moduleA : Module 𝒰.A0 M0]

  [M0_module : Module R M0]

  [M0_tower : IsScalarTower R 𝒰.A0 M0]

  [M1_addCommGroup : AddCommGroup M1]

  [M1_moduleA : Module 𝒰.A1 M1]

  [M1_module : Module R M1]

  [M1_tower : IsScalarTower R 𝒰.A1 M1]

  [M01_addCommGroup : AddCommGroup M01]

  [M01_moduleA : Module 𝒰.A01 M01]

  [M01_module : Module R M01]

  [M01_tower : IsScalarTower R 𝒰.A01 M01]

  r0 : M0 →ₗ[R] M01

  r1 : M1 →ₗ[R] M01

  r0_smul : ∀ (a : 𝒰.A0) (m : M0), r0 (a • m) = 𝒰.ρ0 a • r0 m

  r1_smul : ∀ (a : 𝒰.A1) (m : M1), r1 (a • m) = 𝒰.ρ1 a • r1 m

instance Sections.s4inst0 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    AddCommGroup T.M0 := T.M0_addCommGroup

instance Sections.s4inst1 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    Module 𝒰.A0 T.M0 := T.M0_moduleA

instance Sections.s4inst2 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    Module R T.M0 := T.M0_module

instance Sections.s4inst3 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    IsScalarTower R 𝒰.A0 T.M0 := T.M0_tower

instance Sections.s4inst4 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    AddCommGroup T.M1 := T.M1_addCommGroup

instance Sections.s4inst5 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    Module 𝒰.A1 T.M1 := T.M1_moduleA

instance Sections.s4inst6 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    Module R T.M1 := T.M1_module

instance Sections.s4inst7 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    IsScalarTower R 𝒰.A1 T.M1 := T.M1_tower

instance Sections.s4inst8 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    AddCommGroup T.M01 := T.M01_addCommGroup

instance Sections.s4inst9 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    Module 𝒰.A01 T.M01 := T.M01_moduleA

instance Sections.s4inst10 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    Module R T.M01 := T.M01_module

instance Sections.s4inst11 {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (T : Sections.{u, v, w} 𝒰) :
    IsScalarTower R 𝒰.A01 T.M01 := T.M01_tower

namespace Sections

variable {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (S : Sections.{u, v, w} 𝒰)

def cechDiff : S.M0 × S.M1 →ₗ[R] S.M01 := (-S.r0).coprod S.r1

theorem cechDiff_apply (s : S.M0 × S.M1) : S.cechDiff s = S.r1 s.2 - S.r0 s.1 := by
  simp [cechDiff, LinearMap.coprod_apply, sub_eq_neg_add]

abbrev H0 : Submodule R (S.M0 × S.M1) := LinearMap.ker S.cechDiff

theorem mem_H0_iff (s : S.M0 × S.M1) : s ∈ S.H0 ↔ S.r0 s.1 = S.r1 s.2 := by
  rw [LinearMap.mem_ker, cechDiff_apply, sub_eq_zero, eq_comm]

abbrev H1 : Type w := S.M01 ⧸ LinearMap.range S.cechDiff

end Sections

namespace Cover

variable {R : Type u} [CommRing R] (𝒰 : Cover.{u, v} R)

abbrev lineBundle (t : 𝒰.A01ˣ) : Sections.{u, v, v} 𝒰 where
  M0 := 𝒰.A0
  M1 := 𝒰.A1
  M01 := 𝒰.A01
  r0 := 𝒰.ρ0.toLinearMap
  r1 := (t : 𝒰.A01) • 𝒰.ρ1.toLinearMap
  r0_smul a m := 𝒰.ρ0.map_mul a m
  r1_smul a m := by simp [mul_left_comm]

@[simp] theorem lineBundle_r0_apply (t : 𝒰.A01ˣ) (p : 𝒰.A0) : (𝒰.lineBundle t).r0 p = 𝒰.ρ0 p := rfl
@[simp] theorem lineBundle_r1_apply (t : 𝒰.A01ˣ) (p : 𝒰.A1) :
    (𝒰.lineBundle t).r1 p = (t : 𝒰.A01) * 𝒰.ρ1 p := rfl

theorem mem_H0_lineBundle_iff (t : 𝒰.A01ˣ) (p : 𝒰.A0 × 𝒰.A1) :
    p ∈ (𝒰.lineBundle t).H0 ↔ 𝒰.ρ0 p.1 = (t : 𝒰.A01) * 𝒰.ρ1 p.2 :=
  (𝒰.lineBundle t).mem_H0_iff p

abbrev structureSheaf : Sections.{u, v, v} 𝒰 := 𝒰.lineBundle 1

theorem mem_H0_structureSheaf_iff (p : 𝒰.A0 × 𝒰.A1) :
    p ∈ 𝒰.structureSheaf.H0 ↔ 𝒰.ρ0 p.1 = 𝒰.ρ1 p.2 := by
  rw [mem_H0_lineBundle_iff, Units.val_one, one_mul]

end Cover

section Dock

variable {R : Type u} [CommRing R]
variable {C0 : Type v} {C1 : Type v} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

def kerBaseChangeHom (d : C0 →ₗ[R] C1) (A : Type w) [CommRing A] [Algebra R A] :
    A ⊗[R] (LinearMap.ker d) →ₗ[A] LinearMap.ker (d.baseChange A) :=
  ((LinearMap.ker d).subtype.baseChange A).codRestrict (LinearMap.ker (d.baseChange A))
    (fun x => by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have h : d ∘ₗ (LinearMap.ker d).subtype = 0 := by
        ext ⟨y, hy⟩
        exact hy
      rw [h, LinearMap.baseChange_zero, LinearMap.zero_apply])

theorem kerBaseChangeHom_apply_coe (d : C0 →ₗ[R] C1) (A : Type w) [CommRing A] [Algebra R A]
    (x : A ⊗[R] (LinearMap.ker d)) :
    (kerBaseChangeHom d A x : A ⊗[R] C0) = (LinearMap.ker d).subtype.baseChange A x :=
  rfl

def kerMap {K0 : Type v} {K1 : Type v} [AddCommGroup K0] [Module R K0] [AddCommGroup K1]
    [Module R K1] (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK) : LinearMap.ker dK →ₗ[R] LinearMap.ker d :=
  ι0.restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, comm, LinearMap.comp_apply, hx, map_zero]

def cokerMap {K0 : Type v} {K1 : Type v} [AddCommGroup K0] [Module R K0] [AddCommGroup K1]
    [Module R K1] (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK) : (K1 ⧸ LinearMap.range dK) →ₗ[R] (C1 ⧸ LinearMap.range d) :=
  Submodule.mapQ _ _ ι1 fun y hy => by
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← comm, LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _

def kerMapBaseChange {K0 : Type v} {K1 : Type v} [AddCommGroup K0] [Module R K0] [AddCommGroup K1]
    [Module R K1] (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK) (A : Type w) [CommRing A] [Algebra R A] :
    LinearMap.ker (dK.baseChange A) →ₗ[A] LinearMap.ker (d.baseChange A) :=
  (ι0.baseChange A).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, comm, LinearMap.baseChange_comp,
      LinearMap.comp_apply, hx, map_zero]

def cokerMapBaseChange {K0 : Type v} {K1 : Type v} [AddCommGroup K0] [Module R K0] [AddCommGroup K1]
    [Module R K1] (dK : K0 →ₗ[R] K1) (d : C0 →ₗ[R] C1) (ι0 : K0 →ₗ[R] C0) (ι1 : K1 →ₗ[R] C1)
    (comm : d ∘ₗ ι0 = ι1 ∘ₗ dK) (A : Type w) [CommRing A] [Algebra R A] :
    ((A ⊗[R] K1) ⧸ LinearMap.range (dK.baseChange A)) →ₗ[A]
      ((A ⊗[R] C1) ⧸ LinearMap.range (d.baseChange A)) :=
  Submodule.mapQ _ _ (ι1.baseChange A) fun y hy => by
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← comm,
      LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _

structure GrothendieckComplex (d : C0 →ₗ[R] C1) where

  G : CoherentBaseChange.TwoTermComplex.{u, v} R

  ι0 : G.C0 →ₗ[R] C0

  ι1 : G.C1 →ₗ[R] C1

  comm : d ∘ₗ ι0 = ι1 ∘ₗ G.d

  bijective_kerMap : ∀ (A : Type u) [CommRing A] [Algebra R A],
    Function.Bijective (kerMapBaseChange G.d d ι0 ι1 comm A)

  bijective_cokerMap : ∀ (A : Type u) [CommRing A] [Algebra R A],
    Function.Bijective (cokerMapBaseChange G.d d ι0 ι1 comm A)

end Dock

def Cover.trivial (R : Type u) [CommRing R] : Cover.{u, u} R where
  A0 := R
  A1 := R
  A01 := R
  ρ0 := AlgHom.id R R
  ρ1 := AlgHom.id R R

abbrev Sections.ofSubmodules {R : Type u} [CommRing R] {F : Type v}
    [AddCommGroup F] [Module R F]
    (N0 N1 N01 : Submodule R F) (h0 : N0 ≤ N01) (h1 : N1 ≤ N01) :
    Sections.{u, u, v} (Cover.trivial R) :=
  letI : Module (Cover.trivial R).A0 N0 := inferInstanceAs (Module R N0)
  letI : Module (Cover.trivial R).A1 N1 := inferInstanceAs (Module R N1)
  letI : Module (Cover.trivial R).A01 N01 := inferInstanceAs (Module R N01)
  haveI : IsScalarTower R (Cover.trivial R).A0 N0 := ⟨fun a b m => mul_smul (a : R) (b : R) m⟩
  haveI : IsScalarTower R (Cover.trivial R).A1 N1 := ⟨fun a b m => mul_smul (a : R) (b : R) m⟩
  haveI : IsScalarTower R (Cover.trivial R).A01 N01 := ⟨fun a b m => mul_smul (a : R) (b : R) m⟩
  { M0 := N0
    M1 := N1
    M01 := N01
    r0 := Submodule.inclusion h0
    r1 := Submodule.inclusion h1
    r0_smul := fun _ _ => rfl
    r1_smul := fun _ _ => rfl }

theorem Sections.mem_H0_ofSubmodules_iff {R : Type u} [CommRing R] {F : Type v} [AddCommGroup F]
    [Module R F] (N0 N1 N01 : Submodule R F) (h0 : N0 ≤ N01) (h1 : N1 ≤ N01) (p : N0 × N1) :
    p ∈ (Sections.ofSubmodules N0 N1 N01 h0 h1).H0 ↔ (p.1 : F) = p.2 :=
  ((Sections.ofSubmodules N0 N1 N01 h0 h1).mem_H0_iff p).trans
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end TwoChartCech

end

end Src_DotTwoNeronPort053

section Src_DotTwoNeronPort071

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsRegularLocalRing_isDomain

open IsLocalRing RingTheory
open scoped Pointwise

namespace W2RLR

universe u v

theorem maximalIdeal_ne_bot_of_ringKrullDim_pos (R : Type u) [CommRing R] [IsLocalRing R]
    (hdim : 0 < ringKrullDim R) :
    maximalIdeal R ≠ ⊥ := by
  intro hbot
  rw [ringKrullDim_eq_zero_of_isField
    (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot)] at hdim
  exact hdim.false

namespace No4PatchingCore

section FromABFreeness
variable {R : Type u} [CommRing R]

theorem isLocalRing_quotient_span_singleton [IsLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) : IsLocalRing (R ⧸ Ideal.span {x}) :=
  RegularQuotientEngine.isLocalRing_quotient_span_singleton R hx

theorem exists_ringKrullDim_eq_natCast (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) :=
  RegularQuotientEngine.exists_ringKrullDim_eq_natCast R

end FromABFreeness

section Exchange0
variable (R : Type u) [CommRing R]

theorem exists_finite_span_eq_maximalIdeal_mem [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ S : Set R, x ∈ S ∧ S.Finite ∧ S.ncard ≤ (maximalIdeal R).spanFinrank ∧
      Ideal.span S = maximalIdeal R :=
  RegularQuotientEngine.exists_span_eq_maximalIdeal_ncard_le R hx hx2

end Exchange0

section PrimeAvoidance

theorem maximalIdeal_notMem_minimalPrimes_of_ringKrullDim_pos
    (R : Type u) [CommRing R] [IsLocalRing R] (hdim : 0 < ringKrullDim R) :
    maximalIdeal R ∉ minimalPrimes R := by
  intro hmem
  have hall : ∀ p : PrimeSpectrum R, p.asIdeal = maximalIdeal R := fun p =>
    le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
      (hmem.2 ⟨p.isPrime, bot_le⟩ (IsLocalRing.le_maximalIdeal p.isPrime.ne_top))
  have : Subsingleton (PrimeSpectrum R) :=
    ⟨fun p q => PrimeSpectrum.ext ((hall p).trans (hall q).symm)⟩
  have heq : ringKrullDim R = 0 := by
    rw [ringKrullDim]
    have : Nonempty (PrimeSpectrum R) := ⟨⟨maximalIdeal R, inferInstance⟩⟩
    let : Unique (PrimeSpectrum R) := uniqueOfSubsingleton (Classical.arbitrary _)
    exact Order.krullDim_eq_zero_of_unique
  rw [heq] at hdim
  exact hdim.false

theorem exists_parameter_notMem_minimalPrimes
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  classical
  have hbot : maximalIdeal R ≠ ⊥ :=
    W2RLR.maximalIdeal_ne_bot_of_ringKrullDim_pos R hdim
  have hfin : (insert ((maximalIdeal R) ^ 2) (minimalPrimes R)).Finite :=
    Set.Finite.insert _ (minimalPrimes.finite_of_isNoetherianRing R)
  have hnotle : ¬ ∃ I ∈ hfin.toFinset, maximalIdeal R ≤ I := by
    rintro ⟨I, hIs, hle⟩
    rw [Set.Finite.mem_toFinset, Set.mem_insert_iff] at hIs
    rcases hIs with rfl | hI
    · refine hbot (Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R)
        (maximalIdeal R) (IsNoetherian.noetherian _) ?_
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge)
      rwa [Ideal.smul_eq_mul, ← pow_two]
    · have hp_prime : I.IsPrime := Ideal.IsMinimalPrime.isPrime hI
      have heq : I = maximalIdeal R :=
        (IsLocalRing.le_maximalIdeal hp_prime.ne_top).antisymm hle
      rw [heq] at hI
      exact maximalIdeal_notMem_minimalPrimes_of_ringKrullDim_pos R hdim hI
  have havoid : ¬ ((maximalIdeal R : Set R) ⊆
      ⋃ I ∈ (hfin.toFinset : Set (Ideal R)), (I : Set R)) := by
    intro hsub
    refine hnotle ((Ideal.subset_union_prime (s := hfin.toFinset) (f := fun I => I)
      ((maximalIdeal R) ^ 2) ((maximalIdeal R) ^ 2) ?_).mp hsub)
    intro I hIs hI₁ _
    rw [Set.Finite.mem_toFinset, Set.mem_insert_iff] at hIs
    rcases hIs with rfl | hI
    · exact absurd rfl hI₁
    · exact Ideal.IsMinimalPrime.isPrime hI
  rw [hfin.coe_toFinset] at havoid
  obtain ⟨x, hxm, hxout⟩ := Set.not_subset.mp havoid
  refine ⟨x, hxm, ?_, ?_⟩
  · intro hx2
    exact hxout (Set.mem_biUnion (Set.mem_insert _ _) hx2)
  · intro p hp hxp
    exact hxout (Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp)

end PrimeAvoidance

section DimensionDrop

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem annihilator_self_eq_bot (R : Type u) [CommRing R] : Module.annihilator R R = ⊥ :=
  Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R R)

theorem ringKrullDim_quotSMulTop_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R :=
  IsLocalRing.ringKrullDim_quotSMulTop_add_one_of_forall_minimalPrimes_notMem hx hxmin

theorem ringKrullDim_quotient_span_singleton_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
  IsLocalRing.ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem
    hx hxmin

end DimensionDrop

section QuotientRegularity

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

theorem isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
        (maximalIdeal R).spanFinrank := by
  obtain ⟨S, hxS, hSfin, hScard, hSspan⟩ :=
    exists_finite_span_eq_maximalIdeal_mem R hx hx2
  have hmax' : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
      maximalIdeal (R ⧸ Ideal.span {x}) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmkx : (Ideal.Quotient.mk (Ideal.span {x})) x = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
      Ideal.span ((Ideal.Quotient.mk (Ideal.span {x})) '' (S \ {x})) := by
    rw [← hSspan, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyx : y = x
      · subst hyx
        rw [SetLike.mem_coe, hmkx]
        exact Submodule.zero_mem _
      · exact Ideal.subset_span ⟨y, ⟨hy, hyx⟩, rfl⟩
    · exact Ideal.span_mono (Set.image_mono Set.sdiff_subset)
  have hsf_le : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 ≤
      (maximalIdeal R).spanFinrank := by
    have h1 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ (S \ {x}).ncard := by
      rw [← hmax', hmap]
      exact le_trans
        (Submodule.spanFinrank_span_le_ncard_of_finite ((hSfin.sdiff).image _))
        (Set.ncard_image_le hSfin.sdiff)
    have h2 : (S \ {x}).ncard + 1 = S.ncard :=
      Set.ncard_sdiff_singleton_add_one hxS hSfin
    omega
  have hkrull : ringKrullDim (R ⧸ Ideal.span {x}) ≤
      ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal _
  have hdrop : ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
    ringKrullDim_quotient_span_singleton_succ_eq_of_forall_notMem_minimalPrimes hx hxmin
  have hregR : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hsqueeze : (maximalIdeal R).spanFinrank ≤
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
    have hcalc : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤
        (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
      rw [hregR, ← hdrop]
      calc ringKrullDim (R ⧸ Ideal.span {x}) + 1
          ≤ ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + 1 := add_le_add hkrull le_rfl
        _ = (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
            push_cast
            ring
    exact_mod_cast hcalc
  have hkey : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
      (maximalIdeal R).spanFinrank := by omega
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (R ⧸ Ideal.span {x})
  have hd1 : (d : ℕ) + 1 = (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
    have hcast : ((d + 1 : ℕ) : WithBot ℕ∞) =
        (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
      have h5 : ringKrullDim (R ⧸ Ideal.span {x}) + 1 =
          (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hdrop, ← hregR]
        exact_mod_cast congrArg (Nat.cast : ℕ → WithBot ℕ∞) hkey.symm
      rw [hd] at h5
      rw [← h5]
      push_cast
      ring
    exact_mod_cast hcast
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, hkey⟩
  rw [hd]
  have : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by omega
  exact_mod_cast this.le

end QuotientRegularity

section MatsumuraDomain

theorem isDomain_of_isRegularLocalRing_aux :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = n → IsDomain R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ hn
    have hbot : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot
        ((maximalIdeal R).fg_of_isNoetherianRing)).mp hn
    have hprime : (⊥ : Ideal R).IsPrime := hbot ▸ (maximalIdeal.isMaximal R).isPrime
    exact IsDomain.of_bot_isPrime R
  | succ n IH =>
    intro R _ _ hn
    have hdim : ringKrullDim R = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn]
    have hdim_pos : 0 < ringKrullDim R := by
      rw [hdim]
      exact_mod_cast Nat.succ_pos n
    obtain ⟨x, hx_mem, hx_sq, hx_min⟩ := exists_parameter_notMem_minimalPrimes R hdim_pos
    have hloc : IsLocalRing (R ⧸ Ideal.span {x}) :=
      isLocalRing_quotient_span_singleton hx_mem
    obtain ⟨hreg', hsf'⟩ :=
      isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes R
        hx_mem hx_sq hx_min
    have := hreg'
    have hsf'n : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = n := by
      rw [hn] at hsf'
      omega
    have hdom' : IsDomain (R ⧸ Ideal.span {x}) := IH (R ⧸ Ideal.span {x}) hsf'n
    have hprime : (Ideal.span {x}).IsPrime := by
      rw [← Ideal.Quotient.isDomain_iff_prime]
      exact hdom'
    have := hprime
    obtain ⟨p, hp_min, hp_le⟩ :=
      Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Ideal.span {x}) bot_le
    have hp_prime : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp_min
    have hxp : x ∉ p := hx_min p hp_min
    have hple : p ≤ (maximalIdeal R) • p := by
      intro a ha
      obtain ⟨r, hrx⟩ := Ideal.mem_span_singleton'.mp (hp_le ha)
      have hrp : r ∈ p := by
        have hmem : r * x ∈ p := by rw [hrx]; exact ha
        rcases hp_prime.mem_or_mem hmem with h | h
        · exact h
        · exact absurd h hxp
      rw [Ideal.smul_eq_mul, ← hrx, mul_comm r x]
      exact Ideal.mul_mem_mul hx_mem hrp
    have hp_bot : p = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) p
        (IsNoetherian.noetherian p) hple (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    have : (⊥ : Ideal R).IsPrime := hp_bot ▸ hp_prime
    exact IsDomain.of_bot_isPrime R

theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux ((maximalIdeal R).spanFinrank) R rfl

end MatsumuraDomain

end No4PatchingCore

end W2RLR

open IsLocalRing

end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsRegularLocalRing_isDomain
end ProofImplementation

noncomputable section
namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsRegularLocalRing_isDomain
open IsLocalRing RingTheory
open scoped Pointwise
open IsLocalRing
theorem s4root_IsRegularLocalRing_isDomain (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  W2RLR.No4PatchingCore.isDomain_of_isRegularLocalRing R

end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsRegularLocalRing_isDomain

alias IsRegularLocalRing.isDomain := AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsRegularLocalRing_isDomain.s4root_IsRegularLocalRing_isDomain

end

end Src_DotTwoNeronPort071

section Src_DotTwoNeronPort100

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace Q1AFF

theorem finite_projective_appTop {X R : Scheme.{u}} [IsAffine X] [IsAffine R] (s : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s] :
    (letI := s.appTop.hom.toAlgebra; Module.Finite Γ(X, ⊤) Γ(R, ⊤)) ∧
    (letI := s.appTop.hom.toAlgebra; Module.Projective Γ(X, ⊤) Γ(R, ⊤)) := by
  have h₁ : RingHom.Finite s.appTop.hom :=
    s.finite_appTop
  have h₂ : RingHom.Flat s.appTop.hom := HasRingHomProperty.appTop (P := @Flat) s inferInstance
  have h₃ : RingHom.FinitePresentation s.appTop.hom :=
    HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) s inferInstance
  algebraize [s.appTop.hom]
  refine ⟨h₁, ?_⟩
  have : Module.FinitePresentation Γ(X, ⊤) Γ(R, ⊤) :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  exact Module.Flat.projective_of_finitePresentation

theorem range_sup_range_eq_top {X R : Scheme.{u}} [IsAffine X] [IsAffine R] (s t : R ⟶ X)
    [IsFinite s]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b) :
    s.appTop.hom.range ⊔ t.appTop.hom.range = ⊤ := by
  classical
  set B₀ : Subring Γ(R, ⊤) := s.appTop.hom.range ⊔ t.appTop.hom.range with hB₀
  let s₀ : Γ(X, ⊤) →+* B₀ := s.appTop.hom.codRestrict B₀ (fun a => by
    rw [hB₀]; exact (le_sup_left : s.appTop.hom.range ≤ _) ⟨a, rfl⟩)
  let t₀ : Γ(X, ⊤) →+* B₀ := t.appTop.hom.codRestrict B₀ (fun a => by
    rw [hB₀]; exact (le_sup_right : t.appTop.hom.range ≤ _) ⟨a, rfl⟩)
  let incl : CommRingCat.of B₀ ⟶ Γ(R, ⊤) := CommRingCat.ofHom B₀.subtype
  have hfacs : s.appTop = CommRingCat.ofHom s₀ ≫ incl := by ext; rfl
  have hfact : t.appTop = CommRingCat.ofHom t₀ ≫ incl := by ext; rfl
  have hnat : ∀ f : R ⟶ X, R.isoSpec.inv ≫ f = Spec.map f.appTop ≫ X.isoSpec.inv := fun f => by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (Scheme.isoSpec_hom_naturality f).symm
  have : Epi incl := by
    constructor
    intro T φ ψ h
    have key : Spec.map φ ≫ R.isoSpec.inv = Spec.map ψ ≫ R.isoSpec.inv := by
      apply hmono
      · simp only [Category.assoc, hnat, ← Spec.map_comp_assoc]
        rw [hfacs, Category.assoc, Category.assoc, h]
      · simp only [Category.assoc, hnat, ← Spec.map_comp_assoc]
        rw [hfact, Category.assoc, Category.assoc, h]
    have : Spec.map φ = Spec.map ψ := by
      simpa using congrArg (· ≫ R.isoSpec.hom) key
    exact Spec.map_injective this
  have hfin : RingHom.Finite incl.hom := by
    have h₁ : RingHom.Finite s.appTop.hom :=
      s.finite_appTop
    have hfac : incl.hom.comp s₀ = s.appTop.hom := RingHom.ext fun _ => rfl
    rw [← hfac] at h₁
    exact RingHom.Finite.of_comp_finite h₁
  have hsurj : Function.Surjective incl.hom := RingHom.surjective_of_epi_of_finite incl hfin
  rw [eq_top_iff]
  rintro b -
  obtain ⟨⟨b₀, hb₀⟩, rfl⟩ := hsurj b
  exact hb₀

theorem equivalence_ringPoints {X R : Scheme.{u}} [IsAffine X] [IsAffine R] (s t : R ⟶ X)
    (hequiv : ∀ T : Scheme.{u},
      Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y)
    (T : Type u) [CommRing T] :
    Equivalence fun x y : Γ(X, ⊤) →+* T =>
      ∃ φ : Γ(R, ⊤) →+* T, φ.comp s.appTop.hom = x ∧ φ.comp t.appTop.hom = y := by
  let Φ : (Γ(X, ⊤) →+* T) → (Spec (.of T) ⟶ X) := fun x =>
    Spec.map (CommRingCat.ofHom x) ≫ X.isoSpec.inv
  let ΦR : (Γ(R, ⊤) →+* T) → (Spec (.of T) ⟶ R) := fun φ =>
    Spec.map (CommRingCat.ofHom φ) ≫ R.isoSpec.inv
  have hnat : ∀ f : R ⟶ X, R.isoSpec.inv ≫ f = Spec.map f.appTop ≫ X.isoSpec.inv := fun f => by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (Scheme.isoSpec_hom_naturality f).symm
  have hΦ : ∀ (f : R ⟶ X) (φ : Γ(R, ⊤) →+* T), ΦR φ ≫ f = Φ (φ.comp f.appTop.hom) := fun f φ => by
    simp only [ΦR, Φ, Category.assoc, hnat, ← Spec.map_comp_assoc, CommRingCat.ofHom_comp,
      CommRingCat.ofHom_hom]
  have hsurjR : ∀ ψ : Spec (.of T) ⟶ R, ∃ φ, ΦR φ = ψ := fun ψ => by
    obtain ⟨g, hg⟩ := Spec.map_surjective (ψ ≫ R.isoSpec.hom)
    refine ⟨g.hom, ?_⟩
    simp only [ΦR, CommRingCat.ofHom_hom, hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hΦinj : Function.Injective Φ := fun x y hxy => by
    have h1 : Spec.map (CommRingCat.ofHom x) = Spec.map (CommRingCat.ofHom y) := by
      simpa [Φ] using congrArg (· ≫ X.isoSpec.hom) hxy
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  have key : ∀ x y : Γ(X, ⊤) →+* T,
      (∃ φ : Γ(R, ⊤) →+* T, φ.comp s.appTop.hom = x ∧ φ.comp t.appTop.hom = y) ↔
        (∃ ψ : Spec (.of T) ⟶ R, ψ ≫ s = Φ x ∧ ψ ≫ t = Φ y) := fun x y => by
    constructor
    · rintro ⟨φ, rfl, rfl⟩
      exact ⟨ΦR φ, hΦ s φ, hΦ t φ⟩
    · rintro ⟨ψ, h1, h2⟩
      obtain ⟨φ, rfl⟩ := hsurjR ψ
      exact ⟨φ, hΦinj (by rw [← hΦ, h1]), hΦinj (by rw [← hΦ, h2])⟩
  have E := hequiv (Spec (.of T))
  exact
    { refl := fun x => (key x x).2 (E.refl _)
      symm := fun h => (key _ _).2 (E.symm ((key _ _).1 h))
      trans := fun h h' => (key _ _).2 (E.trans ((key _ _).1 h) ((key _ _).1 h')) }

theorem main {X R : Scheme.{u}} [IsAffine X] (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) := by
  have : IsAffine R := isAffine_of_isAffineHom s
  set A : Type u := ↑Γ(X, ⊤) with hA
  set B : Type u := ↑Γ(R, ⊤) with hB
  let sr : A →+* B := s.appTop.hom
  let tr : A →+* B := t.appTop.hom
  let C : Subring A := sr.eqLocus tr
  obtain ⟨hs, hs'⟩ := finite_projective_appTop s
  obtain ⟨ht, ht'⟩ := finite_projective_appTop t
  have hgen := range_sup_range_eq_top s t hmono
  have heq := equivalence_ringPoints s t hequiv
  have hinj : Function.Injective (algebraMap C A) := Subtype.val_injective
  have hinv : ∀ a : A, sr a = tr a ↔ a ∈ Set.range (algebraMap C A) := fun a => by
    constructor
    · intro h; exact ⟨⟨a, h⟩, rfl⟩
    · rintro ⟨c, rfl⟩; exact c.2
  obtain ⟨hfin, hproj, hff, hpo⟩ :=
    RingHom.isPushout_eqLocus_of_finiteLocallyFree_equivalenceRelation sr tr hs hs' ht ht' hgen heq
      hinj hinv
  let ι : CommRingCat.of C ⟶ Γ(X, ⊤) := CommRingCat.ofHom (algebraMap C A)
  have hιs : ι ≫ s.appTop = ι ≫ t.appTop := by
    ext c
    exact c.2
  let p : X ⟶ Spec (.of C) := X.isoSpec.hom ≫ Spec.map ι
  have w : s ≫ p = t ≫ p := by
    simp only [p, ← Category.assoc, ← Scheme.isoSpec_hom_naturality]
    simp only [Category.assoc, ← Spec.map_comp, hιs]
  have hι_fin : RingHom.Finite ι.hom := RingHom.finite_algebraMap.mpr hfin
  have hι_ff : ι.hom.FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr hff
  have : Module.FinitePresentation C A := Module.finitePresentation_of_projective C A
  have hι_fp : RingHom.FinitePresentation ι.hom :=
    RingHom.finitePresentation_algebraMap.mpr inferInstance
  have : IsFinite (Spec.map ι) := (IsFinite.SpecMap_iff ι).mpr hι_fin
  have : Flat (Spec.map ι) := ((flat_and_surjective_SpecMap_iff ι).mpr hι_ff).1
  have : Surjective (Spec.map ι) := ((flat_and_surjective_SpecMap_iff ι).mpr hι_ff).2
  have : LocallyOfFinitePresentation (Spec.map ι) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr hι_fp
  have : IsFinite p := inferInstance
  have : Flat p := inferInstance
  have : Surjective p := inferInstance
  have : LocallyOfFinitePresentation p := inferInstance
  have hpb : IsPullback (Spec.map s.appTop) (Spec.map t.appTop) (Spec.map ι) (Spec.map ι) :=
    isPullback_SpecMap_of_isPushout ι ι s.appTop t.appTop hpo
  have hker : IsPullback s t p p := by
    refine hpb.of_iso R.isoSpec.symm X.isoSpec.symm X.isoSpec.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simpa [Iso.symm_hom] using (Scheme.isoSpec_inv_naturality s)
    · simpa [Iso.symm_hom] using (Scheme.isoSpec_inv_naturality t)
    · simp [p]
    · simp [p]
  have hk : IsKernelPair p s t := hker
  exact ⟨Spec (.of C), inferInstance, p, w, inferInstance, inferInstance, inferInstance,
    inferInstance, hker, ⟨hk.toCoequalizer (regularEpiOfEffectiveEpi p)⟩⟩

end Q1AFF

end Scheme_exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
theorem
    AlgebraicGeometry.Scheme.exists_affine_quotient_of_finiteLocallyFree_equivalenceRelation
    {X R : Scheme.{u}} [IsAffine X] (s t : R ⟶ X)
    [IsFinite s] [Flat s] [LocallyOfFinitePresentation s]
    [IsFinite t] [Flat t] [LocallyOfFinitePresentation t]
    (hmono : ∀ {T : Scheme.{u}} (a b : T ⟶ R), a ≫ s = b ≫ s → a ≫ t = b ≫ t → a = b)
    (hequiv : ∀ T : Scheme.{u},
      Equivalence fun x y : T ⟶ X => ∃ φ : T ⟶ R, φ ≫ s = x ∧ φ ≫ t = y) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (p : X ⟶ Y) (w : s ≫ p = t ≫ p),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      IsPullback s t p p ∧ Nonempty (IsColimit (Cofork.ofπ p w)) :=
  Q1AFF.main s t hmono hequiv
end
end ProofImplementation

end Src_DotTwoNeronPort100

section Src_DotTwoNeronPort144

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

namespace AlgebraicGeometry
namespace DescentAction

variable {S S' : Scheme.{u}} (s : S' ⟶ S)
  (G : (Over S)ᵒᵖ ⥤ Type (u + 1))

def Matching (T : Over S)
    (z : G.obj (op ((Over.map s).obj ((Over.pullback s).obj T)))) : Prop :=
  ∀ ⦃W : Over S⦄ (g₁ g₂ : W ⟶ (Over.map s).obj ((Over.pullback s).obj T)),
    g₁ ≫ coverT s T = g₂ ≫ coverT s T → G.map g₁.op z = G.map g₂.op z

variable {X' : Scheme.{u}} (x' : X' ⟶ S')
  (hX' : ((Over.map s).op ⋙ G).RepresentableBy (Over.mk x'))
  {X : Scheme.{u}} (f : X ⟶ S) (e : pullback f s ≅ X')
  (he : e.hom ≫ x' = pullback.snd f s)

def localPoint {T : Over S} (m : T ⟶ Over.mk f) :
    G.obj (op ((Over.map s).obj ((Over.pullback s).obj T))) :=
  hX'.homEquiv (bc s x' f e he m)

theorem localPoint_eq_map_univBC {T : Over S} (m : T ⟶ Over.mk f) :
    localPoint s G x' hX' f e he m =
      G.map ((Over.map s).map ((Over.pullback s).map m)).op
        (univBC s G x' hX' f e he) := by
  rw [localPoint, homEquiv_eq_map_univ, bc, Functor.map_comp, op_comp,
    G.map_comp, types_comp_apply, univBC]

theorem localPoint_injective {T : Over S} [Epi (pullback.fst T.hom s)] :
    Function.Injective (localPoint s G x' hX' f e he (T := T)) := by
  intro m₁ m₂ h
  have h' : bc s x' f e he m₁ = bc s x' f e he m₂ := hX'.homEquiv.injective h
  have h'' := congrArg (fun k => k.left) h'
  change (bc s x' f e he m₁).left = (bc s x' f e he m₂).left at h''
  rw [bc_left, bc_left] at h''
  have h₃ := (cancel_mono e.hom).1 h''
  have h₄ := congrArg (fun k => k ≫ pullback.fst f s) h₃
  have h₅ : pullback.fst T.hom s ≫ m₁.left = pullback.fst T.hom s ≫ m₂.left :=
    ((pullback.lift_fst _ _ _).symm.trans h₄).trans (pullback.lift_fst _ _ _)
  ext
  exact (cancel_epi (pullback.fst T.hom s)).1 h₅

variable (hcompat : eRel s x' f e he ≫ repAct s G x' hX' =
  (canonical s f).act ≫ e.hom)

include hcompat in
theorem localPoint_matching {T : Over S} (m : T ⟶ Over.mk f) :
    Matching s G T (localPoint s G x' hX' f e he m) := by
  intro W g₁ g₂ hg
  rw [localPoint_eq_map_univBC]
  let b := (Over.map s).map ((Over.pullback s).map m)
  have hb : b ≫ cover s f = coverT s T ≫ m := (coverT_comp s f m).symm
  have hpair : (g₁ ≫ b) ≫ cover s f = (g₂ ≫ b) ≫ cover s f := by
    rw [Category.assoc, Category.assoc, hb, ← Category.assoc, ← Category.assoc, hg]
  have h := univBC_compatible s G x' hX' f e he hcompat (g₁ ≫ b) (g₂ ≫ b) hpair
  simpa only [op_comp, G.map_comp, types_comp_apply, b] using h

theorem matching_flip {T : Over S}
    (z : G.obj (op ((Over.map s).obj ((Over.pullback s).obj T))))
    (hz : Matching s G T z) :
    flipMap s T.hom ≫ leftHom s x' (hX'.homEquiv.symm z) =
      nRel s x' (hX'.homEquiv.symm z) ≫ repAct s G x' hX' := by
  let n := hX'.homEquiv.symm z
  have hn : hX'.homEquiv n = z := Equiv.apply_symm_apply _ _
  let ET : Over S' := Over.mk (pullback.snd (pullback.snd T.hom s ≫ s) s)
  let flipO : ET ⟶ (Over.pullback s).obj T :=
    Over.homMk (flipMap s T.hom) (flipMap_snd s T.hom)
  let nRelO : ET ⟶ Over.mk (pullback.snd (x' ≫ s) s) :=
    Over.homMk (nRel s x' n) (nRel_snd s x' n)
  let fstTS : (Over.map s).obj ET ⟶ (Over.map s).obj ((Over.pullback s).obj T) :=
    Over.homMk (pullback.fst _ _) pullback.condition
  have h₁ : (Over.map s).map flipO ≫ coverT s T = fstTS ≫ coverT s T := by
    ext
    exact flipMap_fst s T.hom
  have h₂ : (Over.map s).map nRelO ≫ fstOver s x' = fstTS ≫ (Over.map s).map n := by
    ext
    exact nRel_fst s x' n
  have key : flipO ≫ n = nRelO ≫ repActOver s G x' hX' := by
    apply hX'.homEquiv.injective
    rw [hX'.homEquiv_comp, hX'.homEquiv_comp, repActOver]
    simp only [Equiv.apply_symm_apply]
    rw [hn]
    change G.map ((Over.map s).map flipO).op z =
      G.map ((Over.map s).map nRelO).op (G.map (fstOver s x').op (univ s G x' hX'))
    rw [← types_comp_apply (G.map _) (G.map ((Over.map s).map nRelO).op),
      ← G.map_comp, ← op_comp, h₂, op_comp, G.map_comp, types_comp_apply,
      ← homEquiv_eq_map_univ]
    change G.map ((Over.map s).map flipO).op z =
      G.map fstTS.op (hX'.homEquiv (hX'.homEquiv.symm z))
    rw [Equiv.apply_symm_apply]
    exact hz _ _ h₁
  exact congrArg (fun k => k.left) key

theorem matching_desc_condition
    (hcompat : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫ e.hom)
    {T : Over S}
    (z : G.obj (op ((Over.map s).obj ((Over.pullback s).obj T))))
    (hz : Matching s G T z) {W : Scheme.{u}} (g₁ g₂ : W ⟶ pullback T.hom s)
    (hg : g₁ ≫ pullback.fst T.hom s = g₂ ≫ pullback.fst T.hom s) :
    g₁ ≫ (leftHom s x' (hX'.homEquiv.symm z) ≫ e.inv ≫ pullback.fst f s) =
      g₂ ≫ (leftHom s x' (hX'.homEquiv.symm z) ≫ e.inv ≫ pullback.fst f s)
        := by
  set n := hX'.homEquiv.symm z with hn
  have w : g₁ ≫ pullback.snd T.hom s ≫ s = (g₂ ≫ pullback.snd T.hom s) ≫ s := by
    have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hg; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [Category.assoc, ← pullback.condition, hra1]
  let ρ : W ⟶ pullback (pullback.snd T.hom s ≫ s) s := pullback.lift g₁ (g₂ ≫ pullback.snd T.hom s)
    w
  have hρ₁ : g₁ = ρ ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
  have hρ₂ : g₂ = ρ ≫ flipMap s T.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, flipMap_fst, pullback.lift_fst_assoc]
      exact hg.symm
    · rw [Category.assoc, flipMap_snd]
      exact (pullback.lift_snd _ _ _).symm
  have heinv : e.inv ≫ pullback.snd f s = x' := by rw [← he, Iso.inv_hom_id_assoc]
  let N : pullback T.hom s ⟶ pullback f s := leftHom s x' n ≫ e.inv
  have hN₂ : N ≫ pullback.snd f s = pullback.snd T.hom s := by
    change (leftHom s x' n ≫ e.inv) ≫ pullback.snd f s = _
    rw [Category.assoc, heinv, leftHom_comp]
  let NS : pullback (pullback.snd T.hom s ≫ s) s ⟶ pullback (pullback.snd f s ≫ s) s :=
    pullback.map _ _ _ _ N (𝟙 _) (𝟙 _) (by have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hN₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); rw [Category.comp_id, hra2])
      (by rw [Category.comp_id, Category.id_comp])
  have hNS₁ : NS ≫ pullback.fst _ _ = pullback.fst _ _ ≫ N := pullback.lift_fst _ _ _
  have hNS₂ : NS ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans
    (Category.comp_id _)
  have hN : NS ≫ eRel s x' f e he = nRel s x' n := by
    apply pullback.hom_ext
    · rw [Category.assoc, eRel_fst, nRel_fst, ← Category.assoc, hNS₁, Category.assoc]
      change pullback.fst _ _ ≫ (leftHom s x' n ≫ e.inv) ≫ e.hom = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, eRel_snd, nRel_snd, hNS₂]
  rw [hρ₁, hρ₂, Category.assoc, Category.assoc]
  congr 1
  have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (matching_flip s G x' hX' z hz); (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra3); have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hcompat; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra4); rw [hra3, ← hN, Category.assoc,
    hra4, Iso.hom_inv_id_assoc]
  change _ = NS ≫ flipMap s f ≫ pullback.fst f s
  have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hNS₁; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra5); rw [flipMap_fst, hra5]
  simp only [N, Category.assoc]

theorem exists_localPoint_of_matching
    (hcompat : eRel s x' f e he ≫ repAct s G x' hX' = (canonical s f).act ≫
  e.hom)
    {T : Over S} [EffectiveEpi (pullback.fst T.hom s)]
    (z : G.obj (op ((Over.map s).obj ((Over.pullback s).obj T))))
    (hmatch : Matching s G T z) :
    ∃ m : T ⟶ Over.mk f, localPoint s G x' hX' f e he m = z := by
  set n := hX'.homEquiv.symm z with hn
  have hz : hX'.homEquiv n = z := Equiv.apply_symm_apply _ _
  have heinv : e.inv ≫ pullback.snd f s = x' := by rw [← he, Iso.inv_hom_id_assoc]
  let N : pullback T.hom s ⟶ pullback f s := leftHom s x' n ≫ e.inv
  have hN₂ : N ≫ pullback.snd f s = pullback.snd T.hom s := by
    change (leftHom s x' n ≫ e.inv) ≫ pullback.snd f s = _
    rw [Category.assoc, heinv, leftHom_comp]
  let a : pullback T.hom s ⟶ X := leftHom s x' n ≫ e.inv ≫ pullback.fst f s
  let ml : T.left ⟶ X := EffectiveEpi.desc (pullback.fst T.hom s) a
    (fun g₁ g₂ hg => matching_desc_condition s G x' hX' f e he hcompat z hmatch g₁ g₂ hg)
  have hml : pullback.fst T.hom s ≫ ml = a := EffectiveEpi.fac _ _ _
  have hmf : ml ≫ f = T.hom := by
    apply (cancel_epi (pullback.fst T.hom s)).1
    rw [← Category.assoc, hml]
    change ((leftHom s x' n ≫ e.inv) ≫ pullback.fst f s) ≫ f = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hN₂]
    exact pullback.condition.symm
  let m : T ⟶ Over.mk f := Over.homMk ml hmf
  have hlift : pullback.lift (pullback.fst T.hom s ≫ ml) (pullback.snd T.hom s)
      (by rw [Category.assoc, hmf]; exact pullback.condition) = N := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hml]
      change (leftHom s x' n ≫ e.inv) ≫ pullback.fst f s = N ≫ pullback.fst f s
      rfl
    · rw [pullback.lift_snd, hN₂]
  have hbc : bc s x' f e he m = n := by
    ext
    change pullback.lift (pullback.fst T.hom s ≫ ml) (pullback.snd T.hom s) _ ≫ e.hom = leftHom s
      x' n
    rw [hlift]
    change (leftHom s x' n ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨m, by rw [localPoint, hbc, hz]⟩

def matchingEquiv {T : Over S} [EffectiveEpi (pullback.fst T.hom s)] :
    (T ⟶ Over.mk f) ≃
      {z : G.obj (op ((Over.map s).obj ((Over.pullback s).obj T))) // Matching s G T z} :=
  Equiv.ofBijective
    (fun m => ⟨localPoint s G x' hX' f e he m,
      localPoint_matching s G x' hX' f e he hcompat m⟩)
    ⟨fun _ _ h => localPoint_injective s G x' hX' f e he (congrArg Subtype.val h),
      fun z => by
        obtain ⟨m, hm⟩ := exists_localPoint_of_matching s G x' hX' f e he hcompat z.1 z.2
        exact ⟨m, Subtype.ext hm⟩⟩

end DescentAction
end AlgebraicGeometry

end

end Src_DotTwoNeronPort144

section Src_DotTwoNeronPort196

section

namespace AbelianVarieties
namespace NOSProofs
namespace GeometricPointLifting
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end GeometricPointLifting
end NOSProofs
end AbelianVarieties
end

section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.GeometricPointLifting
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem AlgebraicGeometry.exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
        [Surjective f]
    (y : Spec (.of K) ⟶ Y) :
    ∃ x : Spec (.of K) ⟶ X, x ≫ f = y := by
  have hne : Nonempty ↑(pullback f y) := by
    obtain ⟨z, -⟩ := (pullback.snd f y).surjective (IsLocalRing.closedPoint K)
    exact ⟨z⟩
  obtain ⟨-, s, hs, -⟩ :=
    (AlgebraicGeometry.dense_setOf_exists_section_of_isAlgClosed (pullback.snd f y)).nonempty
  exact ⟨s ≫ pullback.fst f y, by have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hs; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [Category.assoc, pullback.condition, hra1]⟩

end

section
namespace AbelianVarieties
namespace NOSProofs
namespace GeometricPointLifting
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end GeometricPointLifting
end NOSProofs
end AbelianVarieties
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace ClosedPointSurjectivity
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Topology

universe u

namespace AlgebraicGeometry
end AlgebraicGeometry
end ClosedPointSurjectivity
end NOSProofs
end AbelianVarieties
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Topology
namespace AbelianVarieties
namespace NOSProofs
namespace ClosedPointSurjectivity
universe u
namespace AlgebraicGeometry
namespace SurjClosedPoints
end SurjClosedPoints
end AlgebraicGeometry
end ClosedPointSurjectivity
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Topology
namespace AbelianVarieties
namespace NOSProofs
namespace ClosedPointSurjectivity
universe u
namespace AlgebraicGeometry
namespace SurjClosedPoints

section TopLemmas

variable {X : Type*} [TopologicalSpace X]

def FinLC (s : Set X) : Prop :=
  ∃ S : Set (Set X), S.Finite ∧ (∀ z ∈ S, IsLocallyClosed z) ∧ s = ⋃₀ S

theorem FinLC.of_isLocallyClosed {s : Set X} (hs : IsLocallyClosed s) : FinLC s :=
  ⟨{s}, Set.finite_singleton s, (by
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact hs), (Set.sUnion_singleton s).symm⟩

theorem FinLC.union {s t : Set X} (hs : FinLC s) (ht : FinLC t) : FinLC (s ∪ t) := by
  obtain ⟨S, hSf, hSl, rfl⟩ := hs
  obtain ⟨T, hTf, hTl, rfl⟩ := ht
  refine ⟨S ∪ T, hSf.union hTf, ?_, (Set.sUnion_union S T).symm⟩
  rintro z (hz | hz)
  exacts [hSl z hz, hTl z hz]

theorem FinLC.inter {s t : Set X} (hs : FinLC s) (ht : FinLC t) : FinLC (s ∩ t) := by
  obtain ⟨S, hSf, hSl, rfl⟩ := hs
  obtain ⟨T, hTf, hTl, rfl⟩ := ht
  refine ⟨Set.image2 (· ∩ ·) S T, hSf.image2 _ hTf, ?_, ?_⟩
  · rintro z ⟨a, ha, b, hb, rfl⟩
    exact (hSl a ha).inter (hTl b hb)
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_image2,
        exists_exists_and_exists_and_eq_and]
    constructor
    · rintro ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
      exact ⟨a, ha, b, hb, hxa, hxb⟩
    · rintro ⟨a, ha, b, hb, hxa, hxb⟩
      exact ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩

theorem finLC_and_compl_of_isConstructible {s : Set X} (hs : IsConstructible s) :
    FinLC s ∧ FinLC sᶜ := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    exact ⟨.of_isLocallyClosed hU.isLocallyClosed, .of_isLocallyClosed
        hU.isClosed_compl.isLocallyClosed⟩
  | union s _ t _ hs ht =>
    refine ⟨hs.1.union ht.1, ?_⟩
    rw [Set.compl_union]
    exact hs.2.inter ht.2
  | compl s _ hs =>
    rw [compl_compl]
    exact ⟨hs.2, hs.1⟩

theorem nonempty_inter_closedPoints_of_isConstructible [JacobsonSpace X] {s : Set X}
    (hs : IsConstructible s) (hne : s.Nonempty) : (s ∩ closedPoints X).Nonempty := by
  obtain ⟨S, -, hSl, rfl⟩ := (finLC_and_compl_of_isConstructible hs).1
  obtain ⟨x, z, hz, hxz⟩ := hne
  obtain ⟨y, hyz, hyc⟩ := nonempty_inter_closedPoints ⟨x, hxz⟩ (hSl z hz)
  exact ⟨y, ⟨z, hz, hyz⟩, hyc⟩

theorem nonempty_inter_closedPoints_of_isLocallyConstructible [JacobsonSpace X] {s : Set X}
    (hs : IsLocallyConstructible s) (hne : s.Nonempty) : (s ∩ closedPoints X).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, hUx, hUo, hUc⟩ := hs x
  have : JacobsonSpace U := .of_isOpenEmbedding hUo.isOpenEmbedding_subtypeVal
  have hxU : x ∈ U := mem_of_mem_nhds hUx
  obtain ⟨y, hys, hyc⟩ :=
    nonempty_inter_closedPoints_of_isConstructible hUc ⟨⟨x, hxU⟩, show (⟨x, hxU⟩ : U).1 ∈ s from hx⟩
  refine ⟨y.1, hys, ?_⟩
  have := hUo.isOpenEmbedding_subtypeVal.preimage_closedPoints (X := U) (Y := X)
  rw [← this] at hyc
  exact hyc

end TopLemmas

theorem isLocallyConstructible_compl {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsLocallyConstructible s) : IsLocallyConstructible sᶜ := by
  intro x
  obtain ⟨U, hUx, hUo, hUc⟩ := hs x
  refine ⟨U, hUx, hUo, ?_⟩
  have e : (Subtype.val ⁻¹' sᶜ : Set U) = (Subtype.val ⁻¹' s : Set U)ᶜ := rfl
  rw [e]
  exact hUc.compl

theorem surjective_of_closedPoints_subset_range {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [JacobsonSpace Y]
    (h : closedPoints Y ⊆ Set.range f.base) : Surjective f := by
  refine ⟨fun y => ?_⟩
  by_contra hy
  have hlc : IsLocallyConstructible (Set.range f.base) := by
    simpa only [Set.image_univ] using
      f.isLocallyConstructible_image (s := Set.univ) IsLocallyConstructible.univ
  have hne : ((Set.range f.base)ᶜ).Nonempty := ⟨y, hy⟩
  obtain ⟨z, hz, hzc⟩ :=
    nonempty_inter_closedPoints_of_isLocallyConstructible (isLocallyConstructible_compl hlc) hne
  exact hz (h hzc)

end SurjClosedPoints
end AlgebraicGeometry
end ClosedPointSurjectivity
end NOSProofs
end AbelianVarieties
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Topology
namespace AbelianVarieties
namespace NOSProofs
namespace ClosedPointSurjectivity
universe u

end ClosedPointSurjectivity
end NOSProofs
end AbelianVarieties
end
end

section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Topology
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.ClosedPointSurjectivity
universe u
open AlgebraicGeometry.SurjClosedPoints in
theorem AlgebraicGeometry.surjective_of_closedPoints_subset_range {X Y : Scheme.{u}} (f : X
    ⟶ Y)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [JacobsonSpace Y]
    (h : closedPoints Y ⊆ Set.range f.base) : Surjective f :=
  AlgebraicGeometry.SurjClosedPoints.surjective_of_closedPoints_subset_range f h

end

section
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Topology
namespace AbelianVarieties
namespace NOSProofs
namespace ClosedPointSurjectivity
universe u

end ClosedPointSurjectivity
end NOSProofs
end AbelianVarieties
end
namespace AbelianVarieties
namespace NOSProofs
end NOSProofs
end AbelianVarieties
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace OpenMaximalSpectrum
open scoped TensorProduct

universe u v w

end OpenMaximalSpectrum
end NOSProofs
end AbelianVarieties
end

section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.OpenMaximalSpectrum
open scoped TensorProduct
universe u v w
theorem PrimeSpectrum.eq_univ_of_isOpen_of_nonempty_of_forall_isMaximal
    {A : Type u} [CommRing A] [IsJacobsonRing A]
    (U : Set (PrimeSpectrum A)) (hU : IsOpen U) (hne : U.Nonempty)
    (htrans : ∀ P Q : PrimeSpectrum A, P.asIdeal.IsMaximal → Q.asIdeal.IsMaximal → P ∈ U → Q ∈ U) :
    U = Set.univ := by
  classical
  obtain ⟨P, hP⟩ := hne
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp (isClosed_compl_iff.mpr hU)
  have hPnot : ¬ (s ⊆ (P.asIdeal : Set A)) := by
    intro h
    have : P ∈ Uᶜ := by rw [hs]; exact (PrimeSpectrum.mem_zeroLocus _ _).mpr h
    exact this hP
  rw [Set.not_subset] at hPnot
  obtain ⟨f, hfs, hfP⟩ := hPnot
  have hfrad : f ∉ (⊥ : Ideal A).radical := fun h => hfP (by
    have h' : f ∈ nilradical A := h
    exact nilradical_le_prime P.asIdeal h')
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Submodule.mem_sInf] at hfrad
  push Not at hfrad
  obtain ⟨M, ⟨-, hM⟩, hfM⟩ := hfrad
  have hMU : (⟨M, hM.isPrime⟩ : PrimeSpectrum A) ∈ U := by
    by_contra h
    have h' : (⟨M, hM.isPrime⟩ : PrimeSpectrum A) ∈ Uᶜ := h
    rw [hs, PrimeSpectrum.mem_zeroLocus] at h'
    exact hfM (h' hfs)
  apply Set.eq_univ_of_forall
  intro Q
  by_contra hQ
  have hQz : s ⊆ (Q.asIdeal : Set A) := by
    have h' : Q ∈ Uᶜ := hQ
    rw [hs, PrimeSpectrum.mem_zeroLocus] at h'
    exact h'
  obtain ⟨M', hM', hQM'⟩ := Q.asIdeal.exists_le_maximal Q.isPrime.ne_top
  have hM'U : (⟨M', hM'.isPrime⟩ : PrimeSpectrum A) ∈ U :=
    htrans ⟨M, hM.isPrime⟩ ⟨M', hM'.isPrime⟩ hM hM' hMU
  have hM'c : (⟨M', hM'.isPrime⟩ : PrimeSpectrum A) ∈ Uᶜ := by
    rw [hs, PrimeSpectrum.mem_zeroLocus]
    intro a ha
    exact hQM' (hQz ha)
  exact hM'c hM'U

end

section
namespace AbelianVarieties
namespace NOSProofs
namespace OpenMaximalSpectrum
open scoped TensorProduct
universe u v w

end OpenMaximalSpectrum
end NOSProofs
end AbelianVarieties
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace ConstructibleSpecialization
open Topology

universe u

end ConstructibleSpecialization
end NOSProofs
end AbelianVarieties
end

section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.ConstructibleSpecialization
open Topology
universe u
theorem Topology.IsConstructible.mem_of_mem_closure_of_forall_specializes
    {X : Type u} [TopologicalSpace X] {s : Set X} (hs : Topology.IsConstructible s)
    {x : X} (hx : x ∈ closure s) (hgen : ∀ y ∈ s, x ⤳ y) : x ∈ s := by
  revert hx hgen
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun s hs t ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    intro hx hgen
    have hxV : x ∉ V := fun h =>
      (closure_minimal (s := U \ V) (fun _ hz => hz.2) hV.1.isClosed_compl hx) h
    obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hx⟩
    exact ⟨(hgen y hy).mem_open hU.1 hy.1, hxV⟩
  | sup s _ t _ hs' ht' =>
    intro hx hgen
    change x ∈ closure (s ∪ t) at hx
    rw [closure_union] at hx
    rcases hx with hx | hx
    · exact Or.inl (hs' hx fun y hy => hgen y (Or.inl hy))
    · exact Or.inr (ht' hx fun y hy => hgen y (Or.inr hy))

end

section
namespace AbelianVarieties
namespace NOSProofs
namespace ConstructibleSpecialization
open Topology
universe u

end ConstructibleSpecialization
end NOSProofs
end AbelianVarieties
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace ClosedPointResidueLifting
universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

end ClosedPointResidueLifting
end NOSProofs
end AbelianVarieties
end

section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.ClosedPointResidueLifting
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
theorem AlgebraicGeometry.Scheme.exists_SpecMap_comp_eq_of_isAlgClosed_of_isClosed_singleton
    {k₀ : Type u} [Field k₀] {F : Scheme.{u}} (f : F ⟶ Spec (CommRingCat.of k₀))
        [LocallyOfFiniteType f]
    (k : Type u) [Field k] [Algebra k₀ k] [IsAlgClosed k]
    (y : F) (hy : IsClosed ({y} : Set F)) :
    ∃ z : Spec (CommRingCat.of k) ⟶ F,
      z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k₀ k)) ∧ z.base (IsLocalRing.closedPoint k) =
          y := by
  set g := F.fromSpecResidueField y ≫ f with hg
  have hfin : IsFinite g := by
    have := isClosed_singleton_iff_isClosedImmersion.mp hy
    exact (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace (f := g)).mpr inferInstance
  let φ : CommRingCat.of k₀ ⟶ F.residueField y := Spec.preimage g
  have hφ : Spec.map φ = g := Spec.map_preimage g
  have hint : φ.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hφ]
    infer_instance
  let : Algebra k₀ (F.residueField y) := φ.hom.toAlgebra
  have : Algebra.IsIntegral k₀ (F.residueField y) := ⟨hint⟩
  let ψ : F.residueField y →ₐ[k₀] k := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ F.fromSpecResidueField y, ?_, ?_⟩
  · rw [Category.assoc, ← hg, ← hφ, ← Spec.map_comp]
    congr 1
    ext a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    exact ψ.commutes a
  · have hmem : (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ F.fromSpecResidueField y).base
        (IsLocalRing.closedPoint k) ∈ Set.range (F.fromSpecResidueField y).base :=
      ⟨(Spec.map (CommRingCat.ofHom ψ.toRingHom)).base (IsLocalRing.closedPoint k), rfl⟩
    rw [Scheme.range_fromSpecResidueField] at hmem
    exact hmem

end

section
namespace AbelianVarieties
namespace NOSProofs
namespace ClosedPointResidueLifting
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

end ClosedPointResidueLifting
end NOSProofs
end AbelianVarieties
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace GeometricPointSurjectivity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

universe u

end GeometricPointSurjectivity
end NOSProofs
end AbelianVarieties
end

section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.GeometricPointSurjectivity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
universe u
theorem AlgebraicGeometry.surjective_of_forall_exists_comp_eq_of_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (h : ∀ y : Spec (CommRingCat.of K) ⟶ Y, y ≫ g = 𝟙 _ →
      ∃ x : Spec (CommRingCat.of K) ⟶ X, x ≫ f = y) :
    Surjective f := by
  have hJ : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  have hN : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have hfp : LocallyOfFinitePresentation f := inferInstance
  refine AlgebraicGeometry.surjective_of_closedPoints_subset_range f fun y hy => ?_
  obtain ⟨x, hx⟩ := h (pointOfClosedPoint g y hy) (pointOfClosedPoint_comp g y hy)
  let p : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  refine ⟨x p, ?_⟩
  calc
    f (x p) = (x ≫ f) p := (Scheme.Hom.comp_apply x f p).symm
    _ = pointOfClosedPoint g y hy p :=
      congrArg (fun φ : Spec (CommRingCat.of K) ⟶ Y => φ p) hx
    _ = y := pointOfClosedPoint_apply g y hy p

end

section
namespace AbelianVarieties
namespace NOSProofs
namespace GeometricPointSurjectivity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
universe u

end GeometricPointSurjectivity
end NOSProofs
end AbelianVarieties
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace ConstructibleImageSpecialization
open CategoryTheory AlgebraicGeometry Topology

universe u

end ConstructibleImageSpecialization
end NOSProofs
end AbelianVarieties
end

section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.ConstructibleImageSpecialization
open CategoryTheory AlgebraicGeometry Topology
universe u
theorem AlgebraicGeometry.mem_image_of_mem_closure_image_of_forall_specializes
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [CompactSpace Y] [QuasiSeparatedSpace Y] {C : Set X} (hC : Topology.IsConstructible C)
    {y : Y} (hy : y ∈ closure (f.base '' C)) (hgen : ∀ c ∈ C, y ⤳ f.base c) :
    y ∈ f.base '' C :=
  (f.isConstructible_image hC).mem_of_mem_closure_of_forall_specializes hy
    (by rintro _ ⟨c, hc, rfl⟩; exact hgen c hc)

end

end Src_DotTwoNeronPort196

section Src_DotTwoQuotientInertiaPort10

noncomputable section

namespace EtaleFundamentalGroups.Inertia

universe u v w

private def integralClosureRestrictionRingHom
    (A : Type u) (L : Type v) [CommRing A] [CommRing L] [Algebra A L]
    (f : L →ₐ[A] L) : integralClosure A L →+* integralClosure A L :=
  ((IsIntegralClosure.equiv A (integralClosure A L) L (integralClosure A L)).toAlgHom.comp
    f.mapIntegralClosure).toRingHom

private theorem integralClosureRestrictionRingHom_comp
    (A : Type u) (L : Type v) [CommRing A] [CommRing L] [Algebra A L]
    (f : L →ₐ[A] L) :
    (integralClosure A L).toSubring.subtype.comp (integralClosureRestrictionRingHom A L f) =
      f.toRingHom.comp (integralClosure A L).toSubring.subtype := by
  apply RingHom.ext
  intro b
  change algebraMap (integralClosure A L) L
      (IsIntegralClosure.equiv A (integralClosure A L) L (integralClosure A L)
        (f.mapIntegralClosure b)) = f (b : L)
  exact (IsIntegralClosure.algebraMap_equiv A (integralClosure A L) L
    (integralClosure A L) (f.mapIntegralClosure b)).trans (AlgHom.coe_mapIntegralClosure f b)

section NativeNormalizationCarrier

open SchemeTheory

def normalizationCommAlgInclusion
    (A : Type u) (F : Type w) [CommRing A] [CommRing F] [Algebra A F] :
    normalizationCommAlgCat A F →+* F :=
  subalgebraRingMap (integralClosure A F)

private def normalizationCommAlgRestrictionRingHom
    (A : Type u) (F : Type w) [CommRing A] [CommRing F] [Algebra A F]
    (f : F →ₐ[A] F) : normalizationCommAlgCat A F →+* normalizationCommAlgCat A F :=
  integralClosureRestrictionRingHom A F f

private theorem normalizationCommAlgRestrictionRingHom_comp
    (A : Type u) (F : Type w) [CommRing A] [CommRing F] [Algebra A F]
    (f : F →ₐ[A] F) :
    (normalizationCommAlgInclusion A F).comp (normalizationCommAlgRestrictionRingHom A F f) =
      f.toRingHom.comp (normalizationCommAlgInclusion A F) :=
  integralClosureRestrictionRingHom_comp A F f

end NativeNormalizationCarrier

private theorem galois_fixedSet_isOpen
    (K : Type v) (L : Type w) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (x : L) :
    IsOpen {σ : Gal(L/K) | σ.toRingHom.toFun x = x} := by
  change IsOpen (MulAction.stabilizer Gal(L/K) x : Set Gal(L/K))
  exact stabilizer_isOpen_of_isIntegral x

private theorem continuousSMul_of_open_fixedSets
    {G X : Type w} [Group G] [MulAction G X]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [DiscreteTopology X]
    (hopen : ∀ x : X, IsOpen {g : G | g • x = x}) : ContinuousSMul G X :=
  continuousSMul_iff_stabilizer_isOpen.mpr hopen

section RawNormalizationAction

variable (A : Type u) (K : Type v) (L : Type w)
    [CommRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L]

abbrev normalizationInertiaImageAction [Algebra.IsAlgebraic K L] :
    MulSemiringAction Gal(L/K) (integralClosure A L) :=
  IsIntegralClosure.MulSemiringAction A K L (integralClosure A L)

private local instance s5NIIA [Algebra.IsAlgebraic K L] :
    MulSemiringAction (L ≃ₐ[K] L) (integralClosure A L) :=
  normalizationInertiaImageAction A K L

local instance normalizationInertiaImageTower (E : IntermediateField K L) :
    IsScalarTower A E L :=
  Subalgebra.isScalarTower_mid (S := E.toSubalgebra) (α := A) (β := L)

theorem normalizationInertiaImageAction_comp_inclusion [IsGalois K L]
    (σ : Gal(L/K)) :
    σ.toRingHom.comp (integralClosure A L).toSubring.subtype =
      (integralClosure A L).toSubring.subtype.comp
        (MulSemiringAction.toRingHom Gal(L/K) (integralClosure A L) σ) := by
  exact (integralClosureRestrictionRingHom_comp A L (σ.restrictScalars A).toAlgHom).symm

private theorem normalizationInertiaImageAction_fixed_iff [Algebra.IsAlgebraic K L]
    (σ : Gal(L/K)) (b : integralClosure A L) :
    σ • b = b ↔ σ.toRingHom.toFun (b : L) = (b : L) := by
  have hcoeff := congrArg
    (fun f : integralClosure A L →+* L => f.toFun b)
    (integralClosureRestrictionRingHom_comp A L (σ.restrictScalars A).toAlgHom)
  change ((σ • b : integralClosure A L) : L) = σ.toRingHom.toFun (b : L) at hcoeff
  constructor
  · intro h
    exact hcoeff.symm.trans (congrArg (fun c : integralClosure A L => (c : L)) h)
  · intro h
    apply Subtype.ext
    exact hcoeff.trans h

theorem integralClosure_fixedSet_isOpen_krull [Algebra.IsAlgebraic K L]
    (b : integralClosure A L) : IsOpen {σ : Gal(L/K) | σ • b = b} := by
  have heq : {σ : Gal(L/K) | σ • b = b} =
      {σ : Gal(L/K) | σ.toRingHom.toFun (b : L) = (b : L)} := by
    ext σ
    exact normalizationInertiaImageAction_fixed_iff A K L σ b
  rw [heq]
  exact galois_fixedSet_isOpen K L (b : L)

theorem integralClosure_continuousSMul_krull [Algebra.IsAlgebraic K L]
    [TopologicalSpace (integralClosure A L)] [DiscreteTopology (integralClosure A L)] :
    ContinuousSMul Gal(L/K) (integralClosure A L) :=
  continuousSMul_of_open_fixedSets (integralClosure_fixedSet_isOpen_krull A K L)

private theorem integralClosure_isInvariant_fixingSubgroup [IsGalois K L]
    (E : IntermediateField K L) :
    let : Algebra (integralClosure A E) (integralClosure A L) :=
      (IsScalarTower.toAlgHom A E L).mapIntegralClosure.toRingHom.toAlgebra
    Algebra.IsInvariant (integralClosure A E) (integralClosure A L) E.fixingSubgroup := by
  intro inclusionAction
  constructor
  intro b hb
  have hbE : (b : L) ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    apply (IntermediateField.mem_fixedField_iff (E.fixingSubgroup) (b : L)).mpr
    intro σ hσ
    have h := hb ⟨σ, hσ⟩
    change galRestrict A K L (integralClosure A L) σ b = b at h
    exact (algebraMap_galRestrict_apply A σ b).symm.trans (congrArg Subtype.val h)
  let e : E := ⟨(b : L), hbE⟩
  have he : IsIntegral A e :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A E L)
      (algebraMap E L).injective).mp b.property
  refine ⟨⟨e, he⟩, ?_⟩
  apply Subtype.ext
  rfl

theorem integralClosure_inertia_map_eq_finiteGalois_contraction [IsGalois K L]
    (E : FiniteGaloisIntermediateField K L)
    (Q : Ideal (integralClosure A L)) [Q.IsPrime] :
    (Q.inertia Gal(L/K)).map (AlgEquiv.restrictNormalHom E) =
      (Q.comap (IsScalarTower.toAlgHom A E L).mapIntegralClosure).inertia Gal(E/K) := by
  let : Algebra (integralClosure A E) (integralClosure A L) :=
    (IsScalarTower.toAlgHom A E L).mapIntegralClosure.toRingHom.toAlgebra
  let : TopologicalSpace (integralClosure A L) := ⊥
  have : DiscreteTopology (integralClosure A L) := ⟨rfl⟩
  have : ContinuousSMul Gal(L/K) (integralClosure A L) :=
    integralClosure_continuousSMul_krull A K L
  have : CompactSpace E.toIntermediateField.fixingSubgroup :=
    isCompact_iff_compactSpace.mp
      (IntermediateField.fixingSubgroup_isClosed E.toIntermediateField).isCompact
  have : Algebra.IsInvariant (integralClosure A E) (integralClosure A L)
      E.toIntermediateField.fixingSubgroup :=
    integralClosure_isInvariant_fixingSubgroup A K L E.toIntermediateField
  have hker : E.toIntermediateField.fixingSubgroup ≤
      (AlgEquiv.restrictNormalHom E : Gal(L/K) →* Gal(E/K)).ker :=
    (IntermediateField.restrictNormalHom_ker E.toIntermediateField).ge
  have hcompat : ∀ (σ : Gal(L/K)) (b : integralClosure A E),
      algebraMap (integralClosure A E) (integralClosure A L)
          (AlgEquiv.restrictNormalHom E σ • b) =
        σ • algebraMap (integralClosure A E) (integralClosure A L) b := by
    intro σ b
    apply Subtype.ext
    change algebraMap E L
        (algebraMap (integralClosure A E) E
          (galRestrict A K E (integralClosure A E) (AlgEquiv.restrictNormalHom E σ) b)) =
      algebraMap (integralClosure A L) L
        (galRestrict A K L (integralClosure A L) σ
          ((IsScalarTower.toAlgHom A E L).mapIntegralClosure b))
    rw [algebraMap_galRestrict_apply A, algebraMap_galRestrict_apply A]
    exact AlgEquiv.restrictNormal_commutes σ E (algebraMap (integralClosure A E) E b)
  exact SchemeTheory.map_inertia_of_surjective_of_profinite
    (AlgEquiv.restrictNormalHom E) E.toIntermediateField.fixingSubgroup
    (Q.under (integralClosure A E)) Q
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) L) hker hcompat

end RawNormalizationAction

section NativeNormalizationAction

open SchemeTheory

abbrev normalizationCommAlgGaloisAction
    (A : Type u) (K : Type v) (F : Type w)
    [CommRing A] [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra A F]
    [IsScalarTower A K F] [Algebra.IsAlgebraic K F] :
    MulSemiringAction Gal(F/K) (normalizationCommAlgCat A F).carrier :=
  normalizationInertiaImageAction A K F

private local instance s5NCAGA
    (A : Type u) (K : Type v) (F : Type w)
    [CommRing A] [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra A F]
    [IsScalarTower A K F] [Algebra.IsAlgebraic K F] :
    MulSemiringAction (F ≃ₐ[K] F) (normalizationCommAlgCat A F).carrier :=
  normalizationCommAlgGaloisAction A K F

theorem normalizationCommAlg_action_comp_inclusion
    (A : Type u) (K : Type v) (F : Type w)
    [CommRing A] [Field K] [Field F]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra A F]
    [IsScalarTower A K F] [Algebra.IsAlgebraic K F] (σ : Gal(F/K)) :
    σ.toRingHom.comp (normalizationCommAlgInclusion A F) =
      (normalizationCommAlgInclusion A F).comp
        (MulSemiringAction.toRingHom Gal(F/K) (normalizationCommAlgCat A F) σ) :=
  (normalizationCommAlgRestrictionRingHom_comp A F (σ.restrictScalars A).toAlgHom).symm

end NativeNormalizationAction

end EtaleFundamentalGroups.Inertia

end

end Src_DotTwoQuotientInertiaPort10

section Src_DotTwoStacksMultiplicativeNorm

public noncomputable section

open Finset Polynomial

namespace Stacks.Polynomial

variable {N : ℕ} {D : ℤ[X] → ℤ}

def ofCoeffs {m : ℕ} (r : Fin (m + 1) → ℤ) : ℤ[X] := ∑ k, C (r k) * X ^ (k : ℕ)

theorem ofCoeffs_mul_const {m : ℕ} (c : ℤ) (r : Fin (m + 1) → ℤ) :
    ofCoeffs (fun k => c * r k) = C c * ofCoeffs r := by
  simp only [ofCoeffs, mul_sum, C_mul, mul_assoc]

theorem isHomogeneous_of_multiplicative (hmul : ∀ R S, D (R * S) = D R * D S)
    (hC : ∀ c : ℤ, D (C c) = c ^ N) {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℚ)
    (hP : ∀ r : Fin (m + 1) → ℤ, (D (ofCoeffs r) : ℚ) = MvPolynomial.eval (fun k => (r k : ℚ)) P) :
    P.IsHomogeneous N := by
  refine MvPolynomial.isHomogeneous_of_eval_intCast_mul fun c r => ?_
  rw [← hP, ← hP, ofCoeffs_mul_const, hmul, hC]
  push_cast
  ring

def charPolyOf (P : MvPolynomial (Fin 2) ℚ) : ℚ[X] :=
  MvPolynomial.aeval (fun k : Fin 2 => if k = 0 then -X else (1 : ℚ[X])) P

theorem eval_charPolyOf (P : MvPolynomial (Fin 2) ℚ) (t : ℚ) :
    (charPolyOf P).eval t = MvPolynomial.eval (fun k : Fin 2 => if k = 0 then -t else 1) P := by
  have key : (Polynomial.aeval t).comp
      (MvPolynomial.aeval (fun k : Fin 2 => if k = 0 then -X else (1 : ℚ[X]))) =
      MvPolynomial.aeval (fun k : Fin 2 => if k = 0 then -t else 1) :=
    MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp
  have h := DFunLike.congr_fun key P
  rw [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h
  rw [charPolyOf, h]
  rfl

theorem monic_charPolyOf {P : MvPolynomial (Fin 2) ℚ} (hP : P.IsHomogeneous N) (hN : Even N)
    (h10 : MvPolynomial.eval (fun k : Fin 2 => if k = 0 then 1 else 0) P = 1) :
    (charPolyOf P).Monic ∧ (charPolyOf P).natDegree = N := by
  classical
  have hexp : charPolyOf P = ∑ s ∈ P.support, C (P.coeff s) * (-X) ^ (s 0) := by
    rw [charPolyOf, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_two, ite_eq_left rfl, ite_eq_right (by decide), one_pow, mul_one,
      Polynomial.algebraMap_eq]
  have hs0 : ∀ s ∈ P.support, s 0 + s 1 = N := by
    intro s hs
    have := hP (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hcoeffN : P.coeff (Finsupp.single 0 N) = 1 := by
    rw [← h10, MvPolynomial.eval_eq']
    rw [sum_eq_single (Finsupp.single 0 N)]
    · simp [Fin.prod_univ_two]
    · intro s hs hne
      have h1 : s 1 ≠ 0 := by
        intro h1
        apply hne
        ext k
        fin_cases k
        · have := hs0 s hs; simp [h1] at this ⊢; omega
        · simp [h1]
      rw [Fin.prod_univ_two, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), zero_pow h1, mul_zero,
        mul_zero]
    · intro hn
      rw [MvPolynomial.notMem_support_iff.mp hn, zero_mul]
  have hterm : ∀ (q : ℚ) (e : ℕ), C q * (-X : ℚ[X]) ^ e = C (q * (-1) ^ e) * X ^ e := by
    intro q e
    rw [neg_pow, C_mul, C_pow, C_neg, C_1, mul_assoc]
  have hdeg : ∀ s ∈ P.support,
      (C (P.coeff s) * (-X : ℚ[X]) ^ (s 0)).natDegree ≤ N := by
    intro s hs
    rw [hterm]
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    have := hs0 s hs
    omega
  have hcoeff : (charPolyOf P).coeff N = 1 := by
    rw [hexp, finsetSum_coeff, sum_eq_single (Finsupp.single 0 N)]
    · rw [hterm, coeff_C_mul_X_pow, Finsupp.single_eq_same, ite_eq_left rfl, hcoeffN, one_mul,
        hN.neg_one_pow]
    · intro s hs hne
      rw [hterm, coeff_C_mul_X_pow, ite_eq_right]
      intro hN0
      apply hne
      have h1 := hs0 s hs
      ext k
      fin_cases k
      · simp [← hN0]
      · simp; omega
    · intro hn
      rw [MvPolynomial.notMem_support_iff.mp hn, C_0, zero_mul, coeff_zero]
  have hle : (charPolyOf P).natDegree ≤ N := by
    rw [hexp]
    exact natDegree_sum_le_of_forall_le _ _ hdeg
  have heq : (charPolyOf P).natDegree = N :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, heq, hcoeff], heq⟩

theorem exists_monic_eval_eq (hmul : ∀ R S, D (R * S) = D R * D S)
    (hC : ∀ c : ℤ, D (C c) = c ^ N) (hN : Even N)
    (hpoly : ∃ P : MvPolynomial (Fin 2) ℚ,
      ∀ r : Fin 2 → ℤ, (D (ofCoeffs (m := 1) r) : ℚ) = MvPolynomial.eval (fun k => (r k : ℚ)) P) :
    ∃ χ : ℚ[X], χ.Monic ∧ χ.natDegree = N ∧ ∀ n : ℤ, χ.eval (n : ℚ) = (D (X - C n) : ℚ) := by
  obtain ⟨P, hP⟩ := hpoly
  have hhom := isHomogeneous_of_multiplicative hmul hC P hP
  have hP' : ∀ a b : ℤ, (D (C a + C b * X) : ℚ) =
      MvPolynomial.eval (fun k : Fin 2 => if k = 0 then (a : ℚ) else b) P := by
    intro a b
    have e : (fun k : Fin 2 => if k = 0 then (a : ℚ) else b) = fun k => ((![a, b] k : ℤ) : ℚ) := by
      funext k
      fin_cases k <;> simp
    rw [e]
    simpa [ofCoeffs, Fin.sum_univ_two] using hP ![a, b]
  have h1 : D 1 = 1 := by simpa using hC 1
  have h10 : MvPolynomial.eval (fun k : Fin 2 => if k = 0 then 1 else 0) P = 1 := by
    have := hP' 1 0
    simp only [C_0, zero_mul, add_zero, C_1, h1] at this
    exact_mod_cast this.symm
  obtain ⟨hmon, hdeg⟩ := monic_charPolyOf hhom hN h10
  refine ⟨charPolyOf P, hmon, hdeg, fun n => ?_⟩
  have := hP' (-n) 1
  simp only [C_1, one_mul, C_neg] at this
  rw [show -C n + X = X - C n by ring] at this
  push_cast at this
  rw [eval_charPolyOf, ← this]

def genericSplit (m : ℕ) : (MvPolynomial (Fin (m + 1)) ℚ)[X] :=
  C (MvPolynomial.X 0) * ∏ k : Fin m, (X - C (MvPolynomial.X k.succ))

theorem map_genericSplit {m : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K] (v : Fin (m + 1) → K) :
    (genericSplit m).map (MvPolynomial.aeval v).toRingHom =
      C (v 0) * ∏ k : Fin m, (X - C (v k.succ)) := by
  simp [genericSplit, Polynomial.map_prod]

theorem exists_eq_C_mul_prod {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} (R : K[X])
    (hR : R.natDegree = m) :
    ∃ x : Fin m → K, R = C R.leadingCoeff * ∏ k, (X - C (x k)) := by
  have hcard : R.roots.card = m := by rw [IsAlgClosed.card_roots_eq_natDegree, hR]
  set l := R.roots.toList with hl
  have hlen : l.length = m := by rw [hl, Multiset.length_toList, hcard]
  refine ⟨fun k => l.get (Fin.cast hlen.symm k), ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits R).eq_prod_roots]
  congr 1
  have e : ∏ k : Fin m, (X - C (l.get (Fin.cast hlen.symm k))) = (l.map fun a => X - C a).prod := by
    rw [← List.prod_ofFn]
    congr 1
    refine List.ext_get (by simp [hlen]) fun i h1 h2 => ?_
    simp
  rw [e, hl, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]

private theorem eq_zero_of_eval_intCast_of_ne {σ : Type*} [Finite σ] (F : MvPolynomial σ ℚ)
    (i : σ) (h : ∀ v : σ → ℤ, v i ≠ 0 → MvPolynomial.eval (fun j => (v j : ℚ)) F = 0) :
    F = 0 := by
  have : F * MvPolynomial.X i = 0 := by
    refine MvPolynomial.eq_zero_of_eval_intCast_eq_zero fun v => ?_
    rw [map_mul, MvPolynomial.eval_X]
    by_cases hv : v i = 0
    · simp [hv]
    · rw [h v hv, zero_mul]
  exact (mul_eq_zero.mp this).resolve_right (MvPolynomial.X_ne_zero _)

theorem eq_zero_of_eval_split {m : ℕ} (F : MvPolynomial (Fin (m + 1)) ℚ)
    (hF : ∀ (c : ℤ), c ≠ 0 → ∀ n : Fin m → ℤ,
      MvPolynomial.eval
        (fun j : Fin (m + 1) => (((C c * ∏ k, (X - C (n k))) : ℤ[X]).coeff (j : ℕ) : ℚ)) F = 0) :
    F = 0 := by
  classical
  let G : MvPolynomial (Fin (m + 1)) ℚ :=
    MvPolynomial.aeval (fun j : Fin (m + 1) => (genericSplit m).coeff (j : ℕ)) F
  have hGK : ∀ {K : Type} [Field K] [Algebra ℚ K] (v : Fin (m + 1) → K),
      MvPolynomial.aeval v G = MvPolynomial.aeval (fun j : Fin (m + 1) =>
        ((C (v 0) * ∏ k : Fin m, (X - C (v k.succ))) : K[X]).coeff (j : ℕ)) F := by
    intro K _ _ v
    rw [MvPolynomial.comp_aeval_apply, ← map_genericSplit v]
    simp only [Polynomial.coeff_map]
    rfl
  have hGint : ∀ v : Fin (m + 1) → ℤ, v 0 ≠ 0 → MvPolynomial.eval (fun j => (v j : ℚ)) G = 0 := by
    intro v hv
    have h := hGK (K := ℚ) (fun j => (v j : ℚ))
    rw [show MvPolynomial.eval (fun j => (v j : ℚ)) G =
      MvPolynomial.aeval (fun j => (v j : ℚ)) G from rfl, h]
    refine Eq.trans ?_ (hF (v 0) hv (fun k => v k.succ))
    have hm : (C ((v 0 : ℤ) : ℚ) * ∏ k : Fin m, (X - C ((v k.succ : ℤ) : ℚ)) : ℚ[X]) =
        (C (v 0) * ∏ k : Fin m, (X - C (v k.succ)) : ℤ[X]).map (Int.castRingHom ℚ) := by
      simp [Polynomial.map_prod]
    rw [hm]
    simp only [Polynomial.coeff_map]
    rfl
  have hG0 : G = 0 := eq_zero_of_eval_intCast_of_ne G 0 hGint
  have hFint : ∀ r : Fin (m + 1) → ℤ, r (Fin.last m) ≠ 0 →
      MvPolynomial.eval (fun j => (r j : ℚ)) F = 0 := by
    intro r hr
    let K := AlgebraicClosure ℚ
    let R : K[X] := ∑ j : Fin (m + 1), C ((r j : ℚ) : K) * X ^ (j : ℕ)
    have hRcoeff : ∀ j : Fin (m + 1), R.coeff (j : ℕ) = ((r j : ℚ) : K) := by
      intro j
      simp only [R, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [sum_eq_single j (fun i _ hi => ite_eq_right (fun h => hi (Fin.ext h.symm)))
        (fun h => absurd (mem_univ j) h), ite_eq_left rfl]
    have hRdeg : R.natDegree = m := by
      refine le_antisymm ?_ ?_
      · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
        exact Nat.lt_succ_iff.mp j.isLt
      · refine le_natDegree_of_ne_zero ?_
        have := hRcoeff (Fin.last m)
        rw [Fin.val_last] at this
        rw [this]
        exact_mod_cast hr
    obtain ⟨x, hx⟩ := exists_eq_C_mul_prod R hRdeg
    have h := hGK (K := K) (Fin.cons R.leadingCoeff x)
    rw [hG0, map_zero] at h
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    rw [← hx] at h
    have e : (fun j : Fin (m + 1) => R.coeff (j : ℕ)) = fun j => algebraMap ℚ K (r j : ℚ) :=
      funext fun j => hRcoeff j
    have key : MvPolynomial.aeval (fun j => algebraMap ℚ K (r j : ℚ)) F =
        algebraMap ℚ K (MvPolynomial.eval (fun j => (r j : ℚ)) F) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [e, key] at h
    exact (FaithfulSMul.algebraMap_injective ℚ K) (by rw [← h, map_zero])
  exact eq_zero_of_eval_intCast_of_ne F (Fin.last m) hFint

def normForm (χ : ℚ[X]) (R : ℤ[X]) : ℚ :=
  Algebra.norm ℚ (AdjoinRoot.mk χ (R.map (Int.castRingHom ℚ)))

theorem normForm_mul (χ : ℚ[X]) (R S : ℤ[X]) :
    normForm χ (R * S) = normForm χ R * normForm χ S := by
  simp [normForm, Polynomial.map_mul]

theorem normForm_C {χ : ℚ[X]} (hχ : χ.Monic) (c : ℤ) :
    normForm χ (C c) = (c : ℚ) ^ χ.natDegree := by
  rw [normForm, Polynomial.map_C, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap, (AdjoinRoot.powerBasis' hχ).finrank, AdjoinRoot.powerBasis'_dim]
  rfl

theorem normForm_X_sub_C {χ : ℚ[X]} (hχ : χ.Monic) (hN : Even χ.natDegree) (n : ℤ) :
    normForm χ (X - C n) = χ.eval (n : ℚ) := by
  classical
  have hchar : (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hχ).basis
      (AdjoinRoot.root χ)).charpoly = χ := by
    have h := charpoly_leftMulMatrix (AdjoinRoot.powerBasis' hχ)
    rw [AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hχ.ne_zero, hχ.leadingCoeff, inv_one,
      C_1, mul_one] at h
    exact h
  rw [normForm, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub, AdjoinRoot.mk_X,
    AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hχ).basis, map_sub,
    AlgHom.commutes, ← neg_sub, Matrix.det_neg, Fintype.card_fin]
  have hev : Even (AdjoinRoot.powerBasis' hχ).dim := by rw [AdjoinRoot.powerBasis'_dim]; exact hN
  rw [hev.neg_one_pow, one_mul]
  conv_rhs => rw [← hchar, Matrix.eval_charpoly]
  congr 2

theorem exists_mvPolynomial_normForm {χ : ℚ[X]} (hχ : χ.Monic) (m : ℕ) :
    ∃ Q : MvPolynomial (Fin (m + 1)) ℚ, ∀ r : Fin (m + 1) → ℤ,
      normForm χ (ofCoeffs r) = MvPolynomial.eval (fun k => (r k : ℚ)) Q := by
  classical
  set b := (AdjoinRoot.powerBasis' hχ).basis
  set M := Algebra.leftMulMatrix b (AdjoinRoot.root χ)
  let B : Matrix (Fin (AdjoinRoot.powerBasis' hχ).dim) (Fin (AdjoinRoot.powerBasis' hχ).dim)
      (MvPolynomial (Fin (m + 1)) ℚ) :=
    ∑ k : Fin (m + 1), (MvPolynomial.X k : MvPolynomial (Fin (m + 1)) ℚ) •
      (M ^ (k : ℕ)).map (MvPolynomial.C : ℚ → MvPolynomial (Fin (m + 1)) ℚ)
  refine ⟨B.det, fun r => ?_⟩
  have hL : Algebra.leftMulMatrix b (AdjoinRoot.mk χ ((ofCoeffs r).map (Int.castRingHom ℚ))) =
      ∑ k : Fin (m + 1), ((r k : ℚ) • M ^ (k : ℕ)) := by
    simp only [ofCoeffs, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, map_sum, map_mul, map_pow, AdjoinRoot.mk_X, eq_intCast, M]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_intCast, map_intCast, map_intCast,
      ← map_intCast (algebraMap ℚ (Matrix (Fin (AdjoinRoot.powerBasis' hχ).dim)
        (Fin (AdjoinRoot.powerBasis' hχ).dim) ℚ)) (r k),
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hR : (MvPolynomial.eval fun k => (r k : ℚ)).mapMatrix B =
      ∑ k : Fin (m + 1), ((r k : ℚ) • M ^ (k : ℕ)) := by
    ext i j
    simp [B, Matrix.sum_apply, Matrix.smul_apply]
  rw [RingHom.map_det, normForm, Algebra.norm_eq_matrix_det b, hL, hR]

theorem ofCoeffs_coeff {m : ℕ} {R : ℤ[X]} (hR : R.natDegree ≤ m) :
    ofCoeffs (fun j : Fin (m + 1) => R.coeff (j : ℕ)) = R := by
  conv_rhs => rw [R.as_sum_range' (m + 1) (Nat.lt_succ_of_le hR)]
  rw [ofCoeffs, Fin.sum_univ_eq_sum_range (fun j => C (R.coeff j) * X ^ j) (m + 1)]
  exact sum_congr rfl fun j _ => C_mul_X_pow_eq_monomial

theorem exists_eq_normForm (hmul : ∀ R S, D (R * S) = D R * D S)
    (hC : ∀ c : ℤ, D (C c) = c ^ N) (hN : Even N)
    (hpoly : ∀ m : ℕ, ∃ P : MvPolynomial (Fin (m + 1)) ℚ,
      ∀ r : Fin (m + 1) → ℤ, (D (ofCoeffs r) : ℚ) = MvPolynomial.eval (fun k => (r k : ℚ)) P) :
    ∃ χ : ℚ[X], χ.Monic ∧ χ.natDegree = N ∧ (∀ n : ℤ, χ.eval (n : ℚ) = (D (X - C n) : ℚ)) ∧
      ∀ R : ℤ[X], (D R : ℚ) = normForm χ R := by
  obtain ⟨χ, hmon, hdeg, hev⟩ := exists_monic_eval_eq hmul hC hN (hpoly 1)
  refine ⟨χ, hmon, hdeg, hev, fun R => ?_⟩
  have h1 : D 1 = 1 := by simpa using hC 1
  let Dm : ℤ[X] →* ℚ :=
    { toFun := fun R => (D R : ℚ)
      map_one' := by rw [h1, Int.cast_one]
      map_mul' := fun R S => by rw [hmul, Int.cast_mul] }
  let Nm : ℤ[X] →* ℚ :=
    { toFun := normForm χ
      map_one' := by simpa using normForm_C hmon 1
      map_mul' := normForm_mul χ }
  obtain ⟨P, hP⟩ := hpoly R.natDegree
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_normForm hmon R.natDegree
  have hF : P - Q = 0 := by
    refine eq_zero_of_eval_split (P - Q) fun c hc n => ?_
    set R0 : ℤ[X] := C c * ∏ k, (X - C (n k)) with hR0
    have hR0deg : R0.natDegree ≤ R.natDegree := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      calc ∑ k, ((X - C (n k) : ℤ[X])).natDegree ≤ ∑ _k : Fin R.natDegree, (1 : ℕ) :=
            Finset.sum_le_sum fun k _ => natDegree_X_sub_C_le (n k)
        _ = R.natDegree := by simp
    have hc0 := ofCoeffs_coeff hR0deg
    rw [map_sub, ← hP, ← hQ, hc0, sub_eq_zero]
    change Dm R0 = Nm R0
    rw [hR0, map_mul, map_mul, map_prod, map_prod]
    have hDC : Dm (C c) = (c : ℚ) ^ N := by
      change ((D (C c) : ℤ) : ℚ) = _
      rw [hC]; push_cast; rfl
    have hNC : Nm (C c) = (c : ℚ) ^ N := by
      change normForm χ (C c) = _
      rw [normForm_C hmon, hdeg]
    have hlin : ∀ k, Dm (X - C (n k)) = Nm (X - C (n k)) := by
      intro k
      change (D (X - C (n k)) : ℚ) = normForm χ (X - C (n k))
      rw [normForm_X_sub_C hmon (hdeg ▸ hN), hev]
    rw [hDC, hNC]
    congr 1
    exact prod_congr rfl fun k _ => hlin k
  rw [← ofCoeffs_coeff (le_refl R.natDegree), hP, hQ, ← sub_eq_zero, ← map_sub, hF, map_zero]

end Stacks.Polynomial

end

end Src_DotTwoStacksMultiplicativeNorm

section Src_DotTwoTamePort047

namespace ValuationTheory

noncomputable section

universe u v

namespace DiscreteValuationField

theorem idempotentPolynomial_monic
    {R : Type*} [CommRing R] [Nontrivial R] :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).Monic := by
  exact Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]
    norm_num)

theorem idempotentPolynomial_eval_mem_of_quotient_idempotent
    {R : Type*} [CommRing R] {I : Ideal R} (a0 : R)
    (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).eval a0 ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change
    Ideal.Quotient.mk I
      ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).eval a0) = 0
  simpa [pow_two] using sub_eq_zero.mpr ha0.eq

theorem idempotentPolynomial_derivative_eval_isUnit_of_quotient_idempotent
    {R : Type*} [CommRing R] {I : Ideal R} (a0 : R)
    (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    IsUnit
      (Ideal.Quotient.mk I
        ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).derivative.eval a0)) := by
  rw [isUnit_iff_exists]
  refine
    ⟨Ideal.Quotient.mk I
      ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).derivative.eval a0),
      ?_, ?_⟩
  · simp only [pow_two, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, mul_one, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, map_sub, map_add,
      map_one]
    calc
      (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) *
          (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) =
        1 + (4 * (Ideal.Quotient.mk I a0 * Ideal.Quotient.mk I a0) -
          4 * Ideal.Quotient.mk I a0) := by
          ring
      _ = 1 := by
          rw [ha0.eq]
          ring
  · simp only [pow_two, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, mul_one, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, map_sub, map_add,
      map_one]
    calc
      (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) *
          (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) =
        1 + (4 * (Ideal.Quotient.mk I a0 * Ideal.Quotient.mk I a0) -
          4 * Ideal.Quotient.mk I a0) := by
          ring
      _ = 1 := by
          rw [ha0.eq]
          ring

theorem exists_idempotent_lift_of_surjective_henselianRing_ker
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f)
    [HenselianRing R (RingHom.ker f)]
    (e : S) (he : IsIdempotentElem e) :
    ∃ e' : R, IsIdempotentElem e' ∧ f e' = e := by
  cases subsingleton_or_nontrivial R with
  | inl hR =>
      have hS : Subsingleton S := by
        constructor
        intro x y
        rcases hf x with ⟨a, rfl⟩
        rcases hf y with ⟨b, rfl⟩
        exact congrArg f (Subsingleton.elim a b)
      exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | inr hR =>
      let : Nontrivial R := hR
      rcases hf e with ⟨a0, ha0⟩
      let p : Polynomial R := Polynomial.X ^ 2 - Polynomial.X
      have hpmonic : p.Monic := by
        dsimp [p]
        exact idempotentPolynomial_monic
      have ha0_quotient :
          IsIdempotentElem
            (Ideal.Quotient.mk (RingHom.ker f) a0) := by
        rw [IsIdempotentElem]
        rw [← map_mul, Ideal.Quotient.eq]
        rw [RingHom.mem_ker]
        simp [ha0, he.eq]
      have hroot : p.eval a0 ∈ RingHom.ker f := by
        simpa [p] using
          idempotentPolynomial_eval_mem_of_quotient_idempotent
            (I := RingHom.ker f) a0 ha0_quotient
      have hsimple :
          IsUnit
            (Ideal.Quotient.mk (RingHom.ker f) (p.derivative.eval a0)) := by
        simpa [p] using
          idempotentPolynomial_derivative_eval_isUnit_of_quotient_idempotent
            (I := RingHom.ker f) a0 ha0_quotient
      rcases HenselianRing.is_henselian p hpmonic a0 hroot hsimple with
        ⟨a, haroot, hacongr⟩
      refine ⟨a, ?_, ?_⟩
      · change a * a = a
        exact sub_eq_zero.mp (by simpa [p, pow_two] using haroot)
      · have hsub : f (a - a0) = 0 := RingHom.mem_ker.mp hacongr
        rw [map_sub, ha0, sub_eq_zero] at hsub
        exact hsub

theorem exists_idempotent_lift_of_henselianRing_mk
    {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]
    (a0 : R) (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    ∃ e : R,
      IsIdempotentElem e ∧
        Ideal.Quotient.mk I e = Ideal.Quotient.mk I a0 ∧
        e - a0 ∈ I := by
  cases subsingleton_or_nontrivial R with
  | inl hR =>
      have ha0zero : a0 = 0 := Subsingleton.elim _ _
      refine ⟨0, ?_, ?_, ?_⟩
      · exact mul_zero 0
      · rw [ha0zero]
      · rw [ha0zero, sub_self]
        exact I.zero_mem
  | inr hR =>
      let : Nontrivial R := hR
      let p : Polynomial R := Polynomial.X ^ 2 - Polynomial.X
      have hpmonic : p.Monic := by
        dsimp [p]
        exact idempotentPolynomial_monic
      have hroot : p.eval a0 ∈ I := by
        simpa [p] using
          idempotentPolynomial_eval_mem_of_quotient_idempotent
            (I := I) a0 ha0
      have hsimple :
          IsUnit
            (Ideal.Quotient.mk I (p.derivative.eval a0)) := by
        simpa [p] using
          idempotentPolynomial_derivative_eval_isUnit_of_quotient_idempotent
            (I := I) a0 ha0
      rcases HenselianRing.is_henselian p hpmonic a0 hroot hsimple with
        ⟨e, heroot, hecongr⟩
      refine ⟨e, ?_, ?_, hecongr⟩
      · change e * e = e
        exact sub_eq_zero.mp (by simpa [p, pow_two] using heroot)
      · rw [Ideal.Quotient.eq]
        exact hecongr

theorem exists_idempotent_lift_of_henselianRing
    {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]
    (e : R ⧸ I) (he : IsIdempotentElem e) :
    ∃ e' : R, IsIdempotentElem e' ∧ Ideal.Quotient.mk I e' = e := by
  rcases Ideal.Quotient.mk_surjective e with ⟨a0, rfl⟩
  rcases exists_idempotent_lift_of_henselianRing_mk
      (I := I) a0 he with
    ⟨e', he', hqe', _⟩
  exact ⟨e', he', hqe'⟩

structure HenselianDVF (K : Type u) [Field K] extends DVF.{u, v} K where

  [instHenselian : HenselianRing toDVF.valuationSubring toDVF.maximalIdeal]

instance HenselianDVF.instHenselian_inst {K : Type u} [Field K] (D : HenselianDVF.{u, v} K) :
    HenselianRing D.toDVF.valuationSubring D.toDVF.maximalIdeal := D.instHenselian

namespace HenselianDVF

variable {K : Type u} [Field K]

abbrev valuationSubring (F : HenselianDVF.{u, v} K) : Type u :=
  F.toDVF.valuationSubring

abbrev maximalIdeal (F : HenselianDVF.{u, v} K) : Ideal F.valuationSubring :=
  F.toDVF.maximalIdeal

abbrev residueField (F : HenselianDVF.{u, v} K) : Type u :=
  F.toDVF.residueField

abbrev residueMap (F : HenselianDVF.{u, v} K) :
    RingHom F.valuationSubring F.residueField :=
  F.toDVF.residueMap

theorem exists_polynomial_lift_residue (F : HenselianDVF.{u, v} K)
    (fbar : Polynomial F.residueField) :
    ∃ f : Polynomial F.valuationSubring, f.map F.residueMap = fbar := by
  classical
  choose c hc using fun n : ℕ => F.toDVF.residue_surjective (fbar.coeff n)
  let f : Polynomial F.valuationSubring :=
    fbar.support.sum fun n => Polynomial.monomial n (c n)
  refine ⟨f, ?_⟩
  ext n
  rw [Polynomial.coeff_map]
  change F.residueMap
      ((fbar.support.sum fun b => Polynomial.monomial b (c b)).coeff n) = fbar.coeff n
  rw [Polynomial.finsetSum_coeff, map_sum]
  by_cases hn : n ∈ fbar.support
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial_same, hc n]
    · intro b hb hbn
      rw [Polynomial.coeff_monomial_of_ne (c b) hbn.symm, map_zero]
    · intro hnot
      exact False.elim (hnot hn)
  · have hcoeff : fbar.coeff n = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hn
    rw [hcoeff]
    refine Finset.sum_eq_zero ?_
    intro b hb
    have hbn : n ≠ b := by
      intro h
      exact hn (h.symm ▸ hb)
    rw [Polynomial.coeff_monomial_of_ne (c b) hbn, map_zero]

theorem valuationSubring_isDiscreteValuationRing (F : HenselianDVF.{u, v} K) :
    IsDiscreteValuationRing F.valuationSubring :=
  F.toDVF.valuationSubring_isDiscreteValuationRing

theorem henselianRing (F : HenselianDVF.{u, v} K) :
    HenselianRing F.valuationSubring F.maximalIdeal := by
  change HenselianRing F.toDVF.valuationSubring F.toDVF.maximalIdeal
  infer_instance

theorem maximalIdeal_ne_bot (F : HenselianDVF.{u, v} K) :
    F.maximalIdeal ≠ ⊥ :=
  F.toDVF.maximalIdeal_ne_bot

theorem exists_lift_root_simple (F : HenselianDVF.{u, v} K)
    (f : Polynomial F.valuationSubring) (hf : f.Monic) (a0 : F.valuationSubring)
    (hroot : f.eval a0 ∈ F.maximalIdeal)
    (hsimple : IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0))) :
    ∃ a : F.valuationSubring, f.IsRoot a ∧ a - a0 ∈ F.maximalIdeal :=
  HenselianRing.is_henselian f hf a0 hroot hsimple

end HenselianDVF

end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort047

section Src_DotTwoTamePort061

noncomputable section

open scoped Polynomial
open scoped BigOperators

namespace AlgebraicNumberTheory
namespace Valuations

def henselFactorization_adicCoeffCauchy
    {R : Type*} [CommRing R] (I : Ideal R) (x : ℕ → R) : Prop :=
  ∀ {M N : ℕ}, M ≤ N → x N - x M ∈ I ^ (M + 1)

theorem henselFactorization_coeff_adicCoeffCauchy_of_sub_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) {Pseq : ℕ → R[X]}
    (hsub :
      ∀ {M N : ℕ}, M ≤ N → ∀ i : ℕ,
        (Pseq N - Pseq M).coeff i ∈ I ^ (M + 1))
    (i : ℕ) :
    henselFactorization_adicCoeffCauchy I (fun N : ℕ => (Pseq N).coeff i) := by
  intro M N hMN
  simpa [henselFactorization_adicCoeffCauchy, Polynomial.coeff_sub] using hsub hMN i

theorem henselFactorization_adicCoeffCauchy_isAdicCauchy
    {R : Type*} [CommRing R] (I : Ideal R) {x : ℕ → R}
    (hx : henselFactorization_adicCoeffCauchy I x) :
    AdicCompletion.IsAdicCauchy I R x := by
  intro M N hMN
  apply SModEq.sub_mem.mpr
  have hdeep : x N - x M ∈ I ^ M :=
    Ideal.pow_le_pow_right (Nat.le_succ M) (hx hMN)
  have hsign : x M - x N ∈ I ^ M := by
    simpa [neg_sub] using (I ^ M).neg_mem hdeep
  simpa [smul_eq_mul, Ideal.mul_top] using hsign

theorem henselFactorization_exists_adicCoeffLimit
    {R : Type*} [CommRing R] (I : Ideal R) [IsPrecomplete I R]
    {x : ℕ → R}
    (hx : henselFactorization_adicCoeffCauchy I x) :
    ∃ L : R, ∀ n : ℕ, x n - L ∈ I ^ n := by
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (show IsPrecomplete I R from inferInstance)
      (henselFactorization_adicCoeffCauchy_isAdicCauchy I hx)
  refine ⟨L, fun n => ?_⟩
  have hmem := SModEq.sub_mem.mp (hL n)
  simpa [smul_eq_mul, Ideal.mul_top] using hmem

def henselFactorization_polyOfLimitCoeffs
    {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) : R[X] :=
  Finset.sum (Finset.range (N + 1)) fun i => Polynomial.monomial i (c i)

theorem henselFactorization_polyOfLimitCoeffs_coeff_of_le
    {R : Type*} [Semiring R] {N n : ℕ} (c : ℕ → R) (hn : n ≤ N) :
    (henselFactorization_polyOfLimitCoeffs N c).coeff n = c n := by
  classical
  unfold henselFactorization_polyOfLimitCoeffs
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · exact Polynomial.coeff_monomial_same n (c n)
  · intro b _hb hbn
    exact Polynomial.coeff_monomial_of_ne _ hbn.symm
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem henselFactorization_polyOfLimitCoeffs_coeff_eq_zero_of_lt
    {R : Type*} [Semiring R] {N n : ℕ} (c : ℕ → R) (hn : N < n) :
    (henselFactorization_polyOfLimitCoeffs N c).coeff n = 0 := by
  classical
  unfold henselFactorization_polyOfLimitCoeffs
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro b hb
  have hbn : b ≠ n := by
    intro hbn
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (by simpa [hbn] using hb)
    exact (Nat.not_lt_of_ge hn_le) hn
  exact Polynomial.coeff_monomial_of_ne _ hbn.symm

theorem henselFactorization_polyOfLimitCoeffs_natDegree_le
    {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) :
    (henselFactorization_polyOfLimitCoeffs N c).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  exact henselFactorization_polyOfLimitCoeffs_coeff_eq_zero_of_lt (c := c) hn

theorem henselFactorization_exists_limitPolynomial_of_bounded_coeffLimits
    {R : Type*} [CommRing R] (I : Ideal R) [IsPrecomplete I R]
    {N : ℕ} {Pseq : ℕ → R[X]}
    (hdeg : ∀ n : ℕ, (Pseq n).natDegree ≤ N)
    (hcauchy :
      ∀ i : ℕ, henselFactorization_adicCoeffCauchy I
        (fun n : ℕ => (Pseq n).coeff i)) :
    ∃ P : R[X], P.natDegree ≤ N ∧
      ∀ n i : ℕ, (Pseq n - P).coeff i ∈ I ^ n := by
  classical
  let L : ℕ → R :=
    fun i =>
      Classical.choose
        (henselFactorization_exists_adicCoeffLimit (I := I) (hcauchy i))
  let P : R[X] := henselFactorization_polyOfLimitCoeffs N L
  refine ⟨P, henselFactorization_polyOfLimitCoeffs_natDegree_le N L, ?_⟩
  intro n i
  by_cases hi : i ≤ N
  · have hlim :=
      Classical.choose_spec
        (henselFactorization_exists_adicCoeffLimit (I := I) (hcauchy i)) n
    simpa [P, L, Polynomial.coeff_sub,
      henselFactorization_polyOfLimitCoeffs_coeff_of_le (c := L) hi] using hlim
  · have hlt : N < i := Nat.lt_of_not_ge hi
    have hseq : (Pseq n).coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hdeg n) hlt)
    have hP : P.coeff i = 0 :=
      henselFactorization_polyOfLimitCoeffs_coeff_eq_zero_of_lt (c := L) hlt
    rw [Polynomial.coeff_sub, hseq, hP, sub_self]
    exact (I ^ n).zero_mem

theorem henselFactorization_mul_left_coeff_mem_ideal
    {R : Type*} [CommRing R] (I : Ideal R) {A B : R[X]}
    (hA : ∀ i : ℕ, A.coeff i ∈ I) :
    ∀ i : ℕ, (A * B).coeff i ∈ I := by
  intro i
  rw [Polynomial.coeff_mul]
  exact I.sum_mem fun p _hp => I.mul_mem_right _ (hA p.1)

theorem henselFactorization_mul_right_coeff_mem_ideal
    {R : Type*} [CommRing R] (I : Ideal R) {A B : R[X]}
    (hB : ∀ i : ℕ, B.coeff i ∈ I) :
    ∀ i : ℕ, (A * B).coeff i ∈ I := by
  intro i
  rw [Polynomial.coeff_mul]
  exact I.sum_mem fun p _hp => I.mul_mem_left _ (hB p.2)

theorem henselFactorization_mul_sub_mul_coeff_mem_of_coeff_mem
    {R : Type*} [CommRing R] (I : Ideal R) {A A' B B' : R[X]}
    (hA : ∀ i : ℕ, (A - A').coeff i ∈ I)
    (hB : ∀ i : ℕ, (B - B').coeff i ∈ I) :
    ∀ i : ℕ, (A * B - A' * B').coeff i ∈ I := by
  have hdecomp : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
    ring
  intro i
  rw [hdecomp, Polynomial.coeff_add]
  exact I.add_mem
    (henselFactorization_mul_left_coeff_mem_ideal (I := I) hA i)
    (henselFactorization_mul_right_coeff_mem_ideal (I := I) hB i)

theorem henselFactorization_limit_factor_coeff_mem_of_approximants
    {R : Type*} [CommRing R] (I : Ideal R)
    {f G H Gn Hn : R[X]}
    (herr : ∀ i : ℕ, (f - Gn * Hn).coeff i ∈ I)
    (hG : ∀ i : ℕ, (Gn - G).coeff i ∈ I)
    (hH : ∀ i : ℕ, (Hn - H).coeff i ∈ I) :
    ∀ i : ℕ, (f - G * H).coeff i ∈ I := by
  have hdecomp : f - G * H = (f - Gn * Hn) + (Gn * Hn - G * H) := by
    ring
  intro i
  rw [hdecomp, Polynomial.coeff_add]
  exact I.add_mem (herr i)
    (henselFactorization_mul_sub_mul_coeff_mem_of_coeff_mem
      (I := I) hG hH i)

theorem henselFactorization_polynomial_eq_zero_of_coeff_mem_all_powers
    {R : Type*} [CommRing R] (I : Ideal R) [IsHausdorff I R]
    {P : R[X]}
    (hP : ∀ n i : ℕ, P.coeff i ∈ I ^ n) :
    P = 0 := by
  ext i
  apply IsHausdorff.haus (show IsHausdorff I R from inferInstance)
  intro n
  have hmem : P.coeff i - 0 ∈ I ^ n := by
    simpa using hP n i
  simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hmem

theorem henselFactorization_limit_factor_eq_of_approximants
    {R : Type*} [CommRing R] (I : Ideal R) [IsHausdorff I R]
    {f G H : R[X]} {Gseq Hseq : ℕ → R[X]}
    (herr : ∀ n i : ℕ, (f - Gseq n * Hseq n).coeff i ∈ I ^ n)
    (hG : ∀ n i : ℕ, (Gseq n - G).coeff i ∈ I ^ n)
    (hH : ∀ n i : ℕ, (Hseq n - H).coeff i ∈ I ^ n) :
    f = G * H := by
  have hzero : f - G * H = 0 := by
    apply henselFactorization_polynomial_eq_zero_of_coeff_mem_all_powers (I := I)
    intro n i
    exact henselFactorization_limit_factor_coeff_mem_of_approximants
      (I := I ^ n) (herr n) (hG n) (hH n) i
  exact sub_eq_zero.mp hzero

theorem henselFactorization_limit_reduction_of_approx_reduction
    {R : Type*} [CommRing R] (I : Ideal R)
    {P P0 : R[X]} {Pseq : ℕ → R[X]}
    (hlim : ∀ n i : ℕ, (Pseq n - P).coeff i ∈ I ^ n)
    (hred : ∀ n i : ℕ, (Pseq n - P0).coeff i ∈ I) :
    ∀ i : ℕ, (P - P0).coeff i ∈ I := by
  intro i
  have hlim1 : (Pseq 1 - P).coeff i ∈ I := by
    simpa using hlim 1 i
  have hred1 : (Pseq 1 - P0).coeff i ∈ I := hred 1 i
  have hdecomp : P - P0 = -(Pseq 1 - P) + (Pseq 1 - P0) := by
    ring
  rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_neg]
  exact I.add_mem (I.neg_mem hlim1) hred1

theorem henselFactorization_map_eq_of_sub_coeff_mem_ker
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {P Q : R[X]}
    (hcoeff : ∀ i : ℕ, (P - Q).coeff i ∈ RingHom.ker φ) :
    P.map φ = Q.map φ := by
  have hzero : (P - Q).map φ = 0 :=
    (henselFactorization_map_eq_zero_iff_coeff_mem_ker φ (P - Q)).2 hcoeff
  rw [Polynomial.map_sub] at hzero
  exact sub_eq_zero.mp hzero

theorem henselFactorization_residue_map_eq_of_sub_coeff_mem_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] {P Q : R[X]}
    (hcoeff : ∀ i : ℕ, (P - Q).coeff i ∈ IsLocalRing.maximalIdeal R) :
    P.map (IsLocalRing.residue R) = Q.map (IsLocalRing.residue R) := by
  apply henselFactorization_map_eq_of_sub_coeff_mem_ker
  intro i
  have hi := hcoeff i
  rwa [IsLocalRing.ker_residue]

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort061
