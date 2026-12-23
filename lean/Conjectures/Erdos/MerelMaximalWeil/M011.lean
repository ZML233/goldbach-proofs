import Conjectures.Erdos.MerelFrobeniusDegree.C01
import Conjectures.JoshiAbc.AlpogeAbelianFinitelyManyBadPlaces.Assemble
import Conjectures.JoshiAbc.AlpogeAbelianFinitelyManyBadPlaces.Descend
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.CategoryTheory.Reassoc
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Set
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Irreducible
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

section Src_DotTwoAlpogeGenericModelDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj Opposite
namespace AbelianBadPlaces

structure GoodModelGeneric (K : Type) [Field K] [NumberField K]
    (A : Grp (Over (Spec (.of K)))) where
  a : NumberField.RingOfIntegers K
  ha : a ≠ 0
  G : Over (Spec (.of (Localization.Away a)))
  [grp : GrpObj G]
  [comm : IsCommMonObj G]
  [sep : IsSeparated G.hom]
  [lft : LocallyOfFiniteType G.hom]
  κ : Localization.Away a →+* K
  hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K)
  j : A.X.left ⟶ G.left
  hj : j ≫ G.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom κ)
  hinj : ∀ {T : Scheme.{0}} (x y : T ⟶ A.X.left), x ≫ A.X.hom = y ≫ A.X.hom →
      x ≫ j = y ≫ j → x = y
  hmul : ∀ {T : Over (Spec (.of K))} (x y : T ⟶ A.X)
      (h : (x.left ≫ j) ≫ G.hom = (y.left ≫ j) ≫ G.hom),
      (x * y).left ≫ j = pullback.lift (x.left ≫ j) (y.left ≫ j) h ≫ μ[G].left
  hone : ∀ {T : Over (Spec (.of K))},
      (1 : T ⟶ A.X).left ≫ j = T.hom ≫ Spec.map (CommRingCat.ofHom κ) ≫ η[G].left
  hext : ∀ {L : Type} [Field L] (O : ValuationSubring L) (κL : K →+* L)
      (x : Spec (.of L) ⟶ A.X.left) (_ : x ≫ A.X.hom = Spec.map (CommRingCat.ofHom κL))
      (φ : Localization.Away a →+* O) (_ : (algebraMap O L).comp φ = κL.comp κ),
      ∃ l : Spec (.of O) ⟶ G.left, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = x ≫ j ∧
        l ≫ G.hom = Spec.map (CommRingCat.ofHom φ)

noncomputable abbrev awayMap2Generic {K : Type} [Field K] [NumberField K]
    (a b : NumberField.RingOfIntegers K) : Localization.Away a →+* Localization.Away (a * b) :=
  IsLocalization.Away.awayToAwayRight (S := Localization.Away a) (P := Localization.Away (a * b)) a b

theorem goodModelGeneric_of_descent (K : Type) [Field K] [NumberField K]
    (A : Grp (Over (Spec (.of K)))) (a : NumberField.RingOfIntegers K) (ha : a ≠ 0)
    (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K))
    (G0 : Scheme.{0}) (gh : G0 ⟶ Spec (.of (Localization.Away a)))
    [IsSeparated gh] [LocallyOfFiniteType gh] (j : A.X.left ⟶ G0)
    (hpb : IsPullback j A.X.hom gh (Spec.map (CommRingCat.ofHom κ)))
    (hext0 : ∀ {L : Type} [Field L] (O : ValuationSubring L) (κL : K →+* L)
      (x : Spec (.of L) ⟶ A.X.left) (_ : x ≫ A.X.hom = Spec.map (CommRingCat.ofHom κL))
      (φ : Localization.Away a →+* O) (_ : (algebraMap O L).comp φ = κL.comp κ),
      ∃ l : Spec (.of O) ⟶ G0, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = x ≫ j ∧
        l ≫ gh = Spec.map (CommRingCat.ofHom φ))
    (b : NumberField.RingOfIntegers K) (hb : b ≠ 0)
    (G : Over (Spec (.of (Localization.Away (a * b))))) [GrpObj G] [IsCommMonObj G]
    (κ' : Localization.Away (a * b) →+* K) (ρ : G.left ⟶ G0) (j' : A.X.left ⟶ G.left)
    (hι' : ∀ z, κ' (algebraMap (NumberField.RingOfIntegers K) (Localization.Away (a * b)) z) = (z : K))
    (hpbρ : IsPullback ρ G.hom gh (Spec.map (CommRingCat.ofHom (awayMap2Generic a b))))
    (hjρ : j' ≫ ρ = j) (hj' : j' ≫ G.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom κ'))
    (hmul : ∀ {T : Over (Spec (.of K))} (x y : T ⟶ A.X)
        (h : (x.left ≫ j') ≫ G.hom = (y.left ≫ j') ≫ G.hom),
        (x * y).left ≫ j' = pullback.lift (x.left ≫ j') (y.left ≫ j') h ≫ μ[G].left)
    (hone : ∀ {T : Over (Spec (.of K))},
        (1 : T ⟶ A.X).left ≫ j' = T.hom ≫ Spec.map (CommRingCat.ofHom κ') ≫ η[G].left) :
    Nonempty (GoodModelGeneric K A) := by
  have hsep : IsSeparated G.hom := MorphismProperty.of_isPullback hpbρ inferInstance
  have hlft : LocallyOfFiniteType G.hom := MorphismProperty.of_isPullback hpbρ inferInstance
  have hκκ : κ'.comp (awayMap2Generic a b) = κ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext z
    simp only [RingHom.comp_apply]
    rw [awayMap2Generic, IsLocalization.Away.awayToAwayRight_eq, hι', hι]
  refine ⟨@GoodModelGeneric.mk K _ _ A (a * b) (mul_ne_zero ha hb) G _ _ hsep hlft κ' hι' j' hj' ?_
    hmul hone ?_⟩
  · intro T x y hxy hj
    apply hpb.hom_ext
    · rw [← hjρ, ← Category.assoc, hj, Category.assoc]
    · exact hxy
  · intro L _ O κL x hx φ hφ
    obtain ⟨l0, hl0, hl0'⟩ := hext0 O κL x hx (φ.comp (awayMap2Generic a b)) (by
      rw [← RingHom.comp_assoc, hφ, RingHom.comp_assoc, hκκ])
    refine ⟨hpbρ.lift l0 (Spec.map (CommRingCat.ofHom φ)) ?_, ?_, hpbρ.lift_snd _ _ _⟩
    · rw [hl0', ← Spec.map_comp]; rfl
    · apply hpbρ.hom_ext
      · rw [Category.assoc, hpbρ.lift_fst, hl0, ← hjρ, Category.assoc]
      · rw [Category.assoc, hpbρ.lift_snd, Category.assoc, hj', ← Category.assoc, hx,
          ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hφ]

theorem model_object_generic (K : Type) [Field K] [NumberField K]
    (A : Grp (Over (Spec (.of K)))) [IsProper A.X.hom] [GeometricallyIntegral A.X.hom] :
    ∃ (a : NumberField.RingOfIntegers K) (_ : a ≠ 0) (κ : Localization.Away a →+* K)
      (_ : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K))
      (G0 : Scheme.{0}) (gh : G0 ⟶ Spec (.of (Localization.Away a)))
      (_ : LocallyOfFiniteType gh) (_ : QuasiCompact gh) (_ : IsSeparated gh)
      (j : A.X.left ⟶ G0),
      IsPullback j A.X.hom gh (Spec.map (CommRingCat.ofHom κ)) ∧
      (∀ {L : Type} [Field L] (O : ValuationSubring L) (κL : K →+* L)
        (x : Spec (.of L) ⟶ A.X.left) (_ : x ≫ A.X.hom = Spec.map (CommRingCat.ofHom κL))
        (φ : Localization.Away a →+* O) (_ : (algebraMap O L).comp φ = κL.comp κ),
        ∃ l : Spec (.of O) ⟶ G0, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = x ≫ j ∧
          l ≫ gh = Spec.map (CommRingCat.ofHom φ)) := by
  classical
  set X := A.X.left
  set f := A.X.hom
  haveI : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨Idx, _, _, U, hU, hne, hcov⟩ := exists_affine_cover X
  obtain ⟨S, Tg, hS, hgen, hglue⟩ := exists_glueOK f U hU hne
  let U' : Idx → X.Opens := fun i => ({i} : Finset Idx).inf U
  have hU' : ∀ i, IsAffineOpen (U' i) := fun i => affine_finset_inf f U hU {i}
    (Finset.singleton_nonempty i)
  have hcov' : ∀ p : X, ∃ i, p ∈ U' i := fun p => by
    obtain ⟨i, hi⟩ := hcov p
    exact ⟨i, by simpa [U'] using hi⟩
  have hpre : ∀ i (k : Fin (S i).card), ∃ y : Γ(X, U' i),
      gam U hne {i} (Finset.singleton_nonempty i) y = ((S i).equivFin.symm k).1 := fun i k =>
    hS i _ ((S i).equivFin.symm k).2
  choose g hg using hpre
  obtain ⟨Ti, hTi⟩ := integral_chart f U' g hU' hcov'
  obtain ⟨a, ha, κ, hι, hκ, hfrac, hT⟩ := exists_away_model (Tg ∪ Ti)
  letI : Algebra (Localization.Away a) X.functionField := ((kapF f).comp κ).toAlgebra
  haveI : GlueOK (Localization.Away a) S := by
    obtain ⟨H⟩ := hglue (Localization.Away a) κ (fun t ht => hT t (Finset.mem_union_left _ ht))
    exact ⟨⟨⟨H.fs, H.mem, H.ne, H.span, H.loc⟩⟩⟩
  have hcovU : ⨆ i, U i = ⊤ := by
    rw [eq_top_iff]; intro p _
    obtain ⟨i, hi⟩ := hcov p
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  obtain ⟨j, hpb, hρ⟩ := exists_model_map f U hU hne hcovU S hS hgen (Localization.Away a) κ hκ
    hfrac rfl
  refine ⟨a, ha, κ, hι, glued (Localization.Away a) S, toBase (Localization.Away a) S,
    inferInstance, inferInstance, inferInstance, j, hpb, ?_⟩
  choose ρ hρ1 hρ2 using fun i => hρ {i} (Finset.singleton_nonempty i)
  intro L _ O κL x hx φ hφ
  refine hext_of_model f U hU hne S (Localization.Away a) κ rfl j ρ hρ1 hρ2 ?_ O κL x hx φ hφ
  intro L' _ _ O' hO' x' hx'
  obtain ⟨i, h, hk⟩ := hTi L' O' (fun t ht => by
    obtain ⟨r, rfl⟩ := hT t (Finset.mem_union_right _ ht)
    exact hO' r) x' hx'
  refine ⟨i, h, fun s hs => ?_⟩
  have e : ρ i ⟨s, subset_chart S (Finset.mem_singleton_self i) hs⟩ =
      g i ((S i).equivFin ⟨s, hs⟩) := by
    apply gam_injective U hne {i} (Finset.singleton_nonempty i)
    rw [hρ1, hg, Equiv.symm_apply_apply]
  rw [e]
  exact hk _

theorem hM_generic_holds : ∀ (K : Type) [Field K] [NumberField K]
    (A : Grp (Over (Spec (.of K)))), IsProper A.X.hom → GeometricallyIntegral A.X.hom →
      Nonempty (GoodModelGeneric K A) := by
  intro K _ _ A hp hgi
  obtain ⟨a, ha, κ, hι, G0, gh, hlft, hqc, hsep, j, hpb, hext0⟩ := model_object_generic K A
  obtain ⟨b, hb, G, hG, hC, κ', ρ, j', hι', hpbρ, hjρ, hj', hmul, hone⟩ :=
    descend_group_gen A a ha κ hι G0 gh j hpb
  exact goodModelGeneric_of_descent K A a ha κ hι G0 gh j hpb hext0 b hb G κ' ρ j' hι' hpbρ hjρ hj'
    hmul hone

end AbelianBadPlaces

end Src_DotTwoAlpogeGenericModelDraft

section Src_DotTwoChevalleyPort001

section Ideal_height_eq_height_under_of_isIntegrallyClosed_of_isIntegral

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_height_eq_height_under_of_isIntegrallyClosed_of_isIntegral

universe u

namespace HeightAux

theorem eq_of_le_of_under_eq {P B : Type*} [CommRing P] [CommRing B] [Algebra P B]
    [Algebra.IsIntegral P B] {Q q : Ideal B} [Q.IsPrime] [q.IsPrime] (hle : Q ≤ q)
    (hu : q.under P ≤ Q.under P) : Q = q := by
  by_contra hne
  have hlt : Q < q := lt_of_le_of_ne hle hne
  obtain ⟨x, hxq, hxQ⟩ := Set.exists_of_ssubset hlt
  have := Ideal.under_lt_under_of_integral_mem_sdiff hle ⟨hxq, hxQ⟩
    (Algebra.IsIntegral.isIntegral (R := P) x)
  exact absurd (lt_of_lt_of_le this hu) (lt_irrefl _)

theorem height_eq_height_under (P B : Type*) [CommRing P] [IsDomain P] [IsNoetherianRing P]
    [IsIntegrallyClosed P] [CommRing B] [IsDomain B] [IsNoetherianRing B] [Algebra P B]
    [FaithfulSMul P B] [Algebra.IsIntegral P B] (q : Ideal B) [q.IsPrime] :
    q.height = (q.under P).height := by
  set p := q.under P with hp
  set I := Ideal.map (algebraMap P B) p with hI
  have hIq : I ≤ q := Ideal.map_comap_le
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ q := by rw [Ideal.mk_ker]; exact hIq
  have hQbar : (Ideal.map (Ideal.Quotient.mk I) q).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have key := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q
  suffices h0 : (Ideal.map (Ideal.Quotient.mk I) q).height = 0 by
    rw [key, ← hI, h0, add_zero]
  refine nonpos_iff_eq_zero.mp ?_
  rw [← ENat.natCast_zero, Ideal.height_le_iff]
  intro Q' hQ' hQ'lt
  exfalso
  set Q := Ideal.comap (Ideal.Quotient.mk I) Q' with hQ
  have hIQ : I ≤ Q := (Ideal.mk_ker (I := I)).symm.trans_le (Ideal.ker_le_comap _)
  have hQq : Q ≤ q := by
    refine (Ideal.comap_mono hQ'lt.le).trans ?_
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    refine sup_le le_rfl ?_
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]; exact hIq
  have hunder : q.under P ≤ Q.under P := by
    change p ≤ Ideal.comap (algebraMap P B) Q
    exact Ideal.le_comap_of_map_le hIQ
  have hQeq : Q = q := eq_of_le_of_under_eq hQq hunder
  have hQ'eq : Ideal.map (Ideal.Quotient.mk I) Q = Q' :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  rw [hQeq] at hQ'eq
  exact absurd (hQ'eq ▸ hQ'lt) (lt_irrefl _)

end HeightAux
end Ideal_height_eq_height_under_of_isIntegrallyClosed_of_isIntegral
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Ideal_height_eq_height_under_of_isIntegrallyClosed_of_isIntegral
universe u
theorem Ideal.height_eq_height_under_of_isIntegrallyClosed_of_isIntegral
    (P B : Type u) [CommRing P] [IsDomain P] [IsNoetherianRing P] [IsIntegrallyClosed P]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [Algebra P B] [FaithfulSMul P B]
    [Algebra.IsIntegral P B] (q : Ideal B) [q.IsPrime] :
    q.height = (q.under P).height :=
  HeightAux.height_eq_height_under P B q
end
end ProofImplementation

end Ideal_height_eq_height_under_of_isIntegrallyClosed_of_isIntegral

section Ideal_height_eq_height_under_of_finiteType_of_isIntegral

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_height_eq_height_under_of_finiteType_of_isIntegral

universe u

end Ideal_height_eq_height_under_of_finiteType_of_isIntegral
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Ideal_height_eq_height_under_of_finiteType_of_isIntegral
universe u
theorem Ideal.height_eq_height_under_of_finiteType_of_isIntegral
    (k A B : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B] [Algebra.IsIntegral A B]
    (q : Ideal B) [q.IsPrime] :
    q.height = (q.under A).height := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin d) k) A := g.toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin d) k) B := ((algebraMap A B).comp g.toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin d) k) A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (MvPolynomial (Fin d) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ A).mpr hinj
  have : FaithfulSMul (MvPolynomial (Fin d) k) B :=
    (faithfulSMul_iff_algebraMap_injective _ B).mpr
      ((FaithfulSMul.algebraMap_injective A B).comp hinj)
  have : Algebra.IsIntegral (MvPolynomial (Fin d) k) A := ⟨hint⟩
  have : Algebra.IsIntegral (MvPolynomial (Fin d) k) B := Algebra.IsIntegral.trans A
  rw [Ideal.height_eq_height_under_of_isIntegrallyClosed_of_isIntegral (MvPolynomial (Fin d) k) B q,
    Ideal.height_eq_height_under_of_isIntegrallyClosed_of_isIntegral (MvPolynomial (Fin d) k) A
      (q.under A), Ideal.under_under]
end
end ProofImplementation

end Ideal_height_eq_height_under_of_finiteType_of_isIntegral

section ringKrullDim_le_of_ringHom_isIntegral

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace ringKrullDim_le_of_ringHom_isIntegral

universe u v

end ringKrullDim_le_of_ringHom_isIntegral
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.ringKrullDim_le_of_ringHom_isIntegral
universe u v
theorem ringKrullDim_le_of_ringHom_isIntegral
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  let : Algebra R S := φ.toAlgebra
  refine Order.krullDim_le_of_strictMono (fun P : PrimeSpectrum S => PrimeSpectrum.comap φ P) ?_
  intro P Q hPQ
  have hle : P.asIdeal ≤ Q.asIdeal := le_of_lt hPQ
  have hne : P.asIdeal ≠ Q.asIdeal := fun h => ne_of_lt hPQ (PrimeSpectrum.ext h)
  obtain ⟨x, hxQ, hxP⟩ : ∃ x ∈ Q.asIdeal, x ∉ P.asIdeal := by
    by_contra h
    exact hne (le_antisymm hle fun y hy => by_contra fun hy' => h ⟨y, hy, hy'⟩)
  change P.asIdeal.comap φ < Q.asIdeal.comap φ
  exact Ideal.under_lt_under_of_integral_mem_sdiff hle ⟨hxQ, hxP⟩ (hφ x)
end
end ProofImplementation

end ringKrullDim_le_of_ringHom_isIntegral

end Src_DotTwoChevalleyPort001

section Src_DotTwoChevalleyPort037

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs
namespace Algebra_IsStandardSmoothOfRelativeDimension_isDiscreteValuationRing_localization_atPrime

universe u v

open IsLocalRing

noncomputable local instance localQuotientField {R : Type*} [CommRing R] (I : Ideal R) [I.IsMaximal] :
    Field (R ⧸ I) :=
  Ideal.Quotient.field I

open Algebra
open Algebra.IsStandardSmoothOfRelativeDimension
namespace Algebra
namespace IsStandardSmoothOfRelativeDimension

theorem isDomain_of_maximalIdeal_eq_span {L : Type*} [CommRing L] [IsLocalRing L]
    [IsNoetherianRing L] {ϖ : L} (hreg : IsSMulRegular L ϖ)
    (hmax : maximalIdeal L = Ideal.span {ϖ}) : IsDomain L := by
  classical
  have hpow : ∀ n : ℕ, maximalIdeal L ^ n = Ideal.span {ϖ ^ n} := fun n => by
    rw [hmax, Ideal.span_singleton_pow]
  have key : ∀ x : L, x ≠ 0 → ∃ (n : ℕ) (w : L), IsUnit w ∧ x = w * ϖ ^ n := by
    intro x hx
    have hex : ∃ n : ℕ, x ∉ maximalIdeal L ^ n := by
      by_contra! h
      apply hx
      have hmem : x ∈ ⨅ n : ℕ, maximalIdeal L ^ n := Ideal.mem_iInf.mpr h
      rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal L).ne_top,
        Ideal.mem_bot] at hmem
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, pow_zero, Ideal.one_eq_top] at this
      exact this trivial
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero hn0
    have hxj : x ∈ maximalIdeal L ^ j := by
      have := Nat.find_min hex (m := j) (by omega)
      exact not_not.mp this
    have hxj1 : x ∉ maximalIdeal L ^ (j + 1) := hj ▸ Nat.find_spec hex
    rw [hpow] at hxj hxj1
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hxj
    refine ⟨j, w, ?_, rfl⟩
    by_contra hw
    apply hxj1
    have hw' : w ∈ maximalIdeal L := hw
    rw [hmax] at hw'
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hw'
    exact Ideal.mem_span_singleton'.mpr ⟨c, by ring⟩
  have : NoZeroDivisors L := ⟨fun {a b} hab => by
    by_contra h
    push Not at h
    obtain ⟨n, w, hw, rfl⟩ := key a h.1
    obtain ⟨m, w', hw', rfl⟩ := key b h.2
    have hreg' : IsSMulRegular L (ϖ ^ (n + m)) := hreg.pow (n + m)
    have h0 : ϖ ^ (n + m) • (w * w') = ϖ ^ (n + m) • (0 : L) := by
      rw [smul_eq_mul, smul_zero, ← hab]; ring
    exact (hw.mul hw').ne_zero (hreg' h0)⟩
  exact NoZeroDivisors.to_isDomain L

theorem atom_main
    {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k A]
    (p : Ideal A) [p.IsMaximal] :
    ∃ _ : IsDomain (Localization.AtPrime p), IsDiscreteValuationRing (Localization.AtPrime p) := by
  classical
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 k A
  let P := MvPolynomial (Fin 1) k
  let halgebra : Algebra P A := g.toRingHom.toAlgebra
  have hetale : Algebra.Etale P A := hg
  have htower : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  let e : P ≃ₐ[k] Polynomial k :=
    (MvPolynomial.renameEquiv k (Equiv.equivPUnit.{1, 1} (Fin 1))).trans
      (MvPolynomial.uniqueAlgEquiv k PUnit)
  have hprincipal : IsPrincipalIdealRing P := IsPrincipalIdealRing.of_surjective e.symm
    e.symm.surjective
  have hPnf : ¬ IsField P := fun h => Polynomial.not_isField (R := k) (e.symm.toMulEquiv.isField h)
  have hnoetherian : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing P A
  let q : Ideal P := p.under P
  have hfiniteType : Algebra.FiniteType k A :=
    (inferInstance : Algebra.FiniteType k P).trans (inferInstance : Algebra.FiniteType P A)
  have hfiniteResidue : Module.Finite k (A ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ p)
  have hfiniteUnder : Module.Finite k (P ⧸ q) :=
    FiniteDimensional.of_injective (IsScalarTower.toAlgHom k (P ⧸ q) (A ⧸ p)).toLinearMap
      (FaithfulSMul.algebraMap_injective (P ⧸ q) (A ⧸ p))
  have hqmax : q.IsMaximal := by
    refine Ideal.Quotient.maximal_of_isField _ ?_
    have hintegral : Algebra.IsIntegral k (P ⧸ q) := Algebra.IsIntegral.of_finite k _
    exact isField_of_isIntegral_of_isField' (R := k) (S := P ⧸ q) (Field.toIsField k)
  have hq0 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hqmax hPnf
  obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal q).principal
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact hq0 (hπ.trans (Submodule.span_zero_singleton P))
  set L := Localization.AtPrime p
  let halgebraLocalization := Localization.AtPrime.algebraOfLiesOver q p
  have hmap : q.map (algebraMap P L) = maximalIdeal L :=
    ((Algebra.isUnramifiedAt_iff_map_eq (R := P) (p := q) (q := p)).mp inferInstance).2
  have hmaxL : maximalIdeal L = Ideal.span {algebraMap P L π} := by
    rw [← hmap, hπ]
    change Ideal.map (algebraMap P L) (Ideal.span {π}) = _
    rw [Ideal.map_span, Set.image_singleton]
  have hflat : Module.Flat P L := Module.Flat.trans P A L
  have hreg : IsSMulRegular L (algebraMap P L π) := by
    have h : IsSMulRegular L π :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ0)
    intro a b hab
    apply h
    simpa [Algebra.smul_def] using hab
  have hne : maximalIdeal L ≠ ⊥ := by
    rw [hmaxL, Ne, Ideal.span_singleton_eq_bot]
    intro h0
    have : (algebraMap P L π) • (1 : L) = (algebraMap P L π) • (0 : L) := by
      simp only [h0, zero_smul]
    exact one_ne_zero (hreg this)
  have hnf : ¬ IsField L := fun hF => hne ((IsLocalRing.isField_iff_maximalIdeal_eq).mp hF)
  have hdom : IsDomain L := isDomain_of_maximalIdeal_eq_span hreg hmaxL
  have hprinc : (maximalIdeal L).IsPrincipal := ⟨⟨algebraMap P L π, hmaxL⟩⟩
  exact ⟨hdom, ((IsDiscreteValuationRing.TFAE L hnf).out 5 1).mp hprinc⟩

end Algebra.IsStandardSmoothOfRelativeDimension
end Algebra_IsStandardSmoothOfRelativeDimension_isDiscreteValuationRing_localization_atPrime
end AlgebraicCurves.Valuations.Proofs

universe u v

theorem
  Algebra.IsStandardSmoothOfRelativeDimension.isDiscreteValuationRing_localization_atPrime
    {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k A]
    (p : Ideal A) [p.IsMaximal] :
    ∃ _ : IsDomain (Localization.AtPrime p), IsDiscreteValuationRing (Localization.AtPrime p) :=
  AlgebraicCurves.Valuations.Proofs.Algebra_IsStandardSmoothOfRelativeDimension_isDiscreteValuationRing_localization_atPrime.Algebra.IsStandardSmoothOfRelativeDimension.atom_main
    (k := k) p
end ProofImplementation

end Src_DotTwoChevalleyPort037

section Src_DotTwoFrobeniusBlocksDraft

open scoped BigOperators IsMulCommutative

namespace DotTwoMerel
noncomputable section
universe u v

theorem commutingMatrixPointAdjoin {k P : Type*} [CommRing k] [CommMonoid P]
    {n : ℕ} (rho : P →* (Matrix (Fin n) (Fin n) k)ˣ) :
    IsMulCommutative
      (Algebra.adjoin k (Set.range fun x : P => (rho x).val)) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
  exact congrArg Units.val ((rho.map_mul x y).symm.trans
    ((congrArg rho (mul_comm x y)).trans (rho.map_mul y x)))

theorem hopfPointMatrixAdjoin_commutative {k H : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] [Coalgebra.IsCocomm k H] {n : ℕ}
    (rho : WithConv (H →ₐ[k] k) →* (Matrix (Fin n) (Fin n) k)ˣ) :
    IsMulCommutative
      (Algebra.adjoin k (Set.range fun x : WithConv (H →ₐ[k] k) => (rho x).val)) :=
  commutingMatrixPointAdjoin rho

theorem exists_splitArtinian_residueMap
    (k : Type u) (B : Type v) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [IsArtinianRing B] [Algebra.IsIntegral k B] :
    ∃ pi : B →ₐ[k] (MaximalSpectrum B → k),
      Function.Surjective pi ∧ RingHom.ker pi.toRingHom = nilradical B := by
  let : ∀ m : MaximalSpectrum B, Field (B ⧸ m.asIdeal) := fun m => Ideal.Quotient.field m.asIdeal
  let residues : (B ⧸ nilradical B) ≃ₐ[k] (MaximalSpectrum B → k) :=
    ((IsArtinianRing.quotNilradicalEquivPi B).restrictScalars k).trans
      (AlgEquiv.piCongrRight fun m =>
        (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m.asIdeal))
          (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))).symm)
  let q : B →ₐ[k] (B ⧸ nilradical B) := Ideal.Quotient.mkₐ k (nilradical B)
  let pi : B →ₐ[k] (MaximalSpectrum B → k) := residues.toAlgHom.comp q
  refine ⟨pi, residues.surjective.comp (Ideal.Quotient.mkₐ_surjective k _), ?_⟩
  ext x
  change residues (q x) = 0 ↔ x ∈ nilradical B
  rw [EmbeddingLike.map_eq_zero_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem exists_frobenius_block_scalars
    {k : Type u} {B : Type v} {ι : Type*}
    [Field k] [CommRing B] [Algebra k B] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [CharP B p] [Fact p.Prime]
    (pi : B →ₐ[k] (ι → k)) (hpi : Function.Surjective pi)
    (hker : IsNilpotent (RingHom.ker pi.toRingHom)) :
    ∃ (m : ℕ) (e : ι → B), CompleteOrthogonalIdempotents e ∧
      (∀ i, pi (e i) = Pi.single i 1) ∧
      (∀ x : B, x ^ (p ^ m) =
        ∑ i, algebraMap k B ((pi x i) ^ (p ^ m)) * e i) ∧
      ∀ (x : Bˣ) (i : ι), IsUnit ((pi x.val i) ^ (p ^ m)) := by
  obtain ⟨N, hN⟩ := hker
  have hK : ∀ x ∈ RingHom.ker pi.toRingHom, IsNilpotent x := by
    intro x hx
    refine ⟨N, ?_⟩
    have h := Ideal.pow_mem_pow hx N
    rw [hN] at h
    exact Ideal.mem_bot.mp h
  obtain ⟨e, he, heq⟩ :=
    CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker pi.toRingHom hK
      (CompleteOrthogonalIdempotents.single (fun _ : ι => k)) (fun i => hpi _)
  have heval (i : ι) : pi (e i) = Pi.single i 1 :=
    congrFun heq i
  have hp : p.Prime := Fact.out
  have hNP : N ≤ p ^ N := (Nat.lt_pow_self hp.one_lt).le
  refine ⟨N, e, he, heval, ?_, ?_⟩
  · intro x
    let d : B := ∑ i, algebraMap k B (pi x i) * e i
    have hd : pi d = pi x := by
      funext j
      change pi (∑ i, algebraMap k B (pi x i) * e i) j = pi x j
      simp only [map_sum, map_mul, pi.commutes, heval, Finset.sum_apply,
        Pi.mul_apply, Pi.algebraMap_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Ne.symm hij]
      · simp
    have hdK : x - d ∈ RingHom.ker pi.toRingHom := by
      change pi (x - d) = 0
      rw [map_sub, hd, sub_self]
    have hh := Ideal.pow_mem_pow hdK N
    rw [hN] at hh
    have hz : (x - d) ^ (p ^ N) = 0 := pow_eq_zero_of_le hNP (Ideal.mem_bot.mp hh)
    calc
      x ^ (p ^ N) = ((x - d) + d) ^ (p ^ N) := by rw [sub_add_cancel]
      _ = (x - d) ^ (p ^ N) + d ^ (p ^ N) := (iterateFrobenius B p N).map_add _ _
      _ = d ^ (p ^ N) := by rw [hz, zero_add]
      _ = ∑ i, (algebraMap k B (pi x i) * e i) ^ (p ^ N) :=
        map_sum (iterateFrobenius B p N) _ Finset.univ
      _ = ∑ i, algebraMap k B ((pi x i) ^ (p ^ N)) * e i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_pow, (he.idem i).pow_eq (pow_ne_zero _ hp.ne_zero), map_pow]
  · intro x i
    let f : B →+* k := (Pi.evalRingHom (fun _ : ι => k) i).comp pi.toRingHom
    exact (IsUnit.map f x.isUnit).pow _

theorem exists_matrix_frobenius_blocks_of_commutative_representation
    (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    (n : ℕ) [Nonempty (Fin n)] {P : Type v} [CommGroup P]
    (rho : P →* (Matrix (Fin n) (Fin n) k)ˣ) :
    ∃ (ι : Type u) (_ : Fintype ι) (m : ℕ) (e : ι → Matrix (Fin n) (Fin n) k),
      CompleteOrthogonalIdempotents e ∧ (∀ i, e i ≠ 0) ∧
      ∀ x : P, ∃ c : ι → k, (∀ i, IsUnit (c i)) ∧
        (rho (x ^ (p ^ m))).val = ∑ i, c i • e i := by
  classical
  let B := Algebra.adjoin k (Set.range fun x : P => (rho x).val)
  let : IsMulCommutative B := commutingMatrixPointAdjoin rho
  let : CommRing B := inferInstance
  let : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  let : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  let : Module.Finite k B :=
    FiniteDimensional.finiteDimensional_submodule B.toSubmodule
  let : IsArtinianRing B := IsArtinianRing.of_finite k B
  obtain ⟨pi, hpi, hker⟩ := exists_splitArtinian_residueMap k B
  let ι := MaximalSpectrum B
  let : Fintype ι := Fintype.ofFinite ι
  have hnil : IsNilpotent (RingHom.ker pi.toRingHom) := by
    rw [hker]
    exact IsArtinianRing.isNilpotent_nilradical B
  obtain ⟨m, e, he, heval, hpowers, hunits⟩ :=
    exists_frobenius_block_scalars p pi hpi hnil
  let rhoB : P →* B := {
    toFun x := ⟨(rho x).val, Algebra.subset_adjoin ⟨x, rfl⟩⟩
    map_one' := Subtype.ext (congrArg Units.val (rho.map_one))
    map_mul' x y := Subtype.ext (congrArg Units.val (rho.map_mul x y)) }
  let E (i : ι) : Matrix (Fin n) (Fin n) k := B.val (e i)
  refine ⟨ι, inferInstance, m, E, he.map B.val.toRingHom, ?_, ?_⟩
  · intro i hi
    have hzero : e i = 0 := Subtype.ext hi
    have h := congrArg (fun x : B => pi x i) hzero
    simp [heval] at h
  · intro x
    let xB : Bˣ :=
      ⟨rhoB x, rhoB x⁻¹,
        by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩
    refine ⟨fun i => (pi (rhoB x) i) ^ (p ^ m), fun i => hunits xB i, ?_⟩
    calc
      (rho (x ^ (p ^ m))).val = B.val (rhoB (x ^ (p ^ m))) := rfl
      _ = B.val (rhoB x ^ (p ^ m)) := by rw [map_pow]
      _ = ∑ i, (pi (rhoB x) i) ^ (p ^ m) • E i := by
        rw [hpowers]
        simp only [map_sum, map_mul, B.val.commutes, Algebra.smul_def, E]

end
end DotTwoMerel

end Src_DotTwoFrobeniusBlocksDraft

section Src_DotTwoFullPolarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization MerelFD.Cube

noncomputable section

namespace DotTwoFullPolarization

universe u

section Sys

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
  [IsProper A.hom] [IrreducibleSpace A.left]
  (G : PointLaw A) (L : GermLine A.left) (E : Movable A.left)

theorem fullSystem (hL : SymmetricPair G L E.val)
    (hb : ∀ x : A.left, ∃ b : Coeff A.left, IsSection L b ∧ IsUnit (b x))
    (hmix : ∀ a b c : A ⟶ A, Trivial (mixedLine G L a b c))
    {S : Type} [AddCommGroup S] (e : S) :
    let _ := G.group A
    ∀ f : S →+ (A ⟶ A), f e = 𝟙 A →
      ∃ m : S → Movable A.left, m e = E ∧
        Nonempty (PolarizedFamily (A := A) e f m (SectionSpace A L)) ∧
        ∀ s t : S, Nonempty (Pencil (m (s + t) * m (s - t) : Movable A.left).val
          (m s * m s * (m t * m t) : Movable A.left).val) := by
  intro inst f he
  obtain ⟨m, hme, ⟨sys⟩, hm, hp⟩ := choose_represented_sections L E hL.1 hb e f he
  have hpar (s t : S) : Nonempty (Pencil (m (s + t) * m (s - t) : Movable A.left).val
      (m s * m s * (m t * m t) : Movable A.left).val) := by
    have h := represents_mul (hm (s + t)) (hm (s - t))
    rw [map_add, map_sub] at h
    exact pencil_of_trivial
      (MerelFD.Cube.parallelogram G L hL.2.2.1 (f s) (f t) (hmix _ _ _))
      h (represents_mul (represents_mul (hm s) (hm s)) (represents_mul (hm t) (hm t)))
  refine ⟨m, hme, ⟨⟨sys, by rw [hme]; exact hL.2.1, hp, ?_, ?_, fun s => hpar s e⟩⟩, hpar⟩
  · have h := hm 0
    rw [map_zero] at h
    exact pencil_of_trivial (by rw [div_one]; exact MerelFD.Cube.pull_zero G L A)
      h (represents_one _)
  · intro s
    have h := hm (-s)
    rw [map_neg, MerelFD.Cube.pull_neg G L hL.2.2.1] at h
    exact pencil_of_represents h (hm s)

end Sys

section Intersection

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (.of K))}
  [IsProper A.hom] [IrreducibleSpace A.left] {g : ℕ} {S : Type} [AddCommGroup S]
  {α : Type u} [AddCommGroup α] [Module K α]

theorem fullForm (G : PointLaw A) (hdim : topologicalKrullDim A.left = g)
    (e : S) (f : S → (A ⟶ A)) (m : S → Movable A.left)
    (L : PolarizedFamily (A := A) e f m α)
    (hpar : ∀ s t : S, Nonempty (Pencil (m (s + t) * m (s - t) : Movable A.left).val
      (m s * m s * (m t * m t) : Movable A.left).val)) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (D : S → W)
      (T : (Fin g → W) →ₘₗ[ℚ] ℚ),
      T (fun _ => D e) ≠ 0 ∧ D 0 = 0 ∧ (∀ s, D (-s) = D s) ∧
      (∀ s t, D (s + t) + D (s - t) = D s + D s + (D t + D t)) ∧
      (∀ s, IsFinite (f s).left → Flat (f s).left → Surjective (f s).left →
        ∀ y : A.left, T (fun _ => D s) / T (fun _ => D e) = ((f s).left.finrank y : ℚ)) := by
  have hp := topProduct_pos G hdim.le (fun _ => m e) hdim.ge (fun _ => L.affine)
  have hz := (intersectionClass_pencil G hdim.le (L := m 0) (M := 1) L.at_zero).trans
    (intersectionClass_one G hdim.le)
  have hs (s : S) := intersectionClass_pencil G hdim.le (L := m (-s)) (M := m s) (L.even s)
  have hc (s t : S) := intersectionClass_pencil G hdim.le (L := m (s + t) * m (s - t))
    (M := m s * m s * (m t * m t)) (hpar s t)
  simp only [intersectionClass_mul] at hc
  let F (a : Fin g → S) : ℚ := topProduct G hdim.le (m ∘ a)
  obtain ⟨W, hW, hQ, D, T, U, hinj, hD, hT⟩ := exists_test_form F
  have htest (s : S) (i : Fin g) (a : Fin g → S) :
      U (D s) i a = intersectionClass G hdim.le (m s) i (m ∘ a) := by
    rw [hD]
    have he : m ∘ Function.update a i s = Function.update (m ∘ a) i (m s) := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    unfold F intersectionClass
    rw [he]
  have diag (s : S) : T (fun _ => D s) = topProduct G hdim.le (fun _ => m s) :=
    hT (fun _ => s)
  refine ⟨W, hW, hQ, D, T, ?_, hinj ?_, fun s => hinj ?_, fun s t => hinj ?_, ?_⟩
  · rw [diag]
    exact Nat.cast_ne_zero.mpr hp.ne'
  · funext i a
    rw [htest, hz, map_zero]
    rfl
  · funext i a
    rw [htest, htest, hs]
  · funext i a
    simp only [map_add, Pi.add_apply, htest]
    exact congrFun (congrFun (hc s t) i) (m ∘ a)
  · intro s hfin hflat hsurj y
    rw [diag s, diag e, topProduct_projection_pencil G hdim.le (m e) L.system (f s) y (m s) (L.pull s),
      Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp.ne')]

end Intersection

section FiniteField

variable {K : Type} [Field K] [Fintype K] {A : Over (Spec (.of K))}
  [IsProper A.hom] [GeometricallyConnected A.hom] [AlgebraicGeometry.IsReduced A.left]
  {g : ℕ}

theorem finiteFieldForm (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra.IsIntegral K Ω] (G : PointLaw A) (hdim : topologicalKrullDim A.left = g)
    (y : A.left) :
    let _ := G.group A
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (D : (A ⟶ A) → W)
      (T : (Fin g → W) →ₘₗ[ℚ] ℚ),
      T (fun _ => D (𝟙 A)) ≠ 0 ∧ D 0 = 0 ∧ (∀ f, D (-f) = D f) ∧
      (∀ f h, D (f + h) + D (f - h) = D f + D f + (D h + D h)) ∧
      (∀ f : A ⟶ A, IsFinite f.left ∧ Etale f.left →
        T (fun _ => D f) / T (fun _ => D (𝟙 A)) = (f.left.finrank y : ℚ)) := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let Y := (Over.pullback k).obj A
  let P := baseChangeLaw G k
  have := geometricallyReduced_finiteField A.hom
  have : IsIntegral Y.left := group_family_integral G k
  have : IsProper Y.hom := baseChange_proper k A
  have : GeometricallyConnected Y.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd A.hom k))
  have : GeometricallyReduced Y.hom :=
    inferInstanceAs (GeometricallyReduced (pullback.snd A.hom k))
  let _ := G.group A
  let _ := P.group Y
  obtain ⟨H, hH, E, L, he, hs, hb, hloc⟩ := polarization_seed G k
  have hm (a b c : Y ⟶ Y) : Trivial (mixedLine P L a b c) :=
    MerelFD.Cube.cube_of_local P L _ hloc a b c
  obtain ⟨m, hme, ⟨hp⟩, hpar⟩ := fullSystem P L E hs hb hm (𝟙 A) (baseChangeHom G k A)
    ((Over.pullback k).map_id A)
  obtain ⟨W, hW, hQ, D, T, hn, h0, hs', hquad, hd⟩ :=
    fullForm P (dim_baseChange_eq Ω (A := A) hdim) (𝟙 A)
      (fun f : A ⟶ A => (Over.pullback k).map f) m hp hpar
  refine ⟨W, hW, hQ, D, T, hn, h0, hs', hquad, ?_⟩
  rintro f ⟨hf, het⟩
  obtain ⟨hfin, hflat, hsurj, hr⟩ := baseChange_endomorphism k f
  let z := Classical.choice (inferInstance : Nonempty Y.left)
  exact (hd f hfin hflat hsurj z).trans (congrArg Nat.cast (hr y z))

end FiniteField

end DotTwoFullPolarization

end

end Src_DotTwoFullPolarization

section Src_DotTwoNeronPort026

universe u

open IsLocalRing

def SmoothFieldFiberRegularStalksInput : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A],
    Algebra.Smooth k A → ∀ (p : Ideal A) [p.IsPrime],
      IsRegularLocalRing (Localization.AtPrime p)

namespace SmoothFieldFiberRegularStalks

theorem isRegularLocalRing_of_isField (R : Type*) [CommRing R] (hf : IsField R) :
    IsRegularLocalRing R := by
  let : Field R := IsField.toField hf
  infer_instance

theorem isRegularLocalRing_atPrime_of_artinian_reduced
    (A : Type*) [CommRing A] [IsArtinianRing A] [IsReduced A]
    (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) :=
  isRegularLocalRing_of_isField _
    (IsArtinianRing.isField_of_isReduced_of_isLocalRing (Localization.AtPrime p))

theorem isRegularRing_of_isArtinianRing_of_isReduced
    (A : Type*) [CommRing A] [IsArtinianRing A] [IsReduced A] :
    IsRegularRing A := by
  refine isRegularRing_iff.mpr ?_
  intro p hp
  exact isRegularLocalRing_atPrime_of_artinian_reduced A p

theorem isRegularLocalRing_localization_atPrime_of_formallyUnramified
    (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FormallyUnramified k A] [Algebra.EssFiniteType k A]
    (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : Algebra.FormallyUnramified A (Localization.AtPrime p) :=
    Algebra.FormallyUnramified.of_isLocalization (Rₘ := Localization.AtPrime p) p.primeCompl
  have : Algebra.FormallyUnramified k (Localization.AtPrime p) :=
    Algebra.FormallyUnramified.comp k A (Localization.AtPrime p)
  have : Module.Finite k (Localization.AtPrime p) :=
    Algebra.FormallyUnramified.finite_of_free k (Localization.AtPrime p)
  have : IsArtinianRing (Localization.AtPrime p) :=
    IsArtinianRing.of_finite k (Localization.AtPrime p)
  have : IsReduced (Localization.AtPrime p) :=
    Algebra.FormallyUnramified.isReduced_of_field k (Localization.AtPrime p)
  exact isRegularLocalRing_of_isField _
    (IsArtinianRing.isField_of_isReduced_of_isLocalRing (Localization.AtPrime p))

theorem isRegularLocalRing_localization_atPrime_of_etale
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.Etale k A]
    (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) :=
  isRegularLocalRing_localization_atPrime_of_formallyUnramified k A p

theorem isRegularRing_of_etale
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.Etale k A] :
    IsRegularRing A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine isRegularRing_iff.mpr ?_
  intro p hp
  exact isRegularLocalRing_localization_atPrime_of_etale k A p

theorem smoothFieldFiberRegularStalksInput_iff :
    SmoothFieldFiberRegularStalksInput.{u} ↔
      ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A],
        Algebra.Smooth k A → ∀ (p : Ideal A) [p.IsPrime],
          IsRegularLocalRing (Localization.AtPrime p) :=
  Iff.rfl

theorem isRegularRing_of_smooth_of_input
    (hinput : SmoothFieldFiberRegularStalksInput.{u})
    (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A] :
    IsRegularRing A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine isRegularRing_iff.mpr ?_
  intro p hp
  exact hinput k A ‹Algebra.Smooth k A› p

theorem eps_ne_zero (K : Type*) [Field K] : (DualNumber.eps : DualNumber K) ≠ 0 := by
  intro heq
  have h1 := congrArg TrivSqZeroExt.snd heq
  exact one_ne_zero h1

theorem nilradical_dualNumber_eq_span_eps (K : Type*) [Field K] :
    nilradical (DualNumber K) = Ideal.span {(DualNumber.eps : DualNumber K)} := by
  rcases DualNumber.ideal_trichotomy (nilradical (DualNumber K)) with h0 | h1 | h2
  · exfalso
    have hin : (DualNumber.eps : DualNumber K) ∈ nilradical (DualNumber K) :=
      mem_nilradical.mpr DualNumber.isNilpotent_eps
    rw [h0] at hin
    exact eps_ne_zero K (by simpa using hin)
  · exact h1
  · exfalso
    have hone : IsNilpotent (1 : DualNumber K) :=
      mem_nilradical.mp (h2 ▸ Submodule.mem_top)
    obtain ⟨n, hn⟩ := hone
    rw [one_pow] at hn
    exact one_ne_zero hn

theorem ringKrullDim_dualNumber_eq_zero (K : Type*) [Field K] :
    ringKrullDim (DualNumber K) = 0 := by
  have : (nilradical (DualNumber K)).IsMaximal := by
    rw [nilradical_dualNumber_eq_span_eps K]
    exact DualNumber.isMaximal_span_singleton_eps
  have : Ring.KrullDimLE 0 (DualNumber K) :=
    Ring.KrullDimLE.of_isMaximal_nilradical (DualNumber K)
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance

theorem spanFinrank_maximalIdeal_dualNumber_eq_one (K : Type*) [Field K] :
    (maximalIdeal (DualNumber K)).spanFinrank = 1 := by
  rw [DualNumber.maximalIdeal_eq_span_singleton_eps, ← Ideal.submodule_span_eq]
  exact Submodule.spanFinrank_singleton (eps_ne_zero K)

theorem not_isRegularLocalRing_dualNumber (K : Type*) [Field K] :
    ¬ IsRegularLocalRing (DualNumber K) := by
  intro h
  have hspan := h.spanFinrank_maximalIdeal
  rw [ringKrullDim_dualNumber_eq_zero K, spanFinrank_maximalIdeal_dualNumber_eq_one K]
    at hspan
  have h10 : (1 : ℕ) = 0 := by exact_mod_cast hspan
  exact one_ne_zero h10

theorem isField_of_isRegularLocalRing_of_krullDimLE_zero
    (R : Type*) [CommRing R] [Ring.KrullDimLE 0 R] [IsRegularLocalRing R] :
    IsField R := by
  have hspan := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [ringKrullDimZero_iff_ringKrullDim_eq_zero.mp ‹Ring.KrullDimLE 0 R›] at hspan
  have h0 : (maximalIdeal R).spanFinrank = 0 := by exact_mod_cast hspan
  exact IsLocalRing.isField_iff_maximalIdeal_eq.mpr
    ((Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp h0)

theorem not_isRegularLocalRing_localization_atPrime_dualNumber (K : Type*) [Field K] :
    ¬ IsRegularLocalRing (Localization.AtPrime (maximalIdeal (DualNumber K))) := by
  intro h
  have : IsNoetherianRing (DualNumber K) := PrincipalIdealRing.isNoetherianRing
  have : (nilradical (DualNumber K)).IsMaximal := by
    rw [nilradical_dualNumber_eq_span_eps K]
    exact DualNumber.isMaximal_span_singleton_eps
  have : Ring.KrullDimLE 0 (DualNumber K) :=
    Ring.KrullDimLE.of_isMaximal_nilradical (DualNumber K)
  have : IsArtinianRing (DualNumber K) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hf : IsField (Localization.AtPrime (maximalIdeal (DualNumber K))) :=
    isField_of_isRegularLocalRing_of_krullDimLE_zero
      (Localization.AtPrime (maximalIdeal (DualNumber K)))
  let := IsField.toField (R := Localization.AtPrime (maximalIdeal (DualNumber K))) hf
  have hz : algebraMap (DualNumber K)
      (Localization.AtPrime (maximalIdeal (DualNumber K))) DualNumber.eps = 0 :=
    (DualNumber.isNilpotent_eps.map (algebraMap (DualNumber K)
      (Localization.AtPrime (maximalIdeal (DualNumber K))))).eq_zero
  obtain ⟨⟨m, hm⟩, hm'⟩ := (IsLocalization.map_eq_zero_iff
    (maximalIdeal (DualNumber K)).primeCompl
    (Localization.AtPrime (maximalIdeal (DualNumber K))) DualNumber.eps).mp hz
  have hu : IsUnit m := by
    by_contra hnu
    exact hm ((IsLocalRing.mem_maximalIdeal m).mpr hnu)
  exact eps_ne_zero K (hu.mul_right_eq_zero.mp hm')

theorem not_forall_regular_stalks_without_smooth :
    ¬ (∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (p : Ideal A) [p.IsPrime],
        IsRegularLocalRing (Localization.AtPrime p)) := by
  intro hclaim
  exact not_isRegularLocalRing_localization_atPrime_dualNumber ℚ
    (hclaim ℚ (DualNumber ℚ) (maximalIdeal (DualNumber ℚ)))

end SmoothFieldFiberRegularStalks

end Src_DotTwoNeronPort026

section Src_DotTwoNeronPort042

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.isOpen_irreducibleComponent_of_isDomain_stalk

universe u

open CategoryTheory AlgebraicGeometry

namespace FltWs29
namespace C2
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

theorem eq_irreducibleComponent_of_mem {X : Scheme.{u}} {x : X} (hx : IsDomain (X.presheaf.stalk x))
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) (hxZ : x ∈ Z) : Z = irreducibleComponent x := by
  have hZ' := irreducibleComponent_mem_irreducibleComponents x
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
  obtain ⟨ξ', hξ'⟩ := QuasiSober.sober hZ'.1 isClosed_irreducibleComponent
  have h1 : ξ ⤳ x := hξ.specializes hxZ
  have h2 : ξ' ⤳ x := hξ'.specializes mem_irreducibleComponent
  have hr : Set.range (X.fromSpecStalk x).base = {y | y ⤳ x} := Scheme.range_fromSpecStalk
  obtain ⟨p, hp⟩ : ξ ∈ Set.range (X.fromSpecStalk x).base := by rw [hr]; exact h1
  obtain ⟨p', hp'⟩ : ξ' ∈ Set.range (X.fromSpecStalk x).base := by rw [hr]; exact h2
  let _ : IsDomain (X.presheaf.stalk x) := hx
  set g : X := (X.fromSpecStalk x).base (genericPoint (Spec (X.presheaf.stalk x))) with hg
  have hc : Continuous (X.fromSpecStalk x).base := (X.fromSpecStalk x).continuous
  have hg1 : g ⤳ ξ := hp ▸ (genericPoint_specializes p).map hc
  have hg2 : g ⤳ ξ' := hp' ▸ (genericPoint_specializes p').map hc
  have hcl : IsIrreducible (closure ({g} : Set X)) := isIrreducible_singleton.closure
  have hsub : Z ⊆ closure {g} := by
    rw [← hξ.def]; exact specializes_iff_closure_subset.mp hg1
  have hsub' : irreducibleComponent x ⊆ closure {g} := by
    rw [← hξ'.def]; exact specializes_iff_closure_subset.mp hg2
  have e1 : closure {g} = Z := Set.Subset.antisymm (hZ.2 hcl hsub) hsub
  have e2 : closure {g} = irreducibleComponent x := Set.Subset.antisymm (hZ'.2 hcl hsub') hsub'
  exact e1.symm.trans e2

theorem exists_open_subset_irreducibleComponent {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) (z : X) :
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ irreducibleComponent z := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let φ : ↥(Spec Γ(X, U)) → (U : Set X) := fun q => ⟨hU.fromSpec.base q, by
    have : hU.fromSpec.base q ∈ Set.range hU.fromSpec.base := ⟨q, rfl⟩
    rwa [hU.range_fromSpec] at this⟩
  have hφc : Continuous φ := hU.fromSpec.continuous.subtype_mk _
  have hφs : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have : y ∈ Set.range hU.fromSpec.base := by rw [hU.range_fromSpec]; exact hy
    obtain ⟨q, rfl⟩ := this
    exact ⟨q, rfl⟩
  let _ : NoetherianSpace (U : Set X) := noetherianSpace_of_surjective φ hφc hφs
  set z' : (U : Set X) := ⟨z, hzU⟩
  set F : Set (U : Set X) := ⋃ C ∈ {C ∈ irreducibleComponents (U : Set X) | z' ∉ C}, C with hF
  have hFfin : {C ∈ irreducibleComponents (U : Set X) | z' ∉ C}.Finite :=
    NoetherianSpace.finite_irreducibleComponents.subset (Set.sep_subset _ _)
  have hFcl : IsClosed F := hFfin.isClosed_biUnion fun C hC =>
    isClosed_of_mem_irreducibleComponents C hC.1
  have hzF : z' ∉ F := by
    simp only [hF, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, and_imp]
    exact fun C _ hzC hzC' => hzC hzC'
  refine ⟨Subtype.val '' Fᶜ, U.isOpen.isOpenMap_subtype_val _ hFcl.isOpen_compl, ⟨z', hzF, rfl⟩, ?_⟩
  rintro _ ⟨y, hyF, rfl⟩
  have hC := irreducibleComponent_mem_irreducibleComponents y
  have hzC : z' ∈ irreducibleComponent y := by
    by_contra h
    exact hyF (Set.mem_biUnion (x := irreducibleComponent y) ⟨hC, h⟩ mem_irreducibleComponent)
  have hS : IsIrreducible (Subtype.val '' irreducibleComponent y : Set X) :=
    hC.1.image _ continuous_subtype_val.continuousOn
  obtain ⟨W, hWpre, hSW, hWmax⟩ := exists_preirreducible _ hS.2
  have hWirr : IsIrreducible W := ⟨⟨z, hSW ⟨z', hzC, rfl⟩⟩, hWpre⟩
  have hWcomp : W ∈ irreducibleComponents X :=
    ⟨hWirr, fun u hu hWu => (hWmax u hu.2 hWu).le⟩
  have hWeq : W = irreducibleComponent z := eq_irreducibleComponent_of_mem (hX z) hWcomp (hSW ⟨z',
    hzC, rfl⟩)
  rw [← hWeq]
  exact hSW ⟨y, mem_irreducibleComponent, rfl⟩

theorem main {X : Scheme.{u}} [IsLocallyNoetherian X] (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
  (x : X) :
    IsOpen (irreducibleComponent x) ∧ ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z =
      irreducibleComponent x := by
  refine ⟨?_, fun Z hZ hxZ => eq_irreducibleComponent_of_mem (hX x) hZ hxZ⟩
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  have hzx : irreducibleComponent x = irreducibleComponent z :=
    eq_irreducibleComponent_of_mem (hX z) (irreducibleComponent_mem_irreducibleComponents x) hz
  obtain ⟨O, hO, hzO, hOsub⟩ := exists_open_subset_irreducibleComponent hX z
  exact ⟨O, hzx ▸ hOsub, hO, hzO⟩

end FltWs29.C2

end isOpen_irreducibleComponent_of_isDomain_stalk
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.isOpen_irreducibleComponent_of_isDomain_stalk
universe u
open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk
    {X : Scheme.{u}} [IsLocallyNoetherian X] (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    IsOpen (irreducibleComponent x) ∧ ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z =
      irreducibleComponent x :=
  FltWs29.C2.main hX x
end
end ProofImplementation

end Src_DotTwoNeronPort042

section Src_DotTwoNeronPort080

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs
namespace IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes

open IsLocalRing

namespace Ws10Flat

section Local

variable {B : Type*} [CommRing B]

theorem exists_maximalIdeal_eq_colon_of_eq_radical_colon [IsNoetherianRing B] [IsLocalRing B]
    {I : Ideal B} {y : B} (h : maximalIdeal B = (I.colon {y}).radical) :
    ∃ y' : B, maximalIdeal B = I.colon {y'} := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, maximalIdeal B ^ n ≤ I.colon {y} :=
    Ideal.exists_pow_le_of_le_radical_of_fg h.le (IsNoetherian.noetherian _)
  have hex : ∃ k : ℕ, maximalIdeal B ^ k ≤ I.colon {y} := ⟨n, hn⟩
  set k := Nat.find hex with hk_def
  have hk : maximalIdeal B ^ k ≤ I.colon {y} := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero, Ideal.one_eq_top, top_le_iff] at hk
    rw [hk, Ideal.radical_top] at h
    exact (maximalIdeal.isMaximal B).ne_top h
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hlt : ¬ maximalIdeal B ^ j ≤ I.colon {y} := Nat.find_min hex (by omega)
  obtain ⟨s, hs, hsy⟩ : ∃ s ∈ maximalIdeal B ^ j, s ∉ I.colon {y} :=
    IsConcreteLE.not_le_iff_exists.mp hlt
  refine ⟨s * y, le_antisymm ?_ ?_⟩
  · intro m hm
    rw [Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc]
    have : m * s ∈ maximalIdeal B ^ k := by
      rw [hj, pow_succ']
      exact Ideal.mul_mem_mul hm hs
    simpa [Submodule.mem_colon_singleton] using hk this
  · refine IsLocalRing.le_maximalIdeal fun htop => hsy ?_
    have h1 : (1 : B) ∈ I.colon {s * y} := by rw [htop]; trivial
    simpa [Submodule.mem_colon_singleton] using h1

theorem colon_bot_quotient_mk_eq (I : Ideal B) (y : B) :
    (⊥ : Submodule B (B ⧸ I)).colon {Ideal.Quotient.mk I y} = I.colon {y} := by
  ext r
  have hr : r • Ideal.Quotient.mk I y = Ideal.Quotient.mk I (r * y) := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot, hr,
    Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul]

variable [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [IsLocalRing B]

theorem isDiscreteValuationRing_of_maximalIdeal_eq_colon
    {x y : B} (hx : x ≠ 0) (h : maximalIdeal B = (Ideal.span {x}).colon {y}) :
    IsDiscreteValuationRing B := by
  classical
  have h' : ∀ b : B, b ∈ maximalIdeal B ↔ b * y ∈ Ideal.span {x} := fun b => by
    rw [h, Submodule.mem_colon_singleton, smul_eq_mul]
  have h1 : (1 : B) ∉ maximalIdeal B := fun h1 =>
    (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hy : y ∉ Ideal.span {x} := fun hy => h1 ((h' 1).mpr (by simpa using hy))
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (Ideal.zero_mem _)
  have key : ∀ m : B, m ∈ maximalIdeal B → ∃ b : B, m * y = x * b := fun m hm => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ((h' m).mp hm)
    exact ⟨b, by rw [← hb, mul_comm]⟩
  choose! b hb using key
  have hnf : ¬ IsField B := by
    intro hF
    apply hy
    obtain ⟨xi, hxi⟩ := hF.mul_inv_cancel hx
    exact Ideal.mem_span_singleton'.mpr ⟨y * xi, by rw [mul_assoc, mul_comm xi x, hxi, mul_one]⟩
  by_cases hcase : ∃ m ∈ maximalIdeal B, b m ∉ maximalIdeal B
  · obtain ⟨m, hm, hbm⟩ := hcase
    have hu : IsUnit (b m) := by
      by_contra hu; exact hbm ((IsLocalRing.mem_maximalIdeal _).mpr hu)
    obtain ⟨u, hu'⟩ := hu
    set n : B := m * ↑u⁻¹ with hn_def
    have hxn : x = y * n := by
      have e := hb m hm
      rw [← hu'] at e
      calc x = x * ↑u * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = m * y * ↑u⁻¹ := by rw [e]
        _ = y * n := by ring
    have hn : n ∈ maximalIdeal B := Ideal.mul_mem_right _ _ hm
    have hprinc : (maximalIdeal B).IsPrincipal := by
      refine ⟨⟨n, le_antisymm ?_ ?_⟩⟩
      · intro m' hm'
        have e := hb m' hm'
        rw [hxn] at e
        have : m' = n * b m' := by
          have e' : y * m' = y * (n * b m') := by rw [mul_comm y m', e]; ring
          exact mul_left_cancel₀ hy0 e'
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self n)
      · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
        exact hn
    exact ((IsDiscreteValuationRing.TFAE B hnf).out 1 5).mpr hprinc
  · push Not at hcase
    exfalso
    let K := FractionRing B
    have hinj : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
    have hxK : algebraMap B K x ≠ 0 := fun e => hx (hinj (by rw [e, map_zero]))
    let z : K := algebraMap B K y / algebraMap B K x
    let N : Submodule B K := IsLocalization.coeSubmodule K (maximalIdeal B)
    have hNfg : N.FG := Submodule.FG.map _ (IsNoetherian.noetherian _)
    have hNne : N ≠ ⊥ := by
      intro hN
      have : maximalIdeal B = ⊥ := by
        refine (Submodule.eq_bot_iff _).mpr fun m hm => ?_
        have hmN : algebraMap B K m ∈ N := ⟨m, hm, rfl⟩
        rw [hN, Submodule.mem_bot] at hmN
        exact hinj (by rw [hmN, map_zero])
      exact hnf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr this)
    have hz : ∀ v ∈ N, z • v ∈ N := by
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨b m, hcase m hm, ?_⟩
      have e := hb m hm
      change algebraMap B K (b m) = z • algebraMap B K m
      rw [smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hxK, ← map_mul, ← map_mul]
      congr 1
      rw [mul_comm (b m) x, ← e, mul_comm]
    have hzint : IsIntegral B z := isIntegral_of_smul_mem_submodule N hNne hNfg z hz
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzint
    apply hy
    refine Ideal.mem_span_singleton'.mpr ⟨c, hinj ?_⟩
    rw [map_mul, hc, div_mul_cancel₀ _ hxK]

theorem isDiscreteValuationRing_of_maximalIdeal_eq_radical_colon
    {x y : B} (hx : x ≠ 0) (h : maximalIdeal B = ((Ideal.span {x}).colon {y}).radical) :
    IsDiscreteValuationRing B := by
  obtain ⟨y', hy'⟩ := exists_maximalIdeal_eq_colon_of_eq_radical_colon h
  exact isDiscreteValuationRing_of_maximalIdeal_eq_colon hx hy'

theorem isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes
    {x : B} (hx : x ≠ 0) (h : maximalIdeal B ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing B := by
  have h' : IsAssociatedPrime (maximalIdeal B) (B ⧸ Ideal.span {x}) := h
  obtain ⟨z, hz⟩ := h'.eq_radical_colon
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine isDiscreteValuationRing_of_maximalIdeal_eq_radical_colon hx (y := y) ?_
  rw [hz, colon_bot_quotient_mk_eq]

end Local

end Ws10Flat

end IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes
end Proofs
end Valuations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Valuations AlgebraicCurves.Valuations.Proofs AlgebraicCurves.Valuations.Proofs.IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes
open IsLocalRing
theorem IsIntegrallyClosed.isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [IsLocalRing
      B]
    {x : B} (hx : x ≠ 0)
    (h : IsLocalRing.maximalIdeal B ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing B :=
  Ws10Flat.isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes hx h
end
end ProofImplementation

end Src_DotTwoNeronPort080

section Src_DotTwoNeronPort102

open CategoryTheory

universe u v

namespace AlgebraicGeometry
namespace Scheme
namespace QuotGlue

theorem overlap_cocycle
    {I : Type v} {X : Scheme.{u}}
    (W : I → X.Opens) (Y : I → Scheme.{u})
    (p : ∀ i, (W i).toScheme ⟶ Y i)
    (V : ∀ i, I → (Y i).Opens)
    (eX : ∀ i j, (p i ⁻¹ᵁ V i j : Scheme.{u}) ≅ (p j ⁻¹ᵁ V j i : Scheme.{u}))
    (φ : ∀ i j, (V i j : Scheme.{u}) ≅ (V j i : Scheme.{u}))
    (hpreimage : ∀ i j, p i ⁻¹ᵁ V i j = (W i).ι ⁻¹ᵁ W j)
    (heX : ∀ i j, (eX i j).hom ≫ Scheme.Opens.ι _ ≫ (W j).ι =
      Scheme.Opens.ι _ ≫ (W i).ι)
    (hφ : ∀ i j, (p i ∣_ V i j) ≫ (φ i j).hom = (eX i j).hom ≫ (p j ∣_ V j i))
    (hepi : ∀ i j (O : (V i j : Scheme.{u}).Opens), Epi ((p i ∣_ V i j) ∣_ O))
    (hinter : ∀ i j k, (V i j).ι ⁻¹ᵁ V i k ≤
      (φ i j).hom ⁻¹ᵁ ((V j i).ι ⁻¹ᵁ V j k))
    (x y z : I) :
    ((φ x y).hom.resLE ((V y x).ι ⁻¹ᵁ (V y z))
        ((V x y).ι ⁻¹ᵁ (V x z)) (hinter x y z) ≫
      ((Y y).restrictRestrictComm (V y x)
          (V y z)).hom ≫
        ((V y z).ι ⁻¹ᵁ (V y x)).ι ≫
          (φ y z).hom ≫ (V z y).ι) =
    ((Y x).restrictRestrictComm (V x y)
        (V x z)).hom ≫
      ((V x z).ι ⁻¹ᵁ (V x y)).ι ≫
        (φ x z).hom ≫ (V z x).ι := by
  set O : (V x y : Scheme.{u}).Opens :=
    (V x y).ι ⁻¹ᵁ (V x z) with hO
  have : Epi ((p x ∣_ V x y) ∣_ O) := hepi x y O
  rw [← cancel_epi ((p x ∣_ V x y) ∣_ O)]
  have hQ : ((p x ∣_ V x y) ∣_ O) ≫ O.ι =
      ((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (p x ∣_ V x y) := morphismRestrict_ι _ _
  have hmem : ∀ u : ↑((p x ∣_ V x y) ⁻¹ᵁ O),
      (((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (p x ⁻¹ᵁ V x y).ι) u ∈
        p x ⁻¹ᵁ V x z := by
    intro u
    have h1 : ((p x ∣_ V x y) ⁻¹ᵁ O).ι u ∈
        (((p x ∣_ V x y) ⁻¹ᵁ O : (_ : Scheme.{u}).Opens) : Set _) :=
      (Scheme.Opens.range_ι _).le ⟨u, rfl⟩
    have h2 : ((((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (p x ∣_ V x y) ≫ (V x y).ι) u) ∈
        V x z := h1
    rw [morphismRestrict_ι] at h2
    exact h2
  have hmemW : ∀ u : ↑((p x ∣_ V x y) ⁻¹ᵁ O),
      (((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (p x ⁻¹ᵁ V x y).ι ≫ (W x).ι) u ∈
        W z := by
    intro u
    have := hmem u
    rw [hpreimage] at this
    exact this
  let lam₁ : ((p x ∣_ V x y) ⁻¹ᵁ O : Scheme.{u}) ⟶ (p x ⁻¹ᵁ V x z) :=
    IsOpenImmersion.lift (p x ⁻¹ᵁ V x z).ι
      (((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (p x ⁻¹ᵁ V x y).ι) (by
        rintro _ ⟨u, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact hmem u)
  have hlam₁ : lam₁ ≫ (p x ⁻¹ᵁ V x z).ι =
      ((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (p x ⁻¹ᵁ V x y).ι :=
    IsOpenImmersion.lift_fac _ _ _
  let kap : ((p x ∣_ V x y) ⁻¹ᵁ O : Scheme.{u}) ⟶ (W z : Scheme.{u}) :=
    IsOpenImmersion.lift (W z).ι
      (((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (p x ⁻¹ᵁ V x y).ι ≫ (W x).ι) (by
        rintro _ ⟨u, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact hmemW u)
  have hkap : kap ≫ (W z).ι =
      ((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (p x ⁻¹ᵁ V x y).ι ≫ (W x).ι :=
    IsOpenImmersion.lift_fac _ _ _
  let lam₂ : ((p x ∣_ V x y) ⁻¹ᵁ O : Scheme.{u}) ⟶ (p y ⁻¹ᵁ V y z) :=
    IsOpenImmersion.lift (p y ⁻¹ᵁ V y z).ι
      (((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (eX x y).hom ≫
        (p y ⁻¹ᵁ V y x).ι) (by
        rintro _ ⟨u, rfl⟩
        rw [Scheme.Opens.range_ι]
        change _ ∈ p y ⁻¹ᵁ V y z
        rw [hpreimage]
        change ((((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (eX x y).hom ≫ Scheme.Opens.ι _ ≫ (W y).ι) u) ∈ W z
        rw [heX]
        exact hmemW u)
  have hlam₂ : lam₂ ≫ (p y ⁻¹ᵁ V y z).ι =
      ((p x ∣_ V x y) ⁻¹ᵁ O).ι ≫ (eX x y).hom ≫
        (p y ⁻¹ᵁ V y x).ι :=
    IsOpenImmersion.lift_fac _ _ _
  have σx : ((Y x).restrictRestrictComm (V x y)
      (V x z)).hom ≫ ((V x z).ι ⁻¹ᵁ V x y).ι ≫
        (V x z).ι = O.ι ≫ (V x y).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have σy : ((Y y).restrictRestrictComm (V y x)
      (V y z)).hom ≫ ((V y z).ι ⁻¹ᵁ V y x).ι ≫
        (V y z).ι =
      ((V y x).ι ⁻¹ᵁ V y z).ι ≫ (V y x).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have R1 : ((p x ∣_ V x y) ∣_ O) ≫ ((Y x).restrictRestrictComm (V x y)
      (V x z)).hom ≫ ((V x z).ι ⁻¹ᵁ V x y).ι =
      lam₁ ≫ (p x ∣_ V x z) := by
    rw [← cancel_mono (V x z).ι]
    simp only [Category.assoc]
    have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hQ; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hlam₁; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); rw [σx, hra1, morphismRestrict_ι (p x) (V x y),
      morphismRestrict_ι (p x) (V x z), hra2]
  have R3 : lam₁ ≫ (eX x z).hom ≫ (p z ⁻¹ᵁ V z x).ι = kap := by
    rw [← cancel_mono (W z).ι]
    simp only [Category.assoc]
    have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hlam₁; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra3); rw [heX, hra3, hkap]
  have R : ((p x ∣_ V x y) ∣_ O) ≫ ((Y x).restrictRestrictComm (V x y)
      (V x z)).hom ≫ ((V x z).ι ⁻¹ᵁ V x y).ι ≫
        (φ x z).hom ≫ (V z x).ι = kap ≫ p z := by
    have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ R1; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra4); have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (hφ x z); (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra5); have hra6 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ R3; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra6); rw [hra4, hra5,
      morphismRestrict_ι (p z) (V z x), hra6]
  have L1 : ((p x ∣_ V x y) ∣_ O) ≫
      (φ x y).hom.resLE ((V y x).ι ⁻¹ᵁ (V y z)) O
        (hinter x y z) ≫
      ((Y y).restrictRestrictComm (V y x)
          (V y z)).hom ≫ ((V y z).ι ⁻¹ᵁ V y x).ι =
      lam₂ ≫ (p y ∣_ V y z) := by
    rw [← cancel_mono (V y z).ι]
    simp only [Category.assoc]
    have hra7 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hQ; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra7); have hra8 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (hφ x y); (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra8); have hra9 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hlam₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra9); rw [σy, Scheme.Hom.resLE_comp_ι_assoc, hra7, hra8,
      morphismRestrict_ι (p y) (V y x),
      morphismRestrict_ι (p y) (V y z), hra9]
  have L3 : lam₂ ≫ (eX y z).hom ≫ (p z ⁻¹ᵁ V z y).ι = kap := by
    rw [← cancel_mono (W z).ι]
    simp only [Category.assoc]
    have hra10 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hlam₂; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra10); rw [heX, hra10, heX, hkap]
  have L : ((p x ∣_ V x y) ∣_ O) ≫
      (φ x y).hom.resLE ((V y x).ι ⁻¹ᵁ (V y z)) O
        (hinter x y z) ≫
      ((Y y).restrictRestrictComm (V y x)
          (V y z)).hom ≫ ((V y z).ι ⁻¹ᵁ V y x).ι ≫
        (φ y z).hom ≫ (V z y).ι = kap ≫ p z := by
    have hra11 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ L1; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra11); have hra12 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (hφ y z); (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra12); have hra13 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ L3; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra13); rw [hra11, hra12,
      morphismRestrict_ι (p z) (V z y), hra13]
  rw [L, R]

end QuotGlue
end Scheme
end AlgebraicGeometry

end Src_DotTwoNeronPort102

section Src_DotTwoNeronPort110

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace HenselianLocalRing_exists_algHom_lift_of_etale

universe u v

open Polynomial IsLocalRing

namespace W2Port

section StandardEtalePairSections

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

theorem standardEtalePair_residueSection_exists
    (P : StandardEtalePair R) (φ : P.Ring →ₐ[R] ResidueField R) :
    ∃ ret : P.Ring →ₐ[R] R,
      ∀ s : P.Ring, algebraMap R (ResidueField R) (ret s) = φ s := by
  have aeval_eq : ∀ (r : R) (p : R[X]), aeval r p = p.eval r :=
    fun r p => congrFun (coe_aeval_eq_eval r) p
  have hx₀ : P.HasMap (φ P.X) := StandardEtalePair.hasMap_X.map φ
  obtain ⟨a₀, ha₀⟩ := residue_surjective (R := R) (φ P.X)
  have ha₀' : algebraMap R (ResidueField R) a₀ = φ P.X := by
    rw [ResidueField.algebraMap_eq]; exact ha₀
  have hresAt : ∀ b : R, algebraMap R (ResidueField R) b = φ P.X →
      ∀ p : R[X], algebraMap R (ResidueField R) (p.eval b) = aeval (φ P.X) p := by
    intro b hb p
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, hb]
  have unitOfRes : ∀ b : R, IsUnit (algebraMap R (ResidueField R) b) → IsUnit b := by
    intro b hb
    rw [← notMem_maximalIdeal]
    intro hbm
    exact hb.ne_zero (by
      rw [ResidueField.algebraMap_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hbm)
  have hmem : P.f.eval a₀ ∈ maximalIdeal R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change algebraMap R (ResidueField R) (P.f.eval a₀) = 0
    rw [hresAt a₀ ha₀']; exact hx₀.1
  have hud : IsUnit ((derivative P.f).eval a₀) :=
    unitOfRes _ (hresAt a₀ ha₀' _ ▸ hx₀.isUnit_derivative_f)
  obtain ⟨a, haroot, hadiff⟩ := HenselianLocalRing.is_henselian P.f P.monic_f a₀ hmem hud
  have hares : algebraMap R (ResidueField R) a = φ P.X := by
    rw [ResidueField.algebraMap_eq, ← ha₀]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem a a₀).mpr hadiff
  have hmap : P.HasMap a := ⟨aeval_eq a P.f ▸ haroot,
    aeval_eq a _ ▸ unitOfRes _ (hresAt a hares _ ▸ hx₀.2)⟩
  refine ⟨P.lift a hmap, fun s => ?_⟩
  have hcomp : (Algebra.ofId R (ResidueField R)).comp (P.lift a hmap) = φ :=
    StandardEtalePair.hom_ext (by
      rw [AlgHom.comp_apply, StandardEtalePair.lift_X, Algebra.ofId_apply]; exact hares)
  have hs := AlgHom.congr_fun hcomp s
  rw [AlgHom.comp_apply, Algebra.ofId_apply] at hs; exact hs

end StandardEtalePairSections

section IsStandardEtaleSections

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

theorem isStandardEtale_residueSection_exists
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.IsStandardEtale R S]
    (φ : S →ₐ[R] ResidueField R) :
    ∃ ret : S →ₐ[R] R, ∀ s : S, algebraMap R (ResidueField R) (ret s) = φ s := by
  obtain ⟨Pres⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := S)
  obtain ⟨ret, hret⟩ :=
    standardEtalePair_residueSection_exists Pres.P (φ.comp Pres.equivRing.symm.toAlgHom)
  refine ⟨ret.comp Pres.equivRing.toAlgHom, fun s => ?_⟩
  have := hret (Pres.equivRing s)
  simpa using this

end IsStandardEtaleSections

section Gluing

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

theorem etale_residueSection_exists_of_henselianLocalRing
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (φ : S →ₐ[R] ResidueField R) :
    ∃ ret : S →ₐ[R] R, ∀ s : S, algebraMap R (ResidueField R) (ret s) = φ s := by
  have : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime φ.toRingHom
  have : Algebra.IsEtaleAt R (RingHom.ker φ.toRingHom) := inferInstance
  obtain ⟨g, hg, hSE⟩ :=
    Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (S := S) (RingHom.ker φ.toRingHom)
  let := hSE
  have hu : IsUnit (φ.toRingHom g) :=
    isUnit_iff_ne_zero.mpr fun h0 => hg (RingHom.mem_ker.mpr h0)
  have hlift : ∀ s : S,
      IsLocalization.Away.lift (S := Localization.Away g) g hu
        (algebraMap S (Localization.Away g) s) = φ.toRingHom s :=
    fun s => IsLocalization.Away.lift_eq (S := Localization.Away g) g hu s
  let ψ : Localization.Away g →ₐ[R] ResidueField R :=
    { toRingHom := IsLocalization.Away.lift (S := Localization.Away g) g hu
      commutes' := fun r => by
        change IsLocalization.Away.lift (S := Localization.Away g) g hu
            (algebraMap R (Localization.Away g) r) = algebraMap R (ResidueField R) r
        rw [IsScalarTower.algebraMap_apply R S (Localization.Away g), hlift (algebraMap R S r)]
        exact φ.commutes r }
  obtain ⟨ret, hret⟩ := isStandardEtale_residueSection_exists (Localization.Away g) ψ
  refine ⟨ret.comp (IsScalarTower.toAlgHom R S (Localization.Away g)), fun s => ?_⟩
  rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    hret (algebraMap S (Localization.Away g) s)]
  exact hlift s

end Gluing

end W2Port

end HenselianLocalRing_exists_algHom_lift_of_etale
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HenselianLocalRing_exists_algHom_lift_of_etale
universe u v
open Polynomial IsLocalRing
theorem HenselianLocalRing.exists_algHom_lift_of_etale
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (φ : S →ₐ[R] IsLocalRing.ResidueField R) :
    ∃ ψ : S →ₐ[R] R, ∀ s : S, algebraMap R (IsLocalRing.ResidueField R) (ψ s) = φ s :=
  W2Port.etale_residueSection_exists_of_henselianLocalRing S φ
end
end ProofImplementation

end Src_DotTwoNeronPort110

section Src_DotTwoNeronPort153

section LocallyFreeOfRank

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

structure IsLocallyFreeOfRank (n : ℕ) (M : X.Modules) : Prop where

  exists_trivialization : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Modules.pullback U.ι).obj M ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n)))

end AlgebraicGeometry.Scheme.Modules

end LocallyFreeOfRank

section IsLocallyFreeOfRank_of_iso

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_of_iso

universe u
open CategoryTheory AlgebraicGeometry

end Scheme_Modules_IsLocallyFreeOfRank_of_iso
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_of_iso
universe u
open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.of_iso {X : Scheme.{u}} {n :
  ℕ} {M N : X.Modules} (e : M ≅ N) (h : Scheme.Modules.IsLocallyFreeOfRank n M) :
    Scheme.Modules.IsLocallyFreeOfRank n N := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hx, ⟨i⟩⟩ := h.exists_trivialization x
  exact ⟨U, hx, ⟨((Scheme.Modules.pullback U.ι).mapIso e).symm ≪≫ i⟩⟩
end
end ProofImplementation

end IsLocallyFreeOfRank_of_iso

section IsLocallyFreeOfRank_pullback

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_pullback

universe u

open CategoryTheory
open AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace Modules
open Modules

scoped instance opensMap_final_of_hom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (TopologicalSpace.Opens.map f.base).Final :=
  CategoryTheory.final_of_representablyFlat _

noncomputable def pullbackFreeIso {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Type u) :
    (Modules.pullback f).obj (SheafOfModules.free.{u} I) ≅ SheafOfModules.free.{u} I :=
  let : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I

namespace IsLocallyFreeOfRank
open IsLocallyFreeOfRank
end IsLocallyFreeOfRank
open scoped IsLocallyFreeOfRank in
theorem IsLocallyFreeOfRank.pullback' {X Y : Scheme.{u}} (ψ : X ⟶ Y) {n : ℕ} {E : Y.Modules}
    (hE : IsLocallyFreeOfRank n E) :
    IsLocallyFreeOfRank n ((Modules.pullback ψ).obj E) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, ⟨eU⟩⟩ := hE.exists_trivialization (ψ.base x)
  refine ⟨ψ ⁻¹ᵁ U, hU, ⟨?_⟩⟩
  have hfact : (ψ ⁻¹ᵁ U).ι ≫ ψ = (ψ ∣_ U) ≫ U.ι := (morphismRestrict_ι ψ U).symm
  exact (Modules.pullbackComp _ _).app E ≪≫ (Modules.pullbackCongr hfact).app E ≪≫
    ((Modules.pullbackComp _ _).app E).symm ≪≫ (Modules.pullback (ψ ∣_ U)).mapIso eU ≪≫
    pullbackFreeIso (ψ ∣_ U) (ULift.{u} (Fin n))

end AlgebraicGeometry.Scheme.Modules

end Scheme_Modules_IsLocallyFreeOfRank_pullback
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_pullback
universe u
open CategoryTheory
open AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.pullback
    {X Y : Scheme.{u}} (ψ : X ⟶ Y) {n : ℕ} {E : Y.Modules}
    (hE : Scheme.Modules.IsLocallyFreeOfRank n E) :
    Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pullback ψ).obj E) :=
  AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.pullback' ψ hE
end
end ProofImplementation

end IsLocallyFreeOfRank_pullback

section IsLocallyFreeOfRank_of_forall_exists_opens

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_IsLocallyFreeOfRank_of_forall_exists_opens

universe u
open CategoryTheory
open AlgebraicGeometry
open Opposite
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsLocallyFreeOfRank_pullback.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace Modules

end AlgebraicGeometry.Scheme.Modules

end Scheme_Modules_IsLocallyFreeOfRank_of_forall_exists_opens
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_of_forall_exists_opens
universe u
open CategoryTheory
open AlgebraicGeometry
open Opposite
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsLocallyFreeOfRank_pullback.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry AlgebraicGeometry in
theorem AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.of_forall_exists_opens {X :
  Scheme.{u}} {n : ℕ} {M : X.Modules}
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pullback U.ι).obj M)) :
    Scheme.Modules.IsLocallyFreeOfRank n M := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hxU, hU⟩ := h x
  obtain ⟨V, hxV, ⟨e⟩⟩ := hU.exists_trivialization ⟨x, hxU⟩
  refine ⟨U.ι ''ᵁ V, ⟨⟨x, hxU⟩, hxV, rfl⟩, ⟨?_⟩⟩
  let i := U.ι.isoImage V
  have hi : i.inv ≫ V.ι ≫ U.ι = (U.ι ''ᵁ V).ι := U.ι.isoImage_inv_ι V
  exact (pullbackCongr hi.symm).app M ≪≫
    ((pullbackComp i.inv (V.ι ≫ U.ι)).symm.app M) ≪≫
    (Scheme.Modules.pullback i.inv).mapIso
      (((pullbackComp V.ι U.ι).symm.app M) ≪≫ (Scheme.Modules.pullback V.ι).mapIso (Iso.refl _) ≪≫
          e) ≪≫
    pullbackFreeIso i.inv _
end
end ProofImplementation

end IsLocallyFreeOfRank_of_forall_exists_opens

end Src_DotTwoNeronPort153

section Src_DotTwoNeronPort237

noncomputable section

universe u

namespace DoubleComplex

structure Bounded (R : Type u) [CommRing R] where

  C : ℕ → ℕ → Type u

  [abGrp : ∀ p q, AddCommGroup (C p q)]

  [modR : ∀ p q, Module R (C p q)]

  dH : ∀ p q, C p q →ₗ[R] C (p + 1) q

  dV : ∀ p q, C p q →ₗ[R] C p (q + 1)

  dH_sq : ∀ p q, dH (p + 1) q ∘ₗ dH p q = 0

  dV_sq : ∀ p q, dV p (q + 1) ∘ₗ dV p q = 0

  dHV_comm : ∀ p q, dV (p + 1) q ∘ₗ dH p q = dH p (q + 1) ∘ₗ dV p q

  N : ℕ

  hBound : ∀ p q, N ≤ p ∨ N ≤ q → Subsingleton (C p q)

instance Bounded.abGrp_inst {R : Type u} [CommRing R] (B : Bounded R) (p q : ℕ) :
    AddCommGroup (B.C p q) := B.abGrp p q

instance Bounded.modR_inst {R : Type u} [CommRing R] (B : Bounded R) (p q : ℕ) :
    Module R (B.C p q) := B.modR p q

section Tot

variable {R : Type u} [CommRing R] (D : Bounded R)

abbrev Diag (n : ℕ) : Type := {pq : ℕ × ℕ // pq.1 + pq.2 = n}

abbrev Tot (n : ℕ) : Type u :=
  ∀ i : Diag n, D.C i.1.1 i.1.2

def dTotH {n : ℕ} (i : Diag (n + 1)) :
    Tot D n →ₗ[R] D.C i.1.1 i.1.2 :=
  match i with
  | ⟨(0, _), _⟩ => 0
  | ⟨(p' + 1, q), h⟩ => (D.dH p' q).comp
      (LinearMap.proj (R := R)
        (φ := fun j : Diag n => D.C j.1.1 j.1.2) ⟨(p', q), by omega⟩)

def dTotV {n : ℕ} (i : Diag (n + 1)) :
    Tot D n →ₗ[R] D.C i.1.1 i.1.2 :=
  match i with
  | ⟨(_, 0), _⟩ => 0
  | ⟨(p, q' + 1), h⟩ => (D.dV p q').comp
      (LinearMap.proj (R := R)
        (φ := fun j : Diag n => D.C j.1.1 j.1.2) ⟨(p, q'), by omega⟩)

def dTot (n : ℕ) :
    Tot D n →ₗ[R] Tot D (n + 1) :=
  LinearMap.pi fun i =>
    dTotH D i + ((-1 : ℤ) ^ i.1.1) • dTotV D i

def HTotB : (n : ℕ) → Submodule R (LinearMap.ker (dTot D n))
  | 0 => ⊥
  | n' + 1 => (LinearMap.range (dTot D n')).comap
      (LinearMap.ker (dTot D (n' + 1))).subtype

abbrev HTot (n : ℕ) : Type u :=
  LinearMap.ker (dTot D n) ⧸ HTotB D n

end Tot

section DTotGeneric

variable {R : Type u} [CommRing R] {D : Bounded R}

theorem dTot_apply_zero_succ {n q' : ℕ} (h : 0 + (q' + 1) = n + 1)
    (c : Tot D n) :
    dTot D n c ⟨(0, q' + 1), h⟩ = D.dV 0 q' (c ⟨(0, q'), by omega⟩) := by
  simp only [dTot, LinearMap.pi_apply,
    dTotH, dTotV,
    LinearMap.comp_apply, LinearMap.proj_apply, pow_zero, one_smul, zero_add]

theorem dTot_apply_succ_zero {n p' : ℕ} (h : p' + 1 + 0 = n + 1)
    (c : Tot D n) :
    dTot D n c ⟨(p' + 1, 0), h⟩ = D.dH p' 0 (c ⟨(p', 0), by omega⟩) := by
  simp only [dTot, LinearMap.pi_apply,
    dTotH, dTotV,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_zero, add_zero]

theorem dTot_apply_succ_succ {n p' q' : ℕ} (h : p' + 1 + (q' + 1) = n + 1)
    (c : Tot D n) :
    dTot D n c ⟨(p' + 1, q' + 1), h⟩
      = D.dH p' (q' + 1) (c ⟨(p', q' + 1), by omega⟩)
        + ((-1 : ℤ) ^ (p' + 1)) • D.dV (p' + 1) q' (c ⟨(p' + 1, q'), by omega⟩) := by
  rfl

theorem dTot_comp_dTot (D : Bounded R) (n : ℕ) :
    dTot D (n + 1) ∘ₗ dTot D n = 0 := by
  refine LinearMap.ext fun c => funext fun ⟨⟨pp, q⟩, h⟩ => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  match pp, q, h with
  | 0, 0, h => omega
  | 0, q' + 1, h =>
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
    rw [dTot_apply_zero_succ, dTot_apply_zero_succ,
      ← LinearMap.comp_apply, D.dV_sq, LinearMap.zero_apply]
  | p' + 1, 0, h =>
    obtain ⟨p'', rfl⟩ : ∃ p'', p' = p'' + 1 := ⟨p' - 1, by omega⟩
    rw [dTot_apply_succ_zero, dTot_apply_succ_zero,
      ← LinearMap.comp_apply, D.dH_sq, LinearMap.zero_apply]
  | p' + 1, q' + 1, h =>
    rw [dTot_apply_succ_succ]
    have hH : D.dH p' (q' + 1) (dTot D n c ⟨(p', q' + 1), by omega⟩)
        = ((-1 : ℤ) ^ p') • D.dH p' (q' + 1) (D.dV p' q' (c ⟨(p', q'), by omega⟩)) := by
      rcases p' with _ | p''
      · rw [dTot_apply_zero_succ, pow_zero, one_smul]
      · rw [dTot_apply_succ_succ, map_add, map_zsmul,
          ← LinearMap.comp_apply, D.dH_sq, LinearMap.zero_apply, zero_add]
    have hV : D.dV (p' + 1) q' (dTot D n c ⟨(p' + 1, q'), by omega⟩)
        = D.dV (p' + 1) q' (D.dH p' q' (c ⟨(p', q'), by omega⟩)) := by
      rcases q' with _ | q''
      · rw [dTot_apply_succ_zero]
      · rw [dTot_apply_succ_succ, map_add, map_zsmul,
          show D.dV (p' + 1) (q'' + 1) (D.dV (p' + 1) q'' (c ⟨(p' + 1, q''), by omega⟩)) = 0 from
            LinearMap.congr_fun (D.dV_sq (p' + 1) q'') _, smul_zero, add_zero]
    rw [hH, hV,
      show D.dV (p' + 1) q' (D.dH p' q' (c ⟨(p', q'), by omega⟩))
        = D.dH p' (q' + 1) (D.dV p' q' (c ⟨(p', q'), by omega⟩)) from
        LinearMap.congr_fun (D.dHV_comm p' q') _,
      ← add_smul, show ((-1:ℤ)^p' + (-1)^(p'+1)) = 0 from by ring, zero_smul]

end DTotGeneric

section E2

variable {R : Type u} [CommRing R] (D : Bounded R)

def colB (p : ℕ) : (q : ℕ) → Submodule R (LinearMap.ker (D.dV p q))
  | 0 => ⊥
  | q' + 1 => (LinearMap.range (D.dV p q')).comap (LinearMap.ker (D.dV p (q' + 1))).subtype

abbrev colH (p q : ℕ) : Type u :=
  LinearMap.ker (D.dV p q) ⧸ colB D p q

def colHdH (p q : ℕ) :
    colH D p q →ₗ[R] colH D (p + 1) q :=
  Submodule.mapQ _ _
    ((D.dH p q).restrict fun x hx => LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, D.dHV_comm, LinearMap.comp_apply,
        LinearMap.mem_ker.mp hx, map_zero])
    (by
      rcases q with _ | q'
      · simp only [colB]; exact bot_le
      · rintro x ⟨y, hy⟩
        exact ⟨D.dH p q' y, by
          change D.dV (p + 1) q' (D.dH p q' y) = D.dH p (q' + 1) x.1
          rw [← LinearMap.comp_apply, D.dHV_comm, LinearMap.comp_apply, hy]; rfl⟩)

def E₂IB :
    (p q : ℕ) → Submodule R (LinearMap.ker (colHdH D p q))
  | 0, _ => ⊥
  | p' + 1, q => (LinearMap.range (colHdH D p' q)).comap
      (LinearMap.ker (colHdH D (p' + 1) q)).subtype

abbrev E₂I (p q : ℕ) : Type u :=
  LinearMap.ker (colHdH D p q) ⧸ E₂IB D p q

def transpose : Bounded R where
  C a b := D.C b a
  dH a b := D.dV b a
  dV a b := D.dH b a
  dH_sq a b := D.dV_sq b a
  dV_sq a b := D.dH_sq b a
  dHV_comm a b := (D.dHV_comm b a).symm
  N := D.N
  hBound a b h := D.hBound b a h.symm

abbrev E₂II (p q : ℕ) : Type u :=
  E₂I (transpose D) q p

instance (p q : ℕ) : AddCommGroup (E₂I D p q) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))
instance (p q : ℕ) : Module R (E₂I D p q) :=
  inferInstanceAs (Module R (_ ⧸ _))
instance (p q : ℕ) : AddCommGroup (E₂II D p q) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))
instance (p q : ℕ) : Module R (E₂II D p q) :=
  inferInstanceAs (Module R (_ ⧸ _))

end E2

structure SubQuot (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] where

  Z : Submodule R M

  B : Submodule R M

  hBZ : B ≤ Z

abbrev SubQuot.carrier {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (s : SubQuot R M) : Type u := s.Z ⧸ s.B.comap s.Z.subtype

structure Convergence (R : Type u) [CommRing R]
    (E₂ : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (E₂ p q)] [∀ p q, Module R (E₂ p q)]
    (H : ℕ → Type u) [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)] (N : ℕ) where

  Einf : ∀ p q, SubQuot R (E₂ p q)

  hZ0 : ∀ p, (Einf p 0).Z = ⊤

  Bfilt : ∀ p, Fin (N + 1) → Submodule R (E₂ p 0)

  Bfilt_mono : ∀ p, Monotone (Bfilt p)

  Bfilt_bot : ∀ p, Bfilt p 0 = ⊥

  Bfilt_top : ∀ p, Bfilt p (Fin.last N) = (Einf p 0).B

  Bfilt_gr : ∀ p (i : Fin N), ∃ p' q', 1 ≤ q' ∧ ∃ (s : SubQuot R (E₂ p' q')),
    Nonempty (((Bfilt p i.succ) ⧸ (Bfilt p i.castSucc).comap (Bfilt p i.succ).subtype)
      ≃ₗ[R] s.carrier)

  Hfilt : ∀ n, Fin (N + 2) → Submodule R (H n)

  Hfilt_mono : ∀ n, Monotone (Hfilt n)

  Hfilt_bot : ∀ n, Hfilt n 0 = ⊥

  Hfilt_top : ∀ n, Hfilt n (Fin.last (N + 1)) = ⊤

  Hfilt_gr : ∀ (p : Fin (N + 1)),
    Nonempty (((Hfilt (↑p) p.succ) ⧸ (Hfilt (↑p) p.castSucc).comap (Hfilt (↑p) p.succ).subtype)
      ≃ₗ[R] (Einf p 0).carrier)

def BoundedSpectralSequence : Prop :=
  ∀ (R : Type u) [CommRing R] (D : Bounded R),
    Nonempty (Convergence R (E₂I D) (HTot D) D.N)

end DoubleComplex

end

end Src_DotTwoNeronPort237

section Src_DotTwoQuadraticCoefficientDraft

open scoped BigOperators

namespace DotTwoQuadraticCoefficient

variable {S W : Type*} [AddCommGroup S] [AddCommGroup W] [Module ℚ W]

def centralPolar (D : S → W) (x y : S) : W :=
  D (x + y) - D (x - y)

def quarterPolar (D : S → W) (x y : S) : W :=
  (1 / 4 : ℚ) • centralPolar D x y

def Parallelogram (D : S → W) : Prop :=
  ∀ x y, D (x + y) + D (x - y) = D x + D x + (D y + D y)

theorem centralPolar_neg_right (D : S → W) (x y : S) :
    centralPolar D x (-y) = -centralPolar D x y := by
  rw [centralPolar, centralPolar, show x + -y = x - y from (sub_eq_add_neg x y).symm,
    sub_neg_eq_add, neg_sub]

theorem centralPolar_comm (D : S → W) (he : ∀ x, D (-x) = D x) (x y : S) :
    centralPolar D x y = centralPolar D y x := by
  unfold centralPolar
  rw [add_comm x y, show y - x = -(x - y) by abel, he]

private theorem centralPolar_jensen (D : S → W) (hp : Parallelogram D)
    (x y z : S) :
    centralPolar D x (y + z) + centralPolar D x (y - z) =
      centralPolar D x y + centralPolar D x y := by
  unfold centralPolar
  rw [show x + (y + z) = (x + y) + z by abel,
    show x - (y + z) = (x - y) - z by abel,
    show x + (y - z) = (x + y) - z by abel,
    show x - (y - z) = (x - y) + z by abel]
  calc
    _ = (D ((x + y) + z) + D ((x + y) - z)) -
        (D ((x - y) + z) + D ((x - y) - z)) := by abel
    _ = _ := by rw [hp (x + y) z, hp (x - y) z]; abel

theorem centralPolar_add_right (D : S → W) (hp : Parallelogram D)
    (x y z : S) :
    centralPolar D x (y + z) = centralPolar D x y + centralPolar D x z := by
  have h1 := centralPolar_jensen D hp x y z
  have h2 := centralPolar_jensen D hp x z y
  rw [add_comm z y, show z - y = -(y - z) by abel, centralPolar_neg_right] at h2
  have hsum :
      centralPolar D x (y + z) + centralPolar D x (y + z) =
        (centralPolar D x y + centralPolar D x z) +
          (centralPolar D x y + centralPolar D x z) := by
    calc
      _ = (centralPolar D x (y + z) + centralPolar D x (y - z)) +
          (centralPolar D x (y + z) + -centralPolar D x (y - z)) := by abel
      _ = _ := by rw [h1, h2]; abel
  apply smul_right_injective W (show (2 : ℚ) ≠ 0 by norm_num)
  simpa only [two_smul] using hsum

theorem centralPolar_add_left (D : S → W) (he : ∀ x, D (-x) = D x)
    (hp : Parallelogram D) (x y z : S) :
    centralPolar D (x + y) z = centralPolar D x z + centralPolar D y z := by
  calc
    _ = centralPolar D z (x + y) := centralPolar_comm D he (x + y) z
    _ = centralPolar D z x + centralPolar D z y := centralPolar_add_right D hp z x y
    _ = _ := by rw [centralPolar_comm D he z x, centralPolar_comm D he z y]

theorem quarterPolar_self (D : S → W) (h0 : D 0 = 0) (hp : Parallelogram D) (x : S) :
    quarterPolar D x x = D x := by
  have hh := hp x x
  rw [sub_self, h0, add_zero] at hh
  have hfour : D x + D x + (D x + D x) = (4 : ℚ) • D x := by
    calc
      _ = (2 : ℚ) • ((2 : ℚ) • D x) := by simp only [two_smul]
      _ = _ := by norm_num [smul_smul]
  unfold quarterPolar centralPolar
  rw [sub_self, h0, sub_zero, hh, hfour]
  norm_num [smul_smul]

private def quarterPolarRight (D : S → W) (hp : Parallelogram D) (x : S) : S →+ W where
  toFun y := quarterPolar D x y
  map_zero' := by simp [quarterPolar, centralPolar]
  map_add' y z := by simp only [quarterPolar, centralPolar_add_right D hp, smul_add]

private def quarterPolarLeft (D : S → W) (he : ∀ x, D (-x) = D x)
    (hp : Parallelogram D) (y : S) : S →+ W where
  toFun x := quarterPolar D x y
  map_zero' := by rw [quarterPolar, centralPolar_comm D he]; simp [centralPolar]
  map_add' x z := by simp only [quarterPolar, centralPolar_add_left D he hp, smul_add]

theorem quadratic_sum_zsmul {ι : Type*} [Fintype ι]
    (D : S → W) (h0 : D 0 = 0) (he : ∀ x, D (-x) = D x) (hp : Parallelogram D)
    (s : ι → S) (c : ι → ℤ) :
    D (∑ i, c i • s i) =
      ∑ ij : ι × ι, ((c ij.1 : ℚ) * (c ij.2 : ℚ)) • quarterPolar D (s ij.1) (s ij.2) := by
  classical
  have hL (y : S) :
      quarterPolar D (∑ i, c i • s i) y = ∑ i, (c i : ℚ) • quarterPolar D (s i) y := by
    let F := quarterPolarLeft D he hp y
    change F (∑ i, c i • s i) = ∑ i, (c i : ℚ) • F (s i)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_zsmul, Int.cast_smul_eq_zsmul ℚ]
  have hR (x : S) :
      quarterPolar D x (∑ j, c j • s j) = ∑ j, (c j : ℚ) • quarterPolar D x (s j) := by
    let F := quarterPolarRight D hp x
    change F (∑ j, c j • s j) = ∑ j, (c j : ℚ) • F (s j)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_zsmul, Int.cast_smul_eq_zsmul ℚ]
  calc
    _ = quarterPolar D (∑ i, c i • s i) (∑ i, c i • s i) :=
      (quarterPolar_self D h0 hp _).symm
    _ = ∑ i, (c i : ℚ) • quarterPolar D (s i) (∑ j, c j • s j) := hL _
    _ = _ := by simp only [hR, Finset.smul_sum, smul_smul, Fintype.sum_prod_type]

noncomputable def diagonalPolynomial {ι : Type*} [Fintype ι] {g : ℕ}
    (D : S → W) (T : (Fin g → W) →ₘₗ[ℚ] ℚ) (e : S) (s : ι → S) :
    MvPolynomial ι ℚ := by
  classical
  exact
    (∑ r : Fin g → ι × ι,
      MvPolynomial.C (T (fun k => quarterPolar D (s (r k).1) (s (r k).2))) *
        ∏ k, (MvPolynomial.X (r k).1 * MvPolynomial.X (r k).2)) *
          MvPolynomial.C ((T (fun _ => D e))⁻¹)

theorem eval_diagonalPolynomial {ι : Type*} [Fintype ι] {g : ℕ}
    (D : S → W) (T : (Fin g → W) →ₘₗ[ℚ] ℚ) (e : S)
    (h0 : D 0 = 0) (he : ∀ x, D (-x) = D x) (hp : Parallelogram D)
    (s : ι → S) (c : ι → ℤ) :
    MvPolynomial.eval (fun i => (c i : ℚ)) (diagonalPolynomial D T e s) =
      T (fun _ => D (∑ i, c i • s i)) / T (fun _ => D e) := by
  classical
  unfold diagonalPolynomial
  rw [map_mul, MvPolynomial.eval_C, map_sum, div_eq_mul_inv, quadratic_sum_zsmul D h0 he hp s c]
  rw [T.map_sum (fun _ (ij : ι × ι) =>
    ((c ij.1 : ℚ) * (c ij.2 : ℚ)) • quarterPolar D (s ij.1) (s ij.2))]
  congr 1
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [map_mul, MvPolynomial.eval_C, map_prod, T.map_smul_univ]
  simp only [map_mul, MvPolynomial.eval_X, RingHom.id_apply, smul_eq_mul, mul_comm]

end DotTwoQuadraticCoefficient

end Src_DotTwoQuadraticCoefficientDraft

section Src_DotTwoQuotientInertiaPort09

noncomputable section

namespace SchemeTheory

universe u v w

def subalgebraCommAlgCat {A : Type u} {R : Type v}
    [CommRing A] [CommRing R] [Algebra A R]
    (S : Subalgebra A R) : CommAlgCat.{v} A :=
  CommAlgCat.of A S

def subalgebraBaseMap {A : Type u} {R : Type v}
    [CommRing A] [CommRing R] [Algebra A R]
    (S : Subalgebra A R) : A →+* subalgebraCommAlgCat S :=
  algebraMap A S

theorem subalgebraBaseMap_eq_algebraMap {A : Type u} {R : Type v}
    [CommRing A] [CommRing R] [Algebra A R]
    (S : Subalgebra A R) :
    subalgebraBaseMap S = algebraMap A (subalgebraCommAlgCat S) := rfl

def subalgebraRingMap {A : Type u} {R : Type v}
    [CommRing A] [CommRing R] [Algebra A R]
    (S : Subalgebra A R) : subalgebraCommAlgCat S →+* R :=
  SubsemiringClass.subtype S

theorem subalgebraRingMap_injective {A : Type u} {R : Type v}
    [CommRing A] [CommRing R] [Algebra A R]
    (S : Subalgebra A R) : Function.Injective (subalgebraRingMap S).toFun :=
  Subtype.val_injective

theorem subalgebraRingMap_comp_base {A : Type u} {R : Type v}
    [CommRing A] [CommRing R] [Algebra A R]
    (S : Subalgebra A R) :
    (subalgebraRingMap S).comp (subalgebraBaseMap S) = algebraMap A R :=
  S.val.comp_algebraMap

section Preimage

variable {A : Type u} {R : Type v} {C : Type w}
    [CommRing A] [CommRing R] [CommRing C] [Algebra A R] [Algebra A C]

def subalgebraPreimageCommAlgCat (f : R →ₐ[A] C) (T : Subalgebra A C) :
    CommAlgCat.{v} A :=
  subalgebraCommAlgCat (T.comap f)

def subalgebraPreimageRingMap (f : R →ₐ[A] C) (T : Subalgebra A C) :
    subalgebraPreimageCommAlgCat f T →+* subalgebraCommAlgCat T :=
  f.toRingHom.restrict (T.comap f) T (fun _ hx => hx)

def subalgebraPreimageBaseMap (f : R →ₐ[A] C) (T : Subalgebra A C) :
    A →+* subalgebraPreimageCommAlgCat f T :=
  subalgebraBaseMap (T.comap f)

theorem subalgebraPreimageBaseMap_eq_algebraMap
    (f : R →ₐ[A] C) (T : Subalgebra A C) :
    subalgebraPreimageBaseMap f T =
      algebraMap A (subalgebraPreimageCommAlgCat f T) :=
  subalgebraBaseMap_eq_algebraMap (T.comap f)

theorem subalgebraPreimageRingMap_comp_coefficient
    (f : R →ₐ[A] C) (T : Subalgebra A C) :
    (subalgebraRingMap T).comp (subalgebraPreimageRingMap f T) =
      f.toRingHom.comp (subalgebraRingMap (T.comap f)) :=
  RingHom.comp_restrict f.toRingHom (T.comap f) T (fun _ hx => hx)

theorem subalgebraPreimageRingMap_comp_base
    (f : R →ₐ[A] C) (T : Subalgebra A C) :
    (subalgebraPreimageRingMap f T).comp (subalgebraPreimageBaseMap f T) =
      subalgebraBaseMap T := by
  apply (RingHom.cancel_left (g := subalgebraRingMap T)
    (subalgebraRingMap_injective T)).mp
  calc
    (subalgebraRingMap T).comp
        ((subalgebraPreimageRingMap f T).comp (subalgebraPreimageBaseMap f T)) =
        ((subalgebraRingMap T).comp (subalgebraPreimageRingMap f T)).comp
          (subalgebraPreimageBaseMap f T) :=
      (RingHom.comp_assoc (subalgebraPreimageBaseMap f T)
        (subalgebraPreimageRingMap f T) (subalgebraRingMap T)).symm
    _ = (f.toRingHom.comp (subalgebraRingMap (T.comap f))).comp
          (subalgebraPreimageBaseMap f T) :=
      congrArg (fun h : subalgebraPreimageCommAlgCat f T →+* C =>
        h.comp (subalgebraPreimageBaseMap f T))
        (subalgebraPreimageRingMap_comp_coefficient f T)
    _ = f.toRingHom.comp
          ((subalgebraRingMap (T.comap f)).comp (subalgebraPreimageBaseMap f T)) :=
      RingHom.comp_assoc (subalgebraPreimageBaseMap f T)
        (subalgebraRingMap (T.comap f)) f.toRingHom
    _ = f.toRingHom.comp (algebraMap A R) :=
      congrArg (fun h : A →+* R => f.toRingHom.comp h)
        (subalgebraRingMap_comp_base (T.comap f))
    _ = algebraMap A C := f.comp_algebraMap
    _ = (subalgebraRingMap T).comp (subalgebraBaseMap T) :=
      (subalgebraRingMap_comp_base T).symm

end Preimage

def normalizationCommAlgCat (A : Type u) (L : Type v)
    [CommRing A] [CommRing L] [Algebra A L] : CommAlgCat.{v} A :=
  CommAlgCat.of A (integralClosure A L)

variable {A : Type u} {L : Type v}
    [CommRing A] [CommRing L] [Algebra A L]

def subalgebraNormalizationCommAlgCat (S : Subalgebra A L) : CommAlgCat.{v} A :=
  CommAlgCat.of A (integralClosure A S)

def subalgebraNormalizationMap (S : Subalgebra A L) :
    subalgebraNormalizationCommAlgCat S →ₐ[A] normalizationCommAlgCat A L :=
  S.val.mapIntegralClosure

def subalgebraNormalizationRingMap (S : Subalgebra A L) :
    subalgebraNormalizationCommAlgCat S →+* normalizationCommAlgCat A L :=
  (subalgebraNormalizationMap S).toRingHom

theorem subalgebraNormalizationRingMap_comp_base (S : Subalgebra A L) :
    (subalgebraNormalizationRingMap S).comp
        (algebraMap A (subalgebraNormalizationCommAlgCat S)) =
      algebraMap A (normalizationCommAlgCat A L) :=
  (subalgebraNormalizationMap S).comp_algebraMap

def normalizationPreimageCommAlgCat (S : Subalgebra A L)
    (T : Subalgebra A (normalizationCommAlgCat A L)) : CommAlgCat.{v} A :=
  subalgebraPreimageCommAlgCat (subalgebraNormalizationMap S) T

def normalizationPreimageRingMap (S : Subalgebra A L)
    (T : Subalgebra A (normalizationCommAlgCat A L)) :
    normalizationPreimageCommAlgCat S T →+* subalgebraCommAlgCat T :=
  subalgebraPreimageRingMap (subalgebraNormalizationMap S) T

def normalizationPreimageBaseMap (S : Subalgebra A L)
    (T : Subalgebra A (normalizationCommAlgCat A L)) :
    A →+* normalizationPreimageCommAlgCat S T :=
  subalgebraPreimageBaseMap (subalgebraNormalizationMap S) T

theorem normalizationPreimageRingMap_comp_base (S : Subalgebra A L)
    (T : Subalgebra A (normalizationCommAlgCat A L)) :
    (normalizationPreimageRingMap S T).comp (normalizationPreimageBaseMap S T) =
      subalgebraBaseMap T :=
  subalgebraPreimageRingMap_comp_base (subalgebraNormalizationMap S) T

theorem normalizationPreimageBaseMap_eq_algebraMap (S : Subalgebra A L)
    (T : Subalgebra A (normalizationCommAlgCat A L)) :
    normalizationPreimageBaseMap S T =
      algebraMap A (normalizationPreimageCommAlgCat S T) :=
  subalgebraPreimageBaseMap_eq_algebraMap (subalgebraNormalizationMap S) T

theorem subalgebraCommAlgCat_isDomain {A : Type u} {R : Type v}
    [CommRing A] [CommRing R] [IsDomain R] [Algebra A R]
    (S : Subalgebra A R) : IsDomain (subalgebraCommAlgCat S) := by
  change IsDomain S
  infer_instance

theorem subalgebraPreimageRingMap_injective
    {A : Type u} {R : Type v} {C : Type w}
    [CommRing A] [CommRing R] [CommRing C] [Algebra A R] [Algebra A C]
    (f : R →ₐ[A] C) (T : Subalgebra A C)
    (hf : Function.Injective f.toRingHom.toFun) :
    Function.Injective (subalgebraPreimageRingMap f T).toFun := by
  intro x y h
  apply subalgebraRingMap_injective (T.comap f)
  apply hf
  have hc := congrArg (subalgebraRingMap T).toFun h
  change ((subalgebraRingMap T).comp (subalgebraPreimageRingMap f T)).toFun x =
    ((subalgebraRingMap T).comp (subalgebraPreimageRingMap f T)).toFun y at hc
  rw [subalgebraPreimageRingMap_comp_coefficient f T] at hc
  exact hc

theorem subalgebraNormalizationRingMap_injective (S : Subalgebra A L) :
    Function.Injective (subalgebraNormalizationRingMap S).toFun := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (subalgebraRingMap (integralClosure A L)).toFun h

theorem normalizationPreimageRingMap_injective (S : Subalgebra A L)
    (T : Subalgebra A (normalizationCommAlgCat A L)) :
    Function.Injective (normalizationPreimageRingMap S T).toFun :=
  subalgebraPreimageRingMap_injective (subalgebraNormalizationMap S) T
    (subalgebraNormalizationRingMap_injective S)

end SchemeTheory

end

end Src_DotTwoQuotientInertiaPort09

section Src_DotTwoTamePort027

open TensorProduct

universe u v w

class Algebra.FiniteEtale (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] : Prop
  extends Algebra.Etale R S, Module.Finite R S

theorem Algebra.finiteEtale_iff (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] :
    Algebra.FiniteEtale R S ↔ Algebra.Etale R S ∧ Module.Finite R S :=
  ⟨fun h => ⟨h.toEtale, h.toFinite⟩, fun h => { toEtale := h.1, toFinite := h.2 }⟩

lemma Algebra.FiniteEtale.of_equiv {R : Type u} {S : Type v} {S' : Type w}
    [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteEtale R S] [CommRing S'] [Algebra R S'] (e : S ≃ₐ[R] S') :
    Algebra.FiniteEtale R S' := by
  have := Algebra.Etale.of_equiv e
  have := Module.Finite.equiv e.toLinearEquiv
  constructor

instance (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsFiniteSplit R S] : Algebra.FiniteEtale R S where

section

variable (P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)

lemma RingHom.OfLocalizationSpan.of_exists_of_isPrime
    (hP : RingHom.OfLocalizationSpan P)
    {R S : Type u}
    [CommRing R] [CommRing S] (f : R →+* S)
    (H : ∀ (p : Ideal R) [p.IsPrime], ∃ r ∉ p, P (Localization.awayMap f r)) :
    P f := by
  have := H
  choose u hu₁ hu₂ using this
  apply hP f (Set.range (fun p : PrimeSpectrum R ↦ u p.asIdeal))
  · rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
    rw [eq_top_iff]
    rintro p -
    simp only [TopologicalSpace.Opens.iSup_mk, TopologicalSpace.Opens.carrier_eq_coe,
      PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
    simp only [TopologicalSpace.Opens.mem_mk, Set.mem_iUnion, Set.mem_compl_iff,
      PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
    use p
    apply hu₁
  · rintro ⟨p, ⟨p, rfl⟩⟩
    apply hu₂

lemma IsUnit.tmul {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R T] [Algebra R S] {s : S} {t : T} (hs : IsUnit s) (ht : IsUnit t) :
    IsUnit (s ⊗ₜ[R] t) := by
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨t, rfl⟩ := ht
  rw [isUnit_iff_exists_inv]
  use s⁻¹.val ⊗ₜ t⁻¹.val
  rw [Algebra.TensorProduct.tmul_mul_tmul, s.mul_inv, t.mul_inv,
    ← Algebra.TensorProduct.one_def]

lemma RingHom.OfLocalizationSpan.of_exists_of_isPrime'
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.OfLocalizationSpan P)
    (hPi : RingHom.RespectsIso P)
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (H : ∀ (p : Ideal R) [p.IsPrime], ∃ r ∉ p,
      P (algebraMap (Localization.Away r) (Localization.Away r ⊗[R] S))) :
    P (algebraMap R S) := by
  apply hP.of_exists_of_isPrime
  intro p hp
  obtain ⟨r, hr, hf⟩ := H p
  refine ⟨r, hr, ?_⟩
  have : IsLocalization.Away ((Algebra.ofId R S) r) (Localization.Away ((algebraMap R S) r)) :=
    inferInstanceAs <| IsLocalization.Away (algebraMap R S r) _
  let u : Localization.Away r →ₐ[R] Localization.Away ((algebraMap R S) r) :=
    Localization.awayMapₐ (Algebra.ofId R S) r
  let v : S →ₐ[R] Localization.Away ((algebraMap R S) r) :=
    IsScalarTower.toAlgHom R S (Localization.Away ((algebraMap R S) r))
  let e₀ : S ⊗[R] Localization.Away r ≃ₐ[R] Localization.Away (algebraMap R S r) :=
    (IsLocalization.Away.tensorEquiv _ r (Localization.Away r)).restrictScalars R
  let e : Localization.Away r ⊗[R] S ≃+* Localization.Away (algebraMap R S r) :=
    (Algebra.TensorProduct.comm R _ _).trans e₀
  have : Localization.awayMap (algebraMap R S) r =
      e.toRingHom.comp (algebraMap (Localization.Away r) (Localization.Away r ⊗[R] S)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    ext x
    change Localization.awayMap (algebraMap R S) r
        (algebraMap R (Localization.Away r) x) =
      e (algebraMap (Localization.Away r) (Localization.Away r ⊗[R] S)
        (algebraMap R (Localization.Away r) x))
    rw [← IsScalarTower.algebraMap_apply R (Localization.Away r)
      (Localization.Away r ⊗[R] S)]
    calc
      _ = algebraMap S (Localization.Away (algebraMap R S r))
          (algebraMap R S x) := IsLocalization.map_eq _ x
      _ = algebraMap R (Localization.Away (algebraMap R S r)) x :=
        (IsScalarTower.algebraMap_apply R S
          (Localization.Away (algebraMap R S r)) x).symm
      _ = e (algebraMap R (Localization.Away r ⊗[R] S) x) :=
        (((Algebra.TensorProduct.comm R _ _).trans e₀).commutes x).symm
  rw [this]
  exact hPi.left _ _ hf

lemma Algebra.Etale.of_exists_of_isPrime {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (H : ∀ (p : Ideal R) [p.IsPrime], ∃ r ∉ p,
      Algebra.Etale (Localization.Away r) (Localization.Away r ⊗[R] S)) : Algebra.Etale R S := by
  simp_rw [← RingHom.etale_algebraMap] at H ⊢
  apply RingHom.Etale.ofLocalizationSpan.of_exists_of_isPrime'
  · exact RingHom.Etale.respectsIso
  · intro p hp
    obtain ⟨r, hr, hf⟩ := H p
    use r, hr

lemma Module.Finite.of_exists_of_isPrime {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (H : ∀ (p : Ideal R) [p.IsPrime], ∃ r ∉ p,
      Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] S)) : Module.Finite R S := by
  simp_rw [← RingHom.finite_algebraMap] at H ⊢
  apply RingHom.OfLocalizationSpan.of_exists_of_isPrime'
    RingHom.finite_ofLocalizationSpan
  · exact RingHom.finite_respectsIso
  · intro p hp
    obtain ⟨r, hr, h⟩ := H p
    use r, hr

lemma Algebra.FiniteEtale.of_exists_of_isPrime {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (H : ∀ (p : Ideal R) [p.IsPrime], ∃ r ∉ p,
      Algebra.FiniteEtale (Localization.Away r) (Localization.Away r ⊗[R] S)) :
    Algebra.FiniteEtale R S := by
  simp_rw [Algebra.finiteEtale_iff] at H ⊢
  refine ⟨.of_exists_of_isPrime fun p hp ↦ ?_, .of_exists_of_isPrime fun p hp ↦ ?_⟩
  · obtain ⟨r, hr, hf⟩ := H p
    exact ⟨r, hr, hf.1⟩
  · obtain ⟨r, hr, hf⟩ := H p
    exact ⟨r, hr, hf.2⟩

end

end Src_DotTwoTamePort027

section Src_DotTwoTamePort071

noncomputable section

open Filter
open scoped Topology

namespace AbsoluteValue

theorem nat_bound_ge_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) :
    1 ≤ C := by
  simpa only [Nat.cast_one, map_one] using hC 1

theorem add_pow_le_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K) (n : ℕ) :
    v ((x + y) ^ n) ≤
      ((n + 1 : ℕ) : ℝ) * C * (max (v x) (v y)) ^ n := by
  classical
  let M : ℝ := max (v x) (v y)
  have hC_nonneg : 0 ≤ C :=
    (zero_le_one : (0 : ℝ) ≤ 1).trans
      (nat_bound_ge_one v hC)
  have hM_nonneg : 0 ≤ M :=
    (v.nonneg x).trans (le_max_left (v x) (v y))
  have hsum_le :
      v ((Finset.range (n + 1)).sum
          (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))) ≤
        (Finset.range (n + 1)).sum
          (fun m => v (x ^ m * y ^ (n - m) * (n.choose m : K))) :=
    v.sum_le (Finset.range (n + 1))
      (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))
  have hterm :
      ∀ m ∈ Finset.range (n + 1),
        v (x ^ m * y ^ (n - m) * (n.choose m : K)) ≤ C * M ^ n := by
    intro m hm
    have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hxpow : v (x ^ m) ≤ M ^ m := by
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg x) (le_max_left (v x) (v y)) m
    have hypow : v (y ^ (n - m)) ≤ M ^ (n - m) := by
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg y) (le_max_right (v x) (v y)) (n - m)
    have hxy :
        v (x ^ m) * v (y ^ (n - m)) ≤ M ^ m * M ^ (n - m) :=
      mul_le_mul hxpow hypow (v.nonneg (y ^ (n - m))) (pow_nonneg hM_nonneg m)
    have hchoose : v ((n.choose m : ℕ) : K) ≤ C := hC (n.choose m)
    calc
      v (x ^ m * y ^ (n - m) * (n.choose m : K))
          = v (x ^ m) * v (y ^ (n - m)) * v ((n.choose m : ℕ) : K) := by
              rw [map_mul, map_mul]
      _ ≤ (M ^ m * M ^ (n - m)) * C := by
              exact mul_le_mul hxy hchoose
                (v.nonneg ((n.choose m : ℕ) : K))
                (mul_nonneg (pow_nonneg hM_nonneg m)
                  (pow_nonneg hM_nonneg (n - m)))
      _ = C * M ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hmle]
              ring
  calc
    v ((x + y) ^ n)
        = v ((Finset.range (n + 1)).sum
            (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))) := by
            rw [add_pow]
    _ ≤ (Finset.range (n + 1)).sum
          (fun m => v (x ^ m * y ^ (n - m) * (n.choose m : K))) := hsum_le
    _ ≤ (Finset.range (n + 1)).sum (fun _m => C * M ^ n) :=
          Finset.sum_le_sum hterm
    _ = ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

theorem tendsto_linear_bound_rpow_inv
    {C : ℝ} (hC : 0 < C) :
    Tendsto
      (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)))
      atTop (𝓝 1) := by
  have hCroot :
      Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => C ^ t) 0 :=
      Real.continuousAt_const_rpow hC.ne'
    have hzero : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hroot := hcont.tendsto.comp hzero
    change Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (𝓝 (C ^ (0 : ℝ))) at hroot
    simpa only [Real.rpow_zero] using hroot
  have hshiftReal :
      Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / (1 * x + (-1)))) atTop (𝓝 1) :=
    tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one
  have hshiftNat :
      Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ ((n : ℝ)⁻¹)))
        atTop (𝓝 1) := by
    have hnatshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    refine (hshiftReal.comp hnatshift).congr' ?_
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div, one_mul, add_neg_cancel_right]
  have htarget :
      Tendsto
        (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)))
        atTop (𝓝 (1 * 1)) := by
    refine (hshiftNat.mul hCroot).congr' ?_
    exact Eventually.of_forall fun n => by
      have hn_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul :=
        (Real.mul_rpow (z := ((n : ℝ)⁻¹)) hn_nonneg (le_of_lt hC)).symm
      exact hmul
  simpa only [mul_one] using htarget

theorem add_le_root_bound_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K)
    {n : ℕ} (hn : n ≠ 0) :
    v (x + y) ≤
      ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) *
        max (v x) (v y) := by
  classical
  let M : ℝ := max (v x) (v y)
  have hC_pos : 0 < C :=
    zero_lt_one.trans_le (nat_bound_ge_one v hC)
  have hM_nonneg : 0 ≤ M :=
    (v.nonneg x).trans (le_max_left (v x) (v y))
  by_cases hMzero : M = 0
  · have hx_le_zero : v x ≤ 0 := by
      exact (le_max_left (v x) (v y)).trans_eq hMzero
    have hy_le_zero : v y ≤ 0 := by
      exact (le_max_right (v x) (v y)).trans_eq hMzero
    have hxzero : x = 0 := (v.eq_zero).mp (le_antisymm hx_le_zero (v.nonneg x))
    have hyzero : y = 0 := (v.eq_zero).mp (le_antisymm hy_le_zero (v.nonneg y))
    simp only [hxzero, hyzero, add_zero, map_zero, max_self, mul_zero, le_refl]
  · have hpow :
        (v (x + y)) ^ n ≤ ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
      simpa only [map_pow] using add_pow_le_of_bounded_nat v hC x y n
    have hright_nonneg :
        0 ≤ ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
      exact mul_nonneg
        (mul_nonneg (by positivity) (le_of_lt hC_pos))
        (pow_nonneg hM_nonneg n)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hroot :
        v (x + y) ≤
          (((n + 1 : ℕ) : ℝ) * C * M ^ n) ^ ((n : ℝ)⁻¹) := by
      rw [Real.le_rpow_inv_iff_of_pos (v.nonneg (x + y)) hright_nonneg hn_pos]
      simpa only [Real.rpow_natCast] using hpow
    calc
      v (x + y)
          ≤ (((n + 1 : ℕ) : ℝ) * C * M ^ n) ^ ((n : ℝ)⁻¹) := hroot
      _ = ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M := by
            have hcoef_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * C :=
              mul_nonneg (by positivity) (le_of_lt hC_pos)
            rw [Real.mul_rpow hcoef_nonneg (pow_nonneg hM_nonneg n)]
            rw [Real.pow_rpow_inv_natCast hM_nonneg hn]
      _ = ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) *
            max (v x) (v y) := by
            rfl

private theorem isNonarchimedean_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C) :
    IsNonarchimedean (v : K → ℝ) := by
  rcases hnonarch with ⟨C, hC⟩
  have hC_pos : 0 < C :=
    zero_lt_one.trans_le (nat_bound_ge_one v hC)
  intro x y
  let M : ℝ := max (v x) (v y)
  have hlim :
      Tendsto
        (fun n : ℕ =>
          ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M)
        atTop (𝓝 M) := by
    simpa only [one_mul] using
      (tendsto_linear_bound_rpow_inv hC_pos).mul
        (tendsto_const_nhds (x := M))
  have heventually :
      ∀ᶠ n : ℕ in atTop,
        v (x + y) ≤
          ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M := by
    refine eventually_atTop.2 ⟨1, ?_⟩
    intro n hn
    exact add_le_root_bound_of_bounded_nat
      (v := v) hC x y (n := n) (by omega)
  have hle :
      v (x + y) ≤ M :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim heventually
  exact hle

theorem isNonarchimedean_iff_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    IsNonarchimedean (v : K → ℝ) ↔
      ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C := by
  constructor
  · intro h
    exact ⟨1, fun n => h.apply_natCast_le_one
      (by rw [v.map_zero, v.map_one]; exact zero_le_one) v.map_one⟩
  · exact isNonarchimedean_of_bounded_nat v

end AbsoluteValue

end

end Src_DotTwoTamePort071

section Src_DotTwoTorusNYLL02

noncomputable section

universe u

namespace SchemeTheory.HopfGroupLike.CharacterLattice

theorem eq_zero_or_eq_one_of_isIdempotentElem {R : Type u} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hclopen : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  rcases isClopen_iff.mp hclopen with h | h
  · left
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero
    rw [PrimeSpectrum.basicOpen_zero]
    exact TopologicalSpace.Opens.ext h
  · right
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one
    rw [PrimeSpectrum.basicOpen_one]
    exact TopologicalSpace.Opens.ext h

end SchemeTheory.HopfGroupLike.CharacterLattice

namespace AddMonoidAlgebra

open Coalgebra
open scoped TensorProduct

variable {R M G H : Type*} [CommRing R]

private def connectedCoefficient (m : M) : R[M] →ₗ[R] R :=
  (Finsupp.lapply m).comp (coeffLinearEquiv R).toLinearMap

private def connectedTensorCoefficient (m n : M) : R[M] ⊗[R] R[M] →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (connectedCoefficient m) (connectedCoefficient n))

private theorem connectedTensorCoefficient_tmul (m n : M) (x y : R[M]) :
    connectedTensorCoefficient m n (x ⊗ₜ[R] y) = x.coeff m * y.coeff n :=
  rfl

private theorem connectedTensorCoefficient_comul [DecidableEq M] (m n : M) (x : R[M]) :
    connectedTensorCoefficient m n (comul (R := R) x) =
      if m = n then x.coeff m else 0 := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero, coeff_zero, Finsupp.zero_apply, ite_self]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, coeff_add, Finsupp.add_apply]
    by_cases hmn : m = n
    · simp only [ite_eq_left hmn]
    · simp only [ite_eq_right hmn, zero_add]
  | single k a =>
    rw [comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      lsingle_apply, lsingle_apply, connectedTensorCoefficient_tmul]
    simp only [coeff_single]
    by_cases hkm : k = m
    · subst k
      by_cases hmn : m = n
      · subst n
        simp only [Finsupp.single_eq_same, ite_true, one_mul]
      · simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hmn,
          ite_eq_right hmn, one_mul]
    · simp only [Finsupp.single_eq_of_ne' hkm, zero_mul, ite_self]

theorem isGroupLikeElem_iff_mem_range_single_one_of_idempotents [Nontrivial R]
    (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) {x : R[M]} :
    IsGroupLikeElem R x ↔ x ∈ Set.range (single · 1) := by
  classical
  constructor
  · intro hx
    have hcoeff (m n : M) :
        (if m = n then x.coeff m else 0) = x.coeff m * x.coeff n := by
      have h := congrArg (connectedTensorCoefficient m n) hx.comul_eq_tmul_self
      rw [connectedTensorCoefficient_comul, connectedTensorCoefficient_tmul] at h
      exact h
    obtain ⟨m, hm⟩ : ∃ m : M, x.coeff m ≠ 0 := by
      by_contra h
      apply hx.ne_zero
      apply coeff_injective
      ext m
      exact not_not.mp (not_exists.mp h m)
    have hmIdem : IsIdempotentElem (x.coeff m) := by
      change x.coeff m * x.coeff m = x.coeff m
      have h := hcoeff m m
      rw [ite_eq_left rfl] at h
      exact h.symm
    have hmOne : x.coeff m = 1 := (hidem _ hmIdem).resolve_left hm
    refine ⟨m, ?_⟩
    apply coeff_injective
    ext n
    by_cases hnm : n = m
    · subst n
      simp only [coeff_single, Finsupp.single_eq_same, hmOne]
    · have h := hcoeff m n
      rw [ite_eq_right (Ne.symm hnm), hmOne, one_mul] at h
      simpa only [coeff_single, Finsupp.single_eq_of_ne hnm] using h
  · rintro ⟨m, rfl⟩
    exact isGroupLikeElem_single_one m

theorem isGroupLikeElem_iff_mem_range_single_one_of_connected [Nontrivial R]
    [ConnectedSpace (PrimeSpectrum R)] {x : R[M]} :
    IsGroupLikeElem R x ↔ x ∈ Set.range (single · 1) :=
  isGroupLikeElem_iff_mem_range_single_one_of_idempotents
    (fun _ he =>
      SchemeTheory.HopfGroupLike.CharacterLattice.eq_zero_or_eq_one_of_isIdempotentElem he)

section AddGroup

variable [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] [AddGroup G] [AddGroup H]

def mapDomainOfBialgHomOfConnected (f : R[G] →ₐc[R] R[H]) : G →+ H := by
  classical
  let φ : G → H := fun g =>
    (isGroupLikeElem_iff_mem_range_single_one_of_connected.mp
      ((isGroupLikeElem_single_one g).map f)).choose
  have hφ (g : G) : single (φ g) 1 = f (single g 1) :=
    (isGroupLikeElem_iff_mem_range_single_one_of_connected.mp
      ((isGroupLikeElem_single_one g).map f)).choose_spec
  exact
    { toFun := φ
      map_zero' := single_left_injective (R := R) one_ne_zero <|
        (hφ 0).trans (by simpa only [one_def] using (map_one f))
      map_add' := fun g h => single_left_injective (R := R) one_ne_zero <| by
        calc
          single (φ (g + h)) 1 = f (single (g + h) 1) := hφ (g + h)
          _ = f (single g 1 * single h 1) := by rw [single_mul_single, one_mul]
          _ = f (single g 1) * f (single h 1) := map_mul f _ _
          _ = single (φ g) 1 * single (φ h) 1 :=
            congrArg₂ (· * ·) (hφ g).symm (hφ h).symm
          _ = single (φ g + φ h) 1 := by rw [single_mul_single, one_mul] }

theorem single_mapDomainOfBialgHomOfConnected (f : R[G] →ₐc[R] R[H]) (g : G) :
    single (mapDomainOfBialgHomOfConnected f g) 1 = f (single g 1) :=
  (isGroupLikeElem_iff_mem_range_single_one_of_connected.mp
    ((isGroupLikeElem_single_one g).map f)).choose_spec

theorem mapDomainBialgHom_mapDomainOfBialgHomOfConnected (f : R[G] →ₐc[R] R[H]) :
    mapDomainBialgHom R (mapDomainOfBialgHomOfConnected f) = f := by
  ext x : 1
  · rw [mapDomainBialgHom_single]
    exact single_mapDomainOfBialgHomOfConnected f x
  · ext

theorem mapDomainOfBialgHomOfConnected_mapDomainBialgHom (f : G →+ H) :
    mapDomainOfBialgHomOfConnected (mapDomainBialgHom R f) = f := by
  ext g
  apply single_left_injective (R := R) one_ne_zero
  change single (mapDomainOfBialgHomOfConnected (mapDomainBialgHom R f) g) 1 =
    single (f g) 1
  rw [single_mapDomainOfBialgHomOfConnected, mapDomainBialgHom_single]

def mapDomainBialgHomEquivOfConnected : (G →+ H) ≃ (R[G] →ₐc[R] R[H]) where
  toFun := mapDomainBialgHom R
  invFun := mapDomainOfBialgHomOfConnected
  left_inv := mapDomainOfBialgHomOfConnected_mapDomainBialgHom
  right_inv := mapDomainBialgHom_mapDomainOfBialgHomOfConnected

end AddGroup

theorem mapDomainBialgHomEquivOfConnected_eq [IsDomain R] [AddGroup G] [AddGroup H] :
    (mapDomainBialgHomEquivOfConnected (R := R) (G := G) (H := H)) =
      mapDomainBialgHomEquiv (R := R) := by
  apply Equiv.ext
  intro f
  rfl

end AddMonoidAlgebra

end

end Src_DotTwoTorusNYLL02
