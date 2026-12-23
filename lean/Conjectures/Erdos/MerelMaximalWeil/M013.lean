import Mathlib
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Over
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.MorphismProperty.Descent
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Algebraize
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.UniformSpace.AbsoluteValue
import Mathlib.Util.WithWeakNamespace

section Src_DotTwoActualChevalleyDataDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.MarkedChevalleyActionDraft
noncomputable section
universe u

abbrev CG (k : Type u) [Field k] := CommGrp (Over (Spec (CommRingCat.of k)))

abbrev carrierMap {k : Type u} [Field k] {A B : CG k} (f : A ⟶ B) : A.X ⟶ B.X :=
  (CommGrp.forget (Over (Spec (CommRingCat.of k)))).map f

abbrev carrierSchemeMap {k : Type u} [Field k] {A B : CG k} (f : A ⟶ B) :
    A.X.left ⟶ B.X.left :=
  (carrierMap f).left

def ExactAffineKernel {k : Type u} [Field k] {A G B : CG k}
    (i : A ⟶ G) (q : G ⟶ B) : Prop := by
  letI : GrpObj B.X := B.grp
  exact ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ G.X),
    x ≫ carrierMap q = (1 : T ⟶ B.X) ↔ ∃ y : T ⟶ A.X, y ≫ carrierMap i = x

structure ActualChevalley {k : Type u} [Field k] (G : CG k) where
  affine : CG k
  quotient : CG k
  h : ℕ
  a : ℕ
  inclusion : affine ⟶ G
  projection : G ⟶ quotient
  affine_isAffine : IsAffine affine.X.left
  affine_connected : ConnectedSpace affine.X.left
  affine_dim : SmoothOfRelativeDimension h affine.X.hom
  quotient_proper : IsProper quotient.X.hom
  quotient_dim : SmoothOfRelativeDimension a quotient.X.hom
  quotient_gc : GeometricallyConnected quotient.X.hom
  inclusion_closed : IsClosedImmersion (carrierSchemeMap inclusion)
  projection_dim : SmoothOfRelativeDimension h (carrierSchemeMap projection)
  projection_surjective : Surjective (carrierSchemeMap projection)
  positive : 0 < h
  kernelPoints : ExactAffineKernel inclusion projection

end
end DotTwoMerel.MarkedChevalleyActionDraft

end Src_DotTwoActualChevalleyDataDraft

section Src_DotTwoArithmeticFrobeniusRestrictDraft

open NumberField IsDedekindDomain

namespace DotTwoMerel

theorem arithFrob_restrict_of_commutes {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (g : A →ₐ[R] A) (f : B →ₐ[R] B) (Q : Ideal B)
    (h : ∀ x : A, algebraMap A B (g x) = f (algebraMap A B x))
    (hF : f.IsArithFrobAt Q) : g.IsArithFrobAt (Q.under A) := by
  intro x
  change algebraMap A B (g x - x ^ Nat.card (R ⧸ (Q.under A).under R)) ∈ Q
  rw [map_sub, map_pow, h, Ideal.under_under]
  exact hF (algebraMap A B x)

theorem inertiaDeg_eq_one_of_identity_arithFrob {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A]
    (Q : Ideal A) [Q.IsMaximal] [(Q.under R).IsMaximal]
    [Finite (R ⧸ Q.under R)] [Finite (A ⧸ Q)]
    (h : (AlgHom.id R A).IsArithFrobAt Q) : Q.inertiaDeg R = 1 := by
  let P := Q.under R
  letI : P.IsMaximal := inferInstanceAs (Q.under R).IsMaximal
  letI : Q.LiesOver P := ⟨rfl⟩
  letI : Field (R ⧸ P) := Ideal.Quotient.field P
  letI : Field (A ⧸ Q) := Ideal.Quotient.field Q
  letI : Fintype (R ⧸ P) := Fintype.ofFinite _
  have hPow (x : A ⧸ Q) : x ^ Fintype.card (R ⧸ P) = x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa only [P, AlgHom.id_apply, Nat.card_eq_fintype_card] using (h.mk_apply y).symm
  have he : FiniteField.frobeniusAlgEquivOfAlgebraic (R ⧸ P) (A ⧸ Q) = 1 := by
    apply AlgEquiv.ext
    intro x
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, AlgEquiv.one_apply] using hPow x
  rw [Ideal.inertiaDeg_eq_of_isMaximal P Q, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    he, orderOf_one]

theorem inertiaDeg_under_eq_one_of_frob_restrict_eq_one (K E : Type*)
    [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [Normal K E]
    (L : IntermediateField K E) [NumberField L] [Normal K L]
    (w : HeightOneSpectrum (𝓞 E)) (σ : E ≃ₐ[K] E)
    (hF : (RingOfIntegers.mapAlgHom σ).IsArithFrobAt w.asIdeal)
    (hσ : AlgEquiv.restrictNormalHom L σ = 1) :
    (w.under (𝓞 L)).asIdeal.inertiaDeg (𝓞 K) = 1 := by
  let b := RingOfIntegers.mapAlgHom (AlgEquiv.restrictNormalHom L σ)
  have hc (x : 𝓞 L) : algebraMap (𝓞 L) (𝓞 E) (b x) =
      RingOfIntegers.mapAlgHom σ (algebraMap (𝓞 L) (𝓞 E) x) := by
    apply Subtype.ext
    change algebraMap L E ((AlgEquiv.restrictNormalHom L σ) (x : L)) =
      σ (algebraMap L E (x : L))
    exact AlgEquiv.restrictNormal_commutes σ L (x : L)
  have hf := arithFrob_restrict_of_commutes b (RingOfIntegers.mapAlgHom σ) w.asIdeal hc hF
  have hb : b = AlgHom.id (𝓞 K) (𝓞 L) := by
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    change (AlgEquiv.restrictNormalHom L σ) (x : L) = (x : L)
    simpa only [hσ, AlgEquiv.one_apply]
  rw [hb] at hf
  let wL := w.under (𝓞 L)
  let wK := wL.under (𝓞 K)
  letI : wL.asIdeal.IsMaximal := wL.isMaximal
  letI : wK.asIdeal.IsMaximal := wK.isMaximal
  letI : Finite ((𝓞 L) ⧸ wL.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient wL.ne_bot
  letI : Finite ((𝓞 K) ⧸ wK.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient wK.ne_bot
  exact inertiaDeg_eq_one_of_identity_arithFrob wL.asIdeal hf

end DotTwoMerel

end Src_DotTwoArithmeticFrobeniusRestrictDraft

section Src_DotTwoChevalleyPort007

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

namespace Scheme.Hom

variable {X Y : Scheme.{u}}

private theorem eqToHom_stalk_eq_stalkCongr
    (Z : Scheme.{u}) {z z' : Z} (h : z = z') :
    eqToHom (congrArg (fun w ↦ Z.presheaf.stalk w) h) =
      (Z.presheaf.stalkCongr (.of_eq h)).hom := by
  subst z'
  exact (Z.presheaf.stalkSpecializes_refl z).symm

theorem map_genericPoint_of_denseRange
    (f : Y ⟶ X) [IrreducibleSpace X] [IrreducibleSpace Y]
    (hf : DenseRange f) :
    f (genericPoint Y) = genericPoint X := by
  apply ((genericPoint_spec X).eq _).symm
  convert (genericPoint_spec Y).image f.continuous using 1
  simpa only [Set.image_univ] using hf.closure_range.symm

noncomputable def functionFieldMap
    (f : Y ⟶ X) [IsIntegral X] [IsIntegral Y]
    (hf : DenseRange f) :
    X.functionField →+* Y.functionField :=
  (eqToHom (show
      X.presheaf.stalk (genericPoint X) =
        X.presheaf.stalk (f (genericPoint Y)) by
      rw [map_genericPoint_of_denseRange f hf]) ≫
    f.stalkMap (genericPoint Y)).hom

theorem functionFieldMap_injective
    (f : Y ⟶ X) [IsIntegral X] [IsIntegral Y]
    (hf : DenseRange f) :
    Function.Injective (functionFieldMap f hf) :=
  (functionFieldMap f hf).injective

theorem functionFieldMap_comp_germToFunctionField_top
    (f : Y ⟶ X) [IsIntegral X] [IsIntegral Y]
    (hf : DenseRange f) :
    let _ : Nonempty (⊤ : X.Opens) :=
      ⟨⟨Classical.choice (inferInstance : Nonempty X), by trivial⟩⟩
    let _ : Nonempty (⊤ : Y.Opens) :=
      ⟨⟨Classical.choice (inferInstance : Nonempty Y), by trivial⟩⟩
    (functionFieldMap f hf).comp (X.germToFunctionField ⊤).hom =
      (Y.germToFunctionField ⊤).hom.comp f.appTop.hom := by
  intro nonemptyX nonemptyY
  let h : genericPoint X = f (genericPoint Y) :=
    (map_genericPoint_of_denseRange f hf).symm
  have hEq : eqToHom (show
      X.presheaf.stalk (genericPoint X) =
        X.presheaf.stalk (f (genericPoint Y)) by
      rw [map_genericPoint_of_denseRange f hf]) =
      (X.presheaf.stalkCongr (.of_eq h)).hom := by
    convert eqToHom_stalk_eq_stalkCongr X h
  unfold functionFieldMap
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  apply congrArg CommRingCat.Hom.hom
  rw [hEq]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  rw [← Category.assoc]
  erw [TopCat.Presheaf.germ_stalkSpecializes]
  exact f.germ_stalkMap ⊤ (genericPoint Y) (by trivial)

noncomputable abbrev functionFieldAlgebraOfDenseRange
    (f : Y ⟶ X) [IsIntegral X] [IsIntegral Y]
    (hf : DenseRange f) :
    Algebra X.functionField Y.functionField :=
  (functionFieldMap f hf).toAlgebra

end Scheme.Hom

end AlgebraicGeometry

end

end Src_DotTwoChevalleyPort007

section Src_DotTwoChevalleyPort008

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicCurve
universe u

def baseToFunctionField {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (CommRingCat.of K)) : K →+* C.functionField :=
  (C.presheaf.germ ⊤ (genericPoint C) trivial).hom.comp
    (c.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)

theorem fromSpecStalk_genericPoint_comp_base
    {K : Type u} [Field K] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of K)) :
    C.fromSpecStalk (genericPoint C) ≫ c =
      Spec.map (CommRingCat.ofHom (baseToFunctionField c)) := by
  refine ext_of_isAffine ?_
  have h1 : (Spec.map (CommRingCat.ofHom (baseToFunctionField c))).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫ CommRingCat.ofHom (baseToFunctionField c) ≫
        (Scheme.ΓSpecIso (C.presheaf.stalk (genericPoint C))).inv := by
    rw [← Iso.inv_comp_eq]
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  have h2 : CommRingCat.ofHom (baseToFunctionField c) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ c.appTop ≫
        C.presheaf.germ ⊤ (genericPoint C) trivial := by
    ext a
    rfl
  have h3 : (Spec (C.presheaf.stalk (genericPoint C))).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (C.presheaf.stalk (genericPoint C))).Opens) ≤ ⊤)).op =
        𝟙 _ := by
    rw [show (homOfLE _).op = 𝟙 (Opposite.op ⊤) from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id _ _
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, h3, Category.comp_id, h1, h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end AlgebraicCurve

end

end Src_DotTwoChevalleyPort008

section Src_DotTwoCoprimeLevelAction

namespace DotTwoMerel

theorem smul_eq_self_of_coprime_power_on_torsion
    {G A : Type*} [Monoid G] [AddCommGroup A] [DistribMulAction G A]
    (g : G) (l r : ℕ) (hc : l.Coprime r)
    (hone : ∀ a : A, l • a = 0 → g • a = a) (n : ℕ) (x : A)
    (hx : l ^ n • x = 0) (hr : g ^ r • x = x) : g • x = x := by
  induction n generalizing x with
  | zero =>
      have hx0 : x = 0 := by simpa only [pow_zero, one_nsmul] using hx
      simp only [hx0, smul_zero]
  | succ n ih =>
      have hnx : l ^ n • (l • x) = 0 := by
        rw [← mul_nsmul', ← pow_succ]
        exact hx
      have hnr : g ^ r • (l • x) = l • x :=
        (map_nsmul (DistribSMul.toAddMonoidHom A (g ^ r)) l x).trans
          (congrArg (fun y : A => l • y) hr)
      have hfix : g • (l • x) = l • x := ih (l • x) hnx hnr
      let t := g • x - x
      have hlt : l • t = 0 := by
        change l • (g • x - x) = 0
        have hmap : g • (l • x) = l • (g • x) := map_nsmul (DistribSMul.toAddMonoidHom A g) l x
        rw [nsmul_sub, ← hmap, hfix, sub_self]
      have hgt := hone t hlt
      have hpw (j : ℕ) : g ^ j • x = x + j • t := by
        induction j with
        | zero => simp only [pow_zero, one_smul, zero_nsmul, add_zero]
        | succ j hj =>
          have hmap : g • (j • t) = j • (g • t) := map_nsmul (DistribSMul.toAddMonoidHom A g) j t
          rw [pow_succ', mul_smul, hj, smul_add, hmap, hgt, succ_nsmul]
          dsimp [t]
          abel
      have hrt : r • t = 0 := by
        apply add_left_cancel (a := x)
        rw [← hpw r, hr, add_zero]
      have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hlt)
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hrt)
      have hgcd : l.gcd r = 1 := hc
      rw [hgcd] at hd
      exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))

end DotTwoMerel

end Src_DotTwoCoprimeLevelAction

section Src_DotTwoCyclicPrimaryGeneratorDraft

namespace DotTwoMerel

theorem zpowers_eq_top_of_map_eq_top_of_cyclic_pgroup
    {G H : Type*} [Group G] [Group H] [Finite G] [IsCyclic G] [Nontrivial H]
    (l : ℕ) [Fact l.Prime] (hG : IsPGroup l G) (f : G →* H) (g : G)
    (hg : Subgroup.zpowers (f g) = ⊤) : Subgroup.zpowers g = ⊤ := by
  let P := Subgroup.zpowers g
  have hcmp : f.ker ≤ P ∨ P ≤ f.ker := by
    obtain ⟨a, ha⟩ := (hG.to_subgroup f.ker).exists_card_eq
    obtain ⟨b, hb⟩ := (hG.to_subgroup P).exists_card_eq
    rcases Nat.le_total a b with hab | hba
    · left
      apply IsCyclic.subgroup_le_iff_card_dvd.mpr
      rw [ha, hb]
      exact Nat.pow_dvd_pow l hab
    · right
      apply IsCyclic.subgroup_le_iff_card_dvd.mpr
      rw [ha, hb]
      exact Nat.pow_dvd_pow l hba
  rcases hcmp with hker | hbad
  · apply top_unique
    intro x _
    have hfx : f x ∈ P.map f := by
      change f x ∈ (Subgroup.zpowers g).map f
      rw [MonoidHom.map_zpowers, hg]
      exact Subgroup.mem_top _
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hfx
    have hz : x * y⁻¹ ∈ f.ker := MonoidHom.mem_ker.mpr (by
      rw [map_mul, map_inv, hyx, mul_inv_cancel])
    have hp : (x * y⁻¹) * y ∈ P := P.mul_mem (hker hz) hy
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hp
  · have h0 : f g = 1 := MonoidHom.mem_ker.mp (hbad (Subgroup.mem_zpowers g))
    rw [h0, Subgroup.zpowers_one_eq_bot] at hg
    exact (bot_ne_top hg).elim

end DotTwoMerel

end Src_DotTwoCyclicPrimaryGeneratorDraft

section Src_DotTwoEigenvalueOrbitDraft

namespace DotTwoMerel
open Module

theorem eigenvalue_pow_eq_one_of_charpoly_pow
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : End K V) (q : ℕ) (hq : 1 < q)
    (hchar : (f ^ q).charpoly = f.charpoly)
    {lam : K} (hlam : f.HasEigenvalue lam) (hlam0 : lam ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ lam ^ n = 1 := by
  classical
  have orbitEig (i : ℕ) : f.HasEigenvalue (lam ^ (q ^ i)) := by
    induction i with
    | zero => simpa only [pow_zero, pow_one] using hlam
    | succ i ih =>
      rw [pow_succ q i, pow_mul]
      apply (Module.End.hasEigenvalue_iff_isRoot_charpoly f _).mpr
      rw [← hchar]
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly (f ^ q) _).mp (ih.pow q)
  let orbit : ℕ → f.Eigenvalues := fun i => ⟨lam ^ (q ^ i), orbitEig i⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite orbit
  have heq' : lam ^ (q ^ i) = lam ^ (q ^ j) := congrArg (Module.End.Eigenvalues.val f) heq
  have repeat_lt {i j : ℕ} (hij : i < j) (h : lam ^ (q ^ i) = lam ^ (q ^ j)) :
      ∃ n : ℕ, 0 < n ∧ lam ^ n = 1 := by
    have hpow : q ^ i < q ^ j := pow_lt_pow_right₀ hq hij
    let n := q ^ j - q ^ i
    have hn : 0 < n := Nat.sub_pos_of_lt hpow
    have hsum : q ^ i + n = q ^ j := by dsimp [n]; omega
    refine ⟨n, hn, mul_left_cancel₀ (pow_ne_zero (q ^ i) hlam0) ?_⟩
    calc
      lam ^ (q ^ i) * lam ^ n = lam ^ (q ^ i + n) := (pow_add _ _ _).symm
      _ = lam ^ (q ^ j) := congrArg (fun m : ℕ => lam ^ m) hsum
      _ = lam ^ (q ^ i) := h.symm
      _ = lam ^ (q ^ i) * 1 := (mul_one _).symm
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact repeat_lt hlt heq'
  · exact repeat_lt hgt heq'.symm

end DotTwoMerel

end Src_DotTwoEigenvalueOrbitDraft

section Src_DotTwoFiniteAlgHomClosureDescentDraft

namespace DotTwoMerel

theorem finite_algHom_factors_through_algClosed_embedding
    {K C Ω B : Type*} [Field K] [Field C] [Field Ω] [CommRing B]
    [Algebra K C] [Algebra K Ω] [Algebra K B] [Module.Finite K B] [IsAlgClosed C]
    (ι : C →ₐ[K] Ω) (φ : B →ₐ[K] Ω) :
    ∃ ψ : B →ₐ[K] C, ι.comp ψ = φ := by
  letI : Algebra C Ω := ι.toRingHom.toAlgebra
  letI : IsScalarTower K C Ω := IsScalarTower.of_algebraMap_eq fun a => (ι.commutes a).symm
  have hr (x : B) : φ x ∈ ι.range := by
    have hxK : IsIntegral K (φ x) := (IsIntegral.of_finite K x).map φ
    have hxC : IsIntegral C (φ x) := hxK.tower_top
    let E := IntermediateField.adjoin C ({φ x} : Set Ω)
    letI : FiniteDimensional C E := IntermediateField.adjoin.finiteDimensional hxC
    let y : E := ⟨φ x, IntermediateField.subset_adjoin C _ (Set.mem_singleton _)⟩
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C) (K := E)).surjective y
    exact ⟨c, congrArg Subtype.val hc⟩
  let e := AlgEquiv.ofInjective ι ι.injective
  let ψ := φ.codRestrict ι.range hr
  refine ⟨e.symm.toAlgHom.comp ψ, AlgHom.ext ?_⟩
  intro x
  change ι (e.symm (ψ x)) = φ x
  exact congrArg Subtype.val (e.apply_symm_apply (ψ x))

theorem finite_algHom_has_base_values_of_geometric_fixed
    {K C Ω B : Type*} [Field K] [Field C] [Field Ω] [CommRing B]
    [Algebra K C] [Algebra K Ω] [Algebra K B] [Module.Finite K B]
    [IsAlgClosed C] [IsGalois K C]
    (ι : C →ₐ[K] Ω)
    (hfixed : ∀ (ψ : B →ₐ[K] C) (g : C ≃ₐ[K] C), g.toAlgHom.comp ψ = ψ)
    (φ : B →ₐ[K] Ω) (b : B) : φ b ∈ Set.range (algebraMap K Ω) := by
  obtain ⟨ψ, hψ⟩ := finite_algHom_factors_through_algClosed_embedding ι φ
  have hG (σ : C ≃ₐ[K] C) : σ (ψ b) = ψ b := AlgHom.congr_fun (hfixed ψ σ) b
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (ψ b)).mpr hG
  refine ⟨a, ?_⟩
  calc
    algebraMap K Ω a = ι (algebraMap K C a) := (ι.commutes a).symm
    _ = ι (ψ b) := congrArg ι ha
    _ = φ b := AlgHom.congr_fun hψ b

end DotTwoMerel

end Src_DotTwoFiniteAlgHomClosureDescentDraft

section Src_DotTwoFiniteComponentTateDraft

namespace DotTwoMerel

private theorem primePow_nsmul_eq_zero_of_finite
    {B : Type*} [AddCommGroup B] [Finite B] {ℓ m : ℕ}
    (hℓ : ℓ.Prime) (b : B) (hb : ℓ ^ m • b = 0) :
    ℓ ^ Nat.card B • b = 0 := by
  have hdiv : addOrderOf b ∣ ℓ ^ m :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hℓ).mp hdiv
  have hcard : addOrderOf b ≤ Nat.card B := addOrderOf_le_card
  have hjC : j ≤ Nat.card B :=
    (Nat.lt_pow_self hℓ.one_lt (n := j)).le.trans (hj ▸ hcard)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hjC
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  exact ⟨ℓ ^ t, by rw [hj, ht, pow_add]⟩

theorem compatiblePrimePow_mem_of_finite_quotient
    {A : Type*} [AddCommGroup A] (H : AddSubgroup A) [Finite (A ⧸ H)]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (x : ℕ → A)
    (hx : ∀ n : ℕ, ℓ ^ n • x n = 0)
    (hc : ∀ n : ℕ, ℓ • x (n + 1) = x n) (n : ℕ) : x n ∈ H := by
  let q : A →+ A ⧸ H := QuotientAddGroup.mk' H
  let C := Nat.card (A ⧸ H)
  have hs (k : ℕ) : ℓ ^ k • x (n + k) = x n := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, mul_nsmul']
        change ℓ ^ k • (ℓ • x ((n + k) + 1)) = x n
        rw [hc, ih]
  have ht : ℓ ^ (n + C) • q (x (n + C)) = 0 := by
    rw [← q.map_nsmul, hx, q.map_zero]
  have hz : ℓ ^ C • q (x (n + C)) = 0 :=
    primePow_nsmul_eq_zero_of_finite hℓ _ ht
  apply (QuotientAddGroup.eq_zero_iff (N := H) (x n)).mp
  change q (x n) = 0
  rw [← hs C, q.map_nsmul]
  exact hz

end DotTwoMerel

end Src_DotTwoFiniteComponentTateDraft

section Src_DotTwoFiniteFieldAffineFrobeniusDraft

open AlgebraicGeometry CategoryTheory

namespace DotTwoMerel.FiniteFieldAffineFrobenius

noncomputable section

variable {k : Type} [Field k] [Fintype k] {A B : CommRingCat.{0}}

def algebraFrobenius (p : Spec A ⟶ Spec (CommRingCat.of k)) : A ⟶ A :=
  let _ : Algebra k A := (Spec.preimage p).hom.toAlgebra
  CommRingCat.ofHom (FiniteField.frobeniusAlgHom k A).toRingHom

def affineFrobenius (p : Spec A ⟶ Spec (CommRingCat.of k)) : Spec A ⟶ Spec A :=
  Spec.map (algebraFrobenius p)

theorem natural (p : Spec A ⟶ Spec (CommRingCat.of k))
    (q : Spec B ⟶ Spec (CommRingCat.of k)) (x : Spec A ⟶ Spec B) :
    affineFrobenius p ≫ x = x ≫ affineFrobenius q := by
  obtain ⟨g, rfl⟩ := Spec.map_surjective x
  rw [affineFrobenius, affineFrobenius, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  ext t
  exact (map_pow g.hom t (Fintype.card k)).symm

theorem base (p : Spec A ⟶ Spec (CommRingCat.of k)) : affineFrobenius p ≫ p = p := by
  have hk : algebraFrobenius (𝟙 (Spec (CommRingCat.of k))) = 𝟙 _ := by
    ext t
    exact FiniteField.pow_card (t : k)
  rw [natural p (𝟙 _) p, affineFrobenius, hk, Spec.map_id, Category.comp_id]

def act (X : Over (Spec (CommRingCat.of k))) (x : Spec A ⟶ X.left) :=
  affineFrobenius (x ≫ X.hom) ≫ x

theorem act_nat (X : Over (Spec (CommRingCat.of k))) (f : Spec B ⟶ Spec A) (x : Spec A ⟶ X.left) :
    f ≫ act X x = act X (f ≫ x) := by
  rw [act, act, ← Category.assoc, ← natural ((f ≫ x) ≫ X.hom) (x ≫ X.hom) f,
    Category.assoc]

theorem affineFrobenius_eq_of_power
    {L : Type} [CommRing L] (p : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k))
    (σ : L →+* L) (hσ : ∀ a : L, σ a = a ^ Fintype.card k) :
    affineFrobenius p = Spec.map (CommRingCat.ofHom σ) := by
  have h : algebraFrobenius p = CommRingCat.ofHom σ := by
    ext a
    exact (hσ a).symm
  exact congrArg Spec.map h

end

end DotTwoMerel.FiniteFieldAffineFrobenius

end Src_DotTwoFiniteFieldAffineFrobeniusDraft

section Src_DotTwoFiniteTopologicalComponentDraft

namespace DotTwoMerel

private theorem finite_connectedComponents_noetherian
    (X : Type*) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] :
    Finite (ConnectedComponents X) := by
  classical
  let I := ↥(irreducibleComponents X)
  letI : Finite I :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  have h (C : I) : ∃ x : X, x ∈ (C : Set X) := C.property.1.nonempty
  choose p hp using h
  refine Finite.of_surjective (fun C : I => ConnectedComponents.mk (p C)) ?_
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let C : I := ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  exact ⟨C, ConnectedComponents.coe_eq_coe'.mpr
    (irreducibleComponent_subset_connectedComponent (hp C))⟩

theorem finite_quotient_of_continuous_point_translations
    {A X : Type*} [AddCommGroup A] [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] (H : AddSubgroup A) (p : A → X)
    (τ : A → X → X) (hτ : ∀ a : A, Continuous (τ a))
    (hτp : ∀ a b : A, τ a (p b) = p (a + b))
    (h₀ : ∀ a : A, p a ∈ connectedComponent (p 0) → a ∈ H) :
    Finite (A ⧸ H) := by
  classical
  letI : Finite (ConnectedComponents X) := finite_connectedComponents_noetherian X
  let F : A ⧸ H → ConnectedComponents X := fun q => ConnectedComponents.mk (p q.out)
  refine Finite.of_injective F ?_
  intro u v huv
  have hc : p v.out ∈ connectedComponent (p u.out) :=
    ConnectedComponents.coe_eq_coe'.mp huv.symm
  have ht := (hτ (-u.out)).mapsTo_connectedComponent (p u.out) hc
  have hm : -u.out + v.out ∈ H := h₀ _ (by simpa only [hτp, neg_add_cancel] using ht)
  have heq : (u.out : A ⧸ H) = (v.out : A ⧸ H) := QuotientAddGroup.eq.mpr hm
  exact (QuotientAddGroup.out_eq' u).symm.trans (heq.trans (QuotientAddGroup.out_eq' v))

end DotTwoMerel

end Src_DotTwoFiniteTopologicalComponentDraft

section Src_DotTwoFlatBaseChangeTateKernelDraft

open scoped TensorProduct

namespace DotTwoMerel

universe u v w

variable {R : Type u} (F : Type v) [CommRing R] [CommRing F] [Algebra R F]
variable [Module.Flat R F]
variable {M : Type w} [AddCommGroup M] [Module R M]

theorem flatBaseChange_ker_eq (u : M →ₗ[R] M) :
    u.ker.baseChange F = (u.baseChange F).ker := by
  have he : Function.Exact (u.ker.subtype.baseChange F) (u.baseChange F) :=
    Module.Flat.lTensor_exact F (LinearMap.exact_subtype_ker_map u)
  exact (LinearMap.exact_iff.mp he).symm

noncomputable def flatBaseChangeKerEquiv (u : M →ₗ[R] M) :
    F ⊗[R] ↥u.ker ≃ₗ[F] ↥(u.baseChange F).ker :=
  (Submodule.toBaseChange.toLinearEquiv F u.ker).trans
    (LinearEquiv.ofEq _ _ (flatBaseChange_ker_eq F u))

theorem flatBaseChangeKerEquiv_coe (u : M →ₗ[R] M) (x : F ⊗[R] ↥u.ker) :
    ((flatBaseChangeKerEquiv F u x : (u.baseChange F).ker) : F ⊗[R] M) =
      u.ker.subtype.baseChange F x := rfl

theorem flatBaseChangeKerEquiv_natural (u a : M →ₗ[R] M)
    (ha : u.ker ≤ u.ker.comap a)
    (haF : (u.baseChange F).ker ≤ (u.baseChange F).ker.comap (a.baseChange F)) :
    (flatBaseChangeKerEquiv F u).toLinearMap.comp ((a.restrict ha).baseChange F) =
      ((a.baseChange F).restrict haF).comp (flatBaseChangeKerEquiv F u).toLinearMap := by
  have hs : u.ker.subtype.comp (a.restrict ha) = a.comp u.ker.subtype := rfl
  have h := congrArg (fun b : ↥u.ker →ₗ[R] M => b.baseChange F) hs
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((flatBaseChangeKerEquiv F u ((a.restrict ha).baseChange F x) : (u.baseChange F).ker) :
    F ⊗[R] M) = a.baseChange F
      ((flatBaseChangeKerEquiv F u x : (u.baseChange F).ker) : F ⊗[R] M)
  rw [flatBaseChangeKerEquiv_coe, flatBaseChangeKerEquiv_coe]
  exact DFunLike.congr_fun h x

theorem fractionField_flat_for_tateKernel {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] : Module.Flat R F :=
  IsLocalization.flat F (nonZeroDivisors R)

end DotTwoMerel

end Src_DotTwoFlatBaseChangeTateKernelDraft

section Src_DotTwoImageNYLL11

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace IsIrreducible_topologicalKrullDim_add_one_le_of_isClosed_of_ne

open Set Order TopologicalSpace Topology

universe u

namespace P2mDim

variable {X : Type u} [TopologicalSpace X] {Y Z : Set X}

def topIC (hZ : IsIrreducible Z) : IrreducibleCloseds Z where
  carrier := univ
  isIrreducible' := by
    have : IrreducibleSpace Z := Subtype.irreducibleSpace hZ
    exact IrreducibleSpace.isIrreducible_univ Z
  isClosed' := isClosed_univ

def push (hYZ : Y ⊆ Z) : IrreducibleCloseds Y → IrreducibleCloseds Z :=
  IrreducibleCloseds.map (inclusion hYZ) (continuous_inclusion hYZ)

theorem push_strictMono (hYZ : Y ⊆ Z) : StrictMono (push (X := X) hYZ) :=
  IrreducibleCloseds.map_strictMono_of_isInducing (IsEmbedding.inclusion hYZ).isInducing

theorem coe_push_subset (hYZ : Y ⊆ Z) (hY : IsClosed Y) (s : IrreducibleCloseds Y) :
    ((push hYZ s : IrreducibleCloseds Z) : Set Z) ⊆ (Subtype.val ⁻¹' Y : Set Z) := by
  change closure (inclusion hYZ '' (s : Set Y)) ⊆ _
  refine closure_minimal ?_ (hY.preimage continuous_subtype_val)
  rintro _ ⟨y, _, rfl⟩
  exact y.2

theorem push_lt_top (hZ : IsIrreducible Z) (hYZ : Y ⊆ Z) (hY : IsClosed Y) (hne : Y ≠ Z)
    (s : IrreducibleCloseds Y) : push hYZ s < topIC hZ := by
  refine lt_of_le_of_ne (fun _ _ => trivial) fun h => hne ?_
  refine subset_antisymm hYZ fun z hz => ?_
  have hmem : (⟨z, hz⟩ : Z) ∈ ((push hYZ s : IrreducibleCloseds Z) : Set Z) := by
    rw [h]; trivial
  exact coe_push_subset hYZ hY s hmem

theorem main (hZ : IsIrreducible Z) (hY : IsClosed Y) (hYZ : Y ⊆ Z) (hne : Y ≠ Z) :
    topologicalKrullDim Y + 1 ≤ topologicalKrullDim Z := by
  unfold topologicalKrullDim
  cases isEmpty_or_nonempty (IrreducibleCloseds Y) with
  | inl h =>
    rw [krullDim_eq_bot]
    exact bot_le
  | inr h =>
    rw [← krullDim_WithTop]
    let g : WithTop (IrreducibleCloseds Y) → IrreducibleCloseds Z :=
      fun a => WithTop.recTopCoe (topIC hZ) (fun s => push hYZ s) a
    refine krullDim_le_of_strictMono g fun a b hab => ?_
    induction a using WithTop.recTopCoe with
    | top => exact absurd hab (not_top_lt)
    | coe s =>
      induction b using WithTop.recTopCoe with
      | top => exact push_lt_top hZ hYZ hY hne s
      | coe t => exact push_strictMono hYZ (WithTop.coe_lt_coe.mp hab)

end P2mDim

end IsIrreducible_topologicalKrullDim_add_one_le_of_isClosed_of_ne
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.IsIrreducible_topologicalKrullDim_add_one_le_of_isClosed_of_ne
open Set Order TopologicalSpace Topology
universe u
theorem IsIrreducible.topologicalKrullDim_add_one_le_of_isClosed_of_ne
    {X : Type u} [TopologicalSpace X] {Y Z : Set X}
    (hZ : IsIrreducible Z) (hY : IsClosed Y) (hYZ : Y ⊆ Z) (hne : Y ≠ Z) :
    topologicalKrullDim Y + 1 ≤ topologicalKrullDim Z :=
  P2mDim.main hZ hY hYZ hne
end
end ProofImplementation

end Src_DotTwoImageNYLL11

section Src_DotTwoNYLLUFD06

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Module_exists_mem_maximalIdeal_isSMulRegular_isSMulRegular

end Module_exists_mem_maximalIdeal_isSMulRegular_isSMulRegular
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_exists_mem_maximalIdeal_isSMulRegular_isSMulRegular
theorem Module.exists_mem_maximalIdeal_isSMulRegular_isSMulRegular
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (N₁ N₂ : Type*) [AddCommGroup N₁] [Module R N₁] [Module.Finite R N₁]
    [AddCommGroup N₂] [Module R N₂] [Module.Finite R N₂]
    (h₁ : ¬ IsAssociatedPrime (IsLocalRing.maximalIdeal R) N₁)
    (h₂ : ¬ IsAssociatedPrime (IsLocalRing.maximalIdeal R) N₂) :
    ∃ z ∈ IsLocalRing.maximalIdeal R, IsSMulRegular N₁ z ∧ IsSMulRegular N₂ z := by
  by_contra hcon
  have hsub : (IsLocalRing.maximalIdeal R : Set R) ⊆
      ⋃ p ∈ (associatedPrimes R N₁ ∪ associatedPrimes R N₂ : Set (Ideal R)), (p : Set R) := by
    intro z hz
    rw [Set.biUnion_union]
    by_cases hreg : IsSMulRegular N₁ z
    · refine Set.mem_union_right _ ?_
      rw [biUnion_associatedPrimes_eq_compl_regular R N₂]
      exact fun hreg2 => hcon ⟨z, hz, hreg, hreg2⟩
    · refine Set.mem_union_left _ ?_
      rw [biUnion_associatedPrimes_eq_compl_regular R N₁]
      exact hreg
  have hfin : (associatedPrimes R N₁ ∪ associatedPrimes R N₂).Finite :=
    (associatedPrimes.finite R N₁).union (associatedPrimes.finite R N₂)
  have hprime : ∀ p ∈ (associatedPrimes R N₁ ∪ associatedPrimes R N₂),
      p ≠ (⊥ : Ideal R) → p ≠ (⊥ : Ideal R) → (id p).IsPrime := by
    rintro p (hp | hp) - -
    · exact hp.isPrime
    · exact hp.isPrime
  obtain ⟨p, hpmem, hple⟩ := (Ideal.subset_union_prime_finite hfin (f := id)
    (I := IsLocalRing.maximalIdeal R) ⊥ ⊥ hprime).mp (by simpa using hsub)
  have hpprime : p.IsPrime := by
    rcases hpmem with hp | hp
    · exact hp.isPrime
    · exact hp.isPrime
  have hpeq : p = IsLocalRing.maximalIdeal R :=
    le_antisymm (IsLocalRing.le_maximalIdeal hpprime.ne_top) hple
  rw [hpeq] at hpmem
  rcases hpmem with hp | hp
  · exact h₁ hp
  · exact h₂ hp
end
end ProofImplementation

end Src_DotTwoNYLLUFD06

section Src_DotTwoNativeExactKernelFactorDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.NativeExactKernelFactorDraft
noncomputable section
universe u


theorem exists_native_factor_of_unit_on_kernel
    {S : Scheme.{u}} {A G B Y : (CommGrp (Over (S)))}
    (i : A.X ⟶ G.X) (q : G.X ⟶ B.X) (f : G.X ⟶ Y.X)
    [IsMonHom q] [IsMonHom f] [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
    (hker : ∀ (T : Over S) (x : T ⟶ G.X), x ≫ q = (1 : T ⟶ B.X) →
      ∃ z : T ⟶ A.X, z ≫ i = x)
    (hi : i ≫ f = (1 : A.X ⟶ Y.X)) :
    ∃ j : B.X.left ⟶ Y.X.left, q.left ≫ j = f.left ∧
      j ≫ Y.X.hom = B.X.hom := by
  have heq {T : Over S} (x y : T ⟶ G.X) (e : x ≫ q = y ≫ q) :
      x ≫ f = y ≫ f := by
    have h : (x / y) ≫ q = 1 := by
      rw [GrpObj.div_comp, e]
      exact div_eq_one.mpr rfl
    obtain ⟨z, hz⟩ := hker T (x / y) h
    have hh : (x / y) ≫ f = 1 := by
      rw [← hz, Category.assoc, hi, MonObj.comp_one]
    rw [GrpObj.div_comp] at hh
    exact div_eq_one.mp hh
  have hcondition {T : Scheme.{u}} (x y : T ⟶ G.X.left)
      (e : x ≫ q.left = y ≫ q.left) : x ≫ f.left = y ≫ f.left := by
    have exy : y ≫ G.X.hom = x ≫ G.X.hom := by
      have ee := congrArg (fun v : T ⟶ B.X.left => v ≫ B.X.hom) e.symm
      rwa [Category.assoc, Category.assoc, Over.w q] at ee
    let T' := Over.mk (x ≫ G.X.hom)
    let x' : T' ⟶ G.X := Over.homMk x rfl
    let y' : T' ⟶ G.X := Over.homMk y exy
    have e' : x' ≫ q = y' ≫ q := by
      apply Over.OverMorphism.ext
      exact e
    exact congrArg (fun v : T' ⟶ Y.X => v.left) (heq x' y' e')
  let j := EffectiveEpi.desc q.left f.left hcondition
  have hfac : q.left ≫ j = f.left := EffectiveEpi.fac q.left f.left hcondition
  refine ⟨j, hfac, ?_⟩
  apply (cancel_epi q.left).mp
  rw [← Category.assoc, hfac, Over.w f, Over.w q]

end
end DotTwoMerel.NativeExactKernelFactorDraft

end Src_DotTwoNativeExactKernelFactorDraft

section Src_DotTwoNeronPort051

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

def IsFrameOn (s : Γ(M, U)) (V : X.Opens) : Prop :=
  ∀ ⦃W : X.Opens⦄ (hWU : W ≤ U), W ≤ V →
    Function.Bijective fun g : Γ(X, W) => g • (M.presheaf.map (homOfLE hWU).op s : Γ(M, W))

namespace IsFrameOn

variable {s : Γ(M, U)} {V : X.Opens}

lemma bijective (h : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) :
    Function.Bijective fun g : Γ(X, W) => g • (M.presheaf.map (homOfLE hWU).op s : Γ(M, W)) :=
  h hWU hWV

lemma mono (h : IsFrameOn s V) {V' : X.Opens} (hV' : V' ≤ V) : IsFrameOn s V' :=
  fun _ hWU hWV' => h hWU (hWV'.trans hV')

lemma of_inf (h : IsFrameOn s (V ⊓ U)) : IsFrameOn s V :=
  fun _ hWU hWV => h hWU (le_inf hWV hWU)

lemma inf_iff : IsFrameOn s (V ⊓ U) ↔ IsFrameOn s V :=
  ⟨of_inf, fun h => h.mono inf_le_left⟩

lemma map (h : IsFrameOn s V) {U' : X.Opens} (i : U' ⟶ U) :
    IsFrameOn (M.presheaf.map i.op s) V := by
  intro W hWU' hWV
  have e : M.presheaf.map (homOfLE hWU').op (M.presheaf.map i.op s) =
      M.presheaf.map (homOfLE (hWU'.trans i.le)).op s := by
    rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
    rfl
  simp only [e]
  exact h (hWU'.trans i.le) hWV

lemma existsUnique (h : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) (x : Γ(M, W)) :
    ∃! g : Γ(X, W), g • M.presheaf.map (homOfLE hWU).op s = x :=
  (Function.bijective_iff_existsUnique _).1 (h hWU hWV) x

lemma smul_eq_zero_iff (h : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) (g : Γ(X, W)) :
    g • M.presheaf.map (homOfLE hWU).op s = 0 ↔ g = 0 := by
  constructor
  · intro hg
    apply (h hWU hWV).1
    change g • M.presheaf.map (homOfLE hWU).op s = (0 : Γ(X, W)) • M.presheaf.map (homOfLE hWU).op s
    rw [hg, zero_smul]
  · rintro rfl
    exact zero_smul _ _

end IsFrameOn

lemma IsFrameOn.map_iso {N : X.Modules} {s : Γ(M, U)} {V : X.Opens} (h : IsFrameOn s V) (e : M ≅ N)
  :
    IsFrameOn (e.hom.app U s) V := by
  intro W hWU hWV
  have nat : N.presheaf.map (homOfLE hWU).op (e.hom.app U s) =
      e.hom.app W (M.presheaf.map (homOfLE hWU).op s) := by
    have := (e.hom.mapPresheaf).naturality (homOfLE hWU).op
    exact (congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M, U) → Γ(N, W))) this) s).symm
  simp only [nat]
  have hb : Function.Bijective (e.hom.app W : Γ(M, W) → Γ(N, W)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨e.inv.app W, fun x => ?_, fun y => ?_⟩
    · change (e.hom.app W ≫ e.inv.app W) x = x
      rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
    · change (e.inv.app W ≫ e.hom.app W) y = y
      rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  have : (fun g : Γ(X, W) => g • e.hom.app W (M.presheaf.map (homOfLE hWU).op s)) =
      (e.hom.app W) ∘ fun g : Γ(X, W) => g • M.presheaf.map (homOfLE hWU).op s := by
    funext g
    simp only [Function.comp_apply, Scheme.Modules.Hom.app_smul]
  rw [this]
  exact hb.comp (h hWU hWV)

end AlgebraicGeometry.Scheme.Modules

end Src_DotTwoNeronPort051

section Src_DotTwoNeronPort052

noncomputable section

open scoped TensorProduct

universe u v w

namespace CoherentBaseChange

structure TwoTermComplex (R : Type u) [CommRing R] where

  C0 : Type v

  [C0_addCommGroup : AddCommGroup C0]

  [C0_module : Module R C0]

  [C0_finite : Module.Finite R C0]

  [C0_free : Module.Free R C0]

  C1 : Type v

  [C1_addCommGroup : AddCommGroup C1]

  [C1_module : Module R C1]

  [C1_finite : Module.Finite R C1]

  [C1_free : Module.Free R C1]

  d : C0 →ₗ[R] C1

instance TwoTermComplex.s4inst0 {R : Type u} [CommRing R] (T : TwoTermComplex.{u, v} R) :
    AddCommGroup T.C0 := T.C0_addCommGroup

instance TwoTermComplex.s4inst1 {R : Type u} [CommRing R] (T : TwoTermComplex.{u, v} R) :
    Module R T.C0 := T.C0_module

instance TwoTermComplex.s4inst2 {R : Type u} [CommRing R] (T : TwoTermComplex.{u, v} R) :
    Module.Finite R T.C0 := T.C0_finite

instance TwoTermComplex.s4inst3 {R : Type u} [CommRing R] (T : TwoTermComplex.{u, v} R) :
    Module.Free R T.C0 := T.C0_free

instance TwoTermComplex.s4inst4 {R : Type u} [CommRing R] (T : TwoTermComplex.{u, v} R) :
    AddCommGroup T.C1 := T.C1_addCommGroup

instance TwoTermComplex.s4inst5 {R : Type u} [CommRing R] (T : TwoTermComplex.{u, v} R) :
    Module R T.C1 := T.C1_module

instance TwoTermComplex.s4inst6 {R : Type u} [CommRing R] (T : TwoTermComplex.{u, v} R) :
    Module.Finite R T.C1 := T.C1_finite

instance TwoTermComplex.s4inst7 {R : Type u} [CommRing R] (T : TwoTermComplex.{u, v} R) :
    Module.Free R T.C1 := T.C1_free

namespace TwoTermComplex

variable {R : Type u} [CommRing R] (G : TwoTermComplex.{u, v} R)

def fibreH0 (𝔭 : PrimeSpectrum R) : ℕ :=
  Module.finrank 𝔭.asIdeal.ResidueField
    (LinearMap.ker (G.d.baseChange 𝔭.asIdeal.ResidueField))

def fibreH1 (𝔭 : PrimeSpectrum R) : ℕ :=
  Module.finrank 𝔭.asIdeal.ResidueField
    ((𝔭.asIdeal.ResidueField ⊗[R] G.C1) ⧸ LinearMap.range (G.d.baseChange 𝔭.asIdeal.ResidueField))

def chi : ℤ :=
  (Module.finrank R G.C0 : ℤ) - (Module.finrank R G.C1 : ℤ)

abbrev H0 (A : Type w) [CommRing A] [Algebra R A] : Submodule A (A ⊗[R] G.C0) :=
  LinearMap.ker (G.d.baseChange A)

def kerBaseChangeHom (A : Type w) [CommRing A] [Algebra R A] :
    A ⊗[R] (LinearMap.ker G.d) →ₗ[A] G.H0 A :=
  ((LinearMap.ker G.d).subtype.baseChange A).codRestrict (LinearMap.ker (G.d.baseChange A))
    (fun x => by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have h : G.d ∘ₗ (LinearMap.ker G.d).subtype = 0 := by
        ext ⟨y, hy⟩
        exact hy
      rw [h, LinearMap.baseChange_zero, LinearMap.zero_apply])

theorem kerBaseChangeHom_apply_coe (A : Type w) [CommRing A] [Algebra R A]
    (x : A ⊗[R] (LinearMap.ker G.d)) :
    (G.kerBaseChangeHom A x : A ⊗[R] G.C0) = (LinearMap.ker G.d).subtype.baseChange A x :=
  rfl

end TwoTermComplex

end CoherentBaseChange

end

end Src_DotTwoNeronPort052

section Src_DotTwoNeronPort057

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SheafOfModules

open Opposite

variable {X : Scheme.{u}} (M : SheafOfModules.{u} X.ringCatSheaf)

noncomputable def topSection (s : M.val.obj (op ⊤)) : M.sections :=
  PresheafOfModules.sectionsMk (fun W => M.val.map W.unop.leTop.op s)
    (fun {V _} f =>
      (M.val.map_comp_apply V.unop.leTop.op f s).symm.trans
        (M.val.congr_map_apply (Subsingleton.elim _ _) s))

theorem topSection_top (s : M.val.obj (op ⊤)) : (M.topSection s).val (op ⊤) = s := by
  change M.val.presheaf.map (𝟙 (op ⊤)) s = s
  rw [M.val.presheaf.map_id]
  rfl

end SheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

theorem eq_of_forall_map_homOfLE_eq_and_exists_of_compatible
    {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (U : ι → X.Opens) (V : X.Opens)
    (hUV : ∀ i, U i ≤ V) (hV : V ≤ ⨆ i, U i) :
    (∀ s t : Γ(M, V),
        (∀ i, M.presheaf.map (homOfLE (hUV i)).op s =
          M.presheaf.map (homOfLE (hUV i)).op t) → s = t) ∧
      (∀ v : ∀ i, Γ(M, U i),
        (∀ i j, M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (v i) =
            M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (v j)) →
          ∃ s : Γ(M, V), ∀ i, M.presheaf.map (homOfLE (hUV i)).op s = v i) := by
  let F : TopCat.Sheaf Ab X.carrier := ⟨M.val.presheaf, M.isSheaf⟩
  constructor
  · intro s t h
    exact TopCat.Sheaf.eq_of_locally_eq' F U V (fun i => homOfLE (hUV i)) hV s t h
  · intro v hv
    obtain ⟨s, hs, -⟩ :=
      TopCat.Sheaf.existsUnique_gluing' F U V (fun i => homOfLE (hUV i)) hV v (fun i j => hv i j)
    exact ⟨s, hs⟩

end AlgebraicGeometry.Scheme.Modules

end Src_DotTwoNeronPort057

section Src_DotTwoNeronPort070

universe u

open RingTheory
open scoped Pointwise

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem ringKrullDim_quotSMulTop_add_one_of_forall_minimalPrimes_notMem
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R := by
  rw [← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
  refine Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    ?_ hx
  intro p hp
  refine hxmin p ?_
  rwa [Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R R)] at hp

theorem ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have hkey : ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R :=
    ringKrullDim_quotSMulTop_add_one_of_forall_minimalPrimes_notMem hx hxmin
  have hspan : Ideal.span {x} = x • (⊤ : Ideal R) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq R hspan).toRingEquiv]
  exact hkey

end IsLocalRing

end Src_DotTwoNeronPort070

section Src_DotTwoNeronPort101

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_quotient_baseChange_of_finiteLocallyFree_of_isPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

end Scheme_quotient_baseChange_of_finiteLocallyFree_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_quotient_baseChange_of_finiteLocallyFree_of_isPullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
theorem AlgebraicGeometry.Scheme.quotient_baseChange_of_finiteLocallyFree_of_isPullback
    {X R Y X' R' Y' : Scheme.{u}} {s t : R ⟶ X} {p : X ⟶ Y}
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [Surjective p]
    (hR : IsPullback s t p p)
    {g : Y' ⟶ Y} {p' : X' ⟶ Y'} {gX : X' ⟶ X} (hX : IsPullback gX p' p g)
    {s' t' : R' ⟶ X'} {gR : R' ⟶ R} (hsq : IsPullback gR s' s gX) (htq : gR ≫ t = t' ≫ gX)
    (w' : s' ≫ p' = t' ≫ p') :
    IsFinite p' ∧ Flat p' ∧ LocallyOfFinitePresentation p' ∧ Surjective p' ∧
      IsPullback s' t' p' p' ∧ Nonempty (IsColimit (Cofork.ofπ p' w')) := by
  have : IsFinite p' := MorphismProperty.of_isPullback (P := @IsFinite) hX inferInstance
  have : Flat p' := MorphismProperty.of_isPullback (P := @Flat) hX inferInstance
  have : LocallyOfFinitePresentation p' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hX inferInstance
  have : Surjective p' := MorphismProperty.of_isPullback (P := @Surjective) hX inferInstance
  have hker : IsPullback s' t' p' p' := by
    refine IsPullback.of_isLimit' ⟨w'⟩ (PullbackCone.IsLimit.mk _ (fun c => ?_) (fun c => ?_)
      (fun c => ?_) (fun c m hm₁ hm₂ => ?_))
    · refine hsq.lift (hR.lift (c.fst ≫ gX) (c.snd ≫ gX) ?_) c.fst ?_
      · rw [Category.assoc, Category.assoc, hX.w, ← Category.assoc, ← Category.assoc, c.condition]
      · rw [IsPullback.lift_fst]
    · exact hsq.lift_snd _ _ _
    · apply hX.hom_ext
      · rw [Category.assoc, ← htq, ← Category.assoc, hsq.lift_fst, hR.lift_snd]
      · rw [Category.assoc, ← w', ← Category.assoc, hsq.lift_snd, c.condition]
    · apply hsq.hom_ext
      · rw [hsq.lift_fst]
        apply hR.hom_ext
        · rw [IsPullback.lift_fst, Category.assoc, hsq.w, ← Category.assoc, hm₁]
        · rw [IsPullback.lift_snd, Category.assoc, htq, ← Category.assoc, hm₂]
      · rw [hsq.lift_snd]
        exact hm₁
  have hk : IsKernelPair p' s' t' := hker
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hker, ⟨?_⟩⟩
  exact hk.toCoequalizer (regularEpiOfEffectiveEpi p')
end
end ProofImplementation

end Src_DotTwoNeronPort101

section Src_DotTwoNeronPort106

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs
open Algebra
namespace Algebra_FormallyEtale_of_formallySmooth_of_bijective_mapBaseChange

open KaehlerDifferential
open TensorProduct
open Algebra.TensorProduct

universe u

namespace R1NeronObjE1

section algebra

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

theorem subsingleton_kaehler_of_surjective
    (h : Function.Surjective (KaehlerDifferential.mapBaseChange R S T)) :
    Subsingleton Ω[T⁄S] := by
  have hex := KaehlerDifferential.exact_mapBaseChange_map R S T
  have hsurj := KaehlerDifferential.map_surjective R S T
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  have ha : KaehlerDifferential.map R S T T a' = 0 := by
    obtain ⟨x, rfl⟩ := h a'
    exact hex.apply_apply_eq_zero x
  have hb : KaehlerDifferential.map R S T T b' = 0 := by
    obtain ⟨x, rfl⟩ := h b'
    exact hex.apply_apply_eq_zero x
  rw [ha, hb]

theorem formallyEtale_of_formallySmooth_of_bijective [Algebra.FormallySmooth R T]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  have hΩ : Subsingleton Ω[T⁄S] := subsingleton_kaehler_of_surjective h.2
  have : Algebra.FormallyUnramified S T := ⟨hΩ⟩
  have hδ : ∀ x, Algebra.H1Cotangent.δ R S T x = 0 := by
    intro x
    have hex := Algebra.H1Cotangent.exact_δ_mapBaseChange R S T
    have hmem : Algebra.H1Cotangent.δ R S T x ∈
        LinearMap.ker (KaehlerDifferential.mapBaseChange R S T) := by
      rw [LinearMap.mem_ker]
      exact hex.apply_apply_eq_zero x
    rwa [LinearMap.ker_eq_bot.mpr h.1, Submodule.mem_bot] at hmem
  have hH1 : Subsingleton (Algebra.H1Cotangent S T) := by
    refine ⟨fun a b => ?_⟩
    have hex := Algebra.H1Cotangent.exact_map_δ R S T
    have ha : a ∈ Set.range (Algebra.H1Cotangent.map R S T T) := (hex a).mp (hδ a)
    have hb : b ∈ Set.range (Algebra.H1Cotangent.map R S T T) := (hex b).mp (hδ b)
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    rw [Subsingleton.elim a' b']
  have : Module.Projective T Ω[T⁄S] := Module.Projective.of_free
  have : Algebra.FormallySmooth S T := ⟨inferInstance, hH1⟩
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

end algebra

end R1NeronObjE1

end Algebra_FormallyEtale_of_formallySmooth_of_bijective_mapBaseChange
end Proofs
end Algebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.Algebra AlgebraicCurves.Foundations.Algebra.Proofs AlgebraicCurves.Foundations.Algebra.Proofs.Algebra_FormallyEtale_of_formallySmooth_of_bijective_mapBaseChange
open KaehlerDifferential
open Algebra
open TensorProduct
open Algebra.TensorProduct
universe u
theorem Algebra.FormallyEtale.of_formallySmooth_of_bijective_mapBaseChange
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) :
    Algebra.FormallyEtale S T :=
  R1NeronObjE1.formallyEtale_of_formallySmooth_of_bijective (R := R) h
end
end ProofImplementation

end Src_DotTwoNeronPort106

section Src_DotTwoNeronPort129

open TensorProduct PrimeSpectrum

theorem PrimeSpectrum.exists_ideal_range_comap_of_flat_of_finitePresentation
    {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀] [Algebra A₀ B₀]
    [Module.Flat A₀ B₀] [Algebra.FinitePresentation A₀ B₀] :
    ∃ 𝔞 : Ideal A₀, ∀ p : PrimeSpectrum A₀,
      p ∈ Set.range (comap (algebraMap A₀ B₀)) ↔ ¬ 𝔞 ≤ p.asIdeal := by
  have hopen : IsOpen (Set.range (comap (algebraMap A₀ B₀))) :=
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation).isOpen_range
  obtain ⟨𝔞, h𝔞⟩ := (isClosed_iff_zeroLocus_ideal _).mp hopen.isClosed_compl
  refine ⟨𝔞, fun p ↦ ?_⟩
  have hmem : p ∈ (Set.range (comap (algebraMap A₀ B₀)))ᶜ ↔ 𝔞 ≤ p.asIdeal := by
    rw [h𝔞, mem_zeroLocus, SetLike.coe_subset_coe]
  rw [← hmem, Set.mem_compl_iff, not_not]

theorem Module.Flat.faithfullyFlat_baseChange_of_map_eq_top
    {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀] [Algebra A₀ B₀]
    [Module.Flat A₀ B₀] (𝔞 : Ideal A₀)
    (h𝔞 : ∀ p : PrimeSpectrum A₀, ¬ 𝔞 ≤ p.asIdeal →
      p ∈ Set.range (comap (algebraMap A₀ B₀)))
    (A' : Type*) [CommRing A'] [Algebra A₀ A'] (htop : 𝔞.map (algebraMap A₀ A') = ⊤) :
    Module.FaithfullyFlat A' (A' ⊗[A₀] B₀) := by
  refine Module.FaithfullyFlat.of_comap_surjective fun q ↦ ?_
  let p : PrimeSpectrum A₀ := comap (algebraMap A₀ A') q
  have hp : p ∈ Set.range (comap (algebraMap A₀ B₀)) := by
    refine h𝔞 p fun hle ↦ q.2.ne_top ?_
    rw [eq_top_iff, ← htop, Ideal.map_le_iff_le_comap]
    exact hle
  rw [← Set.mem_range, ← nontrivial_iff_mem_rangeComap]
  let k := p.asIdeal.ResidueField
  let K := q.asIdeal.ResidueField
  have : Nontrivial (k ⊗[A₀] B₀) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap p).mpr hp
  let φ : k →ₐ[A₀] K :=
    Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId A₀ A') rfl
  let : Algebra k K := φ.toRingHom.toAlgebra
  have : IsScalarTower A₀ k K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let e₁ : K ⊗[A'] (A' ⊗[A₀] B₀) ≃ₗ[K] K ⊗[A₀] B₀ :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A₀ A' K K B₀
  let e₂ : K ⊗[k] (k ⊗[A₀] B₀) ≃ₗ[K] K ⊗[A₀] B₀ :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A₀ k K K B₀
  have : Nontrivial (K ⊗[k] (k ⊗[A₀] B₀)) :=
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right
      (R := k) (M := K) (N := k ⊗[A₀] B₀)).mpr inferInstance
  exact (e₂.toEquiv.trans e₁.symm.toEquiv).symm.nontrivial

end Src_DotTwoNeronPort129

section Src_DotTwoNeronPort138

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
open AlgebraicGeometry
namespace Smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact

universe u

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MorphismProperty

namespace AlgebraicGeometry

theorem desc_smooth_descendsAlong :
    DescendsAlong ((fun {X Y : Scheme.{u}} (h : X ⟶ Y) => Smooth h) : MorphismProperty Scheme.{u})
      ((fun {X Y : Scheme.{u}} (h : X ⟶ Y) => Surjective h) ⊓ (fun {X Y : Scheme.{u}} (h : X ⟶ Y)
        => Flat h) ⊓ (fun {X Y : Scheme.{u}} (h : X ⟶ Y) => QuasiCompact h)) := by
  have : MorphismProperty.IsStableUnderBaseChange
      (fun {X Y : Scheme.{u}} (h : X ⟶ Y) => Smooth h) :=
    smooth_isStableUnderBaseChange
  exact HasRingHomProperty.descendsAlong_flat
    (P := fun {X Y : Scheme.{u}} (h : X ⟶ Y) => Smooth h)
    (Q := RingHom.Smooth) RingHom.Smooth.codescendsAlong_faithfullyFlat

end AlgebraicGeometry

end Smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact
universe u
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MorphismProperty
open CategoryTheory CategoryTheory.MorphismProperty AlgebraicGeometry
  AlgebraicGeometry in
theorem AlgebraicGeometry.Smooth.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong ((fun {X Y : Scheme.{u}} (h : X ⟶ Y) => Smooth h) : MorphismProperty Scheme.{u})
      ((fun {X Y : Scheme.{u}} (h : X ⟶ Y) => Surjective h) ⊓ (fun {X Y : Scheme.{u}} (h : X ⟶ Y)
        => Flat h) ⊓ (fun {X Y : Scheme.{u}} (h : X ⟶ Y) => QuasiCompact h)) :=
  AlgebraicGeometry.desc_smooth_descendsAlong
end
end ProofImplementation

end Src_DotTwoNeronPort138

section Src_DotTwoNeronPort167

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_unit_app_of_le_opensRange

universe u

open CategoryTheory AlgebraicGeometry Opposite AlgebraicGeometry.Scheme.Modules

end Scheme_Modules_bijective_unit_app_of_le_opensRange
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_unit_app_of_le_opensRange
universe u
open CategoryTheory AlgebraicGeometry Opposite AlgebraicGeometry.Scheme.Modules
theorem AlgebraicGeometry.Scheme.Modules.bijective_unit_app_of_le_opensRange
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (N : X.Modules)
    (V : X.Opens) (hV : V ≤ j.opensRange) :
    Function.Bijective (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N).app V) := by
  have hfac := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction j)
      (pullbackPushforwardAdjunction j) N
  have hfac' := congrArg (fun t => Hom.app t V) hfac.symm
  have heq : j ''ᵁ j ⁻¹ᵁ V = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hV]
  have h2 : (homOfLE (j.image_preimage_le V)).op = eqToHom (congrArg op heq.symm) :=
      Subsingleton.elim _ _
  have hiso1 : IsIso (N.presheaf.map (homOfLE (j.image_preimage_le V)).op) := by
    rw [h2]
    exact Functor.map_isIso N.presheaf (eqToHom (congrArg op heq.symm))
  have hiso2 : IsIso ((((restrictAdjunction j).leftAdjointUniq (pullbackPushforwardAdjunction
      j)).hom.app N).app
      (j ⁻¹ᵁ V)) := inferInstance
  have hiso := @IsIso.comp_isIso _ _ _ _ _ _ _ hiso1 hiso2
  rw [← ConcreteCategory.isIso_iff_bijective]
  revert hiso
  refine fun hiso => ?_
  rw [hfac']
  exact hiso
end
end ProofImplementation

end Src_DotTwoNeronPort167

section Src_DotTwoNeronPort169

universe u

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AlgebraicGeometry

structure Scheme.Modules.IsInvertible {X : Scheme.{u}} (M : X.Modules) : Prop where

  exists_trivialization : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

instance Scheme.Hom.opensMapFinal {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (TopologicalSpace.Opens.map f.base).Final :=
  CategoryTheory.final_of_representablyFlat _

def Scheme.Modules.pullbackUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  let : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  let : (TopologicalSpace.Opens.map f.base).Final := Scheme.Hom.opensMapFinal f
  let makeUnitIso {C D : Type u} [Category.{u} C] [Category.{u} D]
      {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
      {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
      [Functor.IsContinuous F J K]
      (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
      [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] [F.Final] :
      (SheafOfModules.pullback φ).obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
    asIso (SheafOfModules.pullbackObjUnitToUnit φ)
  exact makeUnitIso f.toRingCatSheafHom

theorem Scheme.Modules.isInvertible_unit (X : Scheme.{u}) :
    Scheme.Modules.IsInvertible (SheafOfModules.unit X.ringCatSheaf) :=
  ⟨fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.pullbackUnitIso _⟩⟩⟩

theorem Scheme.Modules.IsInvertible.pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules}
    (hL : Scheme.Modules.IsInvertible L) :
    Scheme.Modules.IsInvertible ((Scheme.Modules.pullback f).obj L) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hyU, ⟨eU⟩⟩ := hL.1 (f.base x)
  refine ⟨f ⁻¹ᵁ U, hyU, ⟨?_⟩⟩
  have hfact : (f ⁻¹ᵁ U).ι ≫ f = (f ∣_ U) ≫ U.ι := (morphismRestrict_ι f U).symm
  exact
    (Scheme.Modules.pullbackComp _ _).app L ≪≫
    (Scheme.Modules.pullbackCongr hfact).app L ≪≫
    ((Scheme.Modules.pullbackComp _ _).app L).symm ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso eU ≪≫
    Scheme.Modules.pullbackUnitIso (f ∣_ U)

end AlgebraicGeometry

end

end Src_DotTwoNeronPort169

section Src_DotTwoNeronPort178

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_unit_app_comp_pullbackComp_inv

universe u

open CategoryTheory AlgebraicGeometry Opposite AlgebraicGeometry.Scheme.Modules

end Scheme_Modules_unit_app_comp_pullbackComp_inv
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_unit_app_comp_pullbackComp_inv
universe u
open CategoryTheory AlgebraicGeometry Opposite AlgebraicGeometry.Scheme.Modules
theorem AlgebraicGeometry.Scheme.Modules.unit_app_comp_pullbackComp_inv
    {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).unit.app M).app U ≫
        ((Scheme.Modules.pullbackComp g f).inv.app M).app ((g ≫ f) ⁻¹ᵁ U) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
          ((Scheme.Modules.pullback f).obj M)).app (f ⁻¹ᵁ U) := by
  have h := unit_conjugateEquiv ((pullbackPushforwardAdjunction f).comp
      (pullbackPushforwardAdjunction g))
    (pullbackPushforwardAdjunction (g ≫ f)) (pullbackComp g f).inv M
  rw [conjugateEquiv_pullbackComp_inv] at h
  have h' := congrArg (fun t => Hom.app t U) h
  simp only [Hom.comp_app, Adjunction.comp_unit_app, pushforward_map_app,
      pushforwardComp_hom_app_app,
    Functor.comp_obj] at h'
  erw [Category.comp_id] at h'
  exact h'.symm
end
end ProofImplementation

end Src_DotTwoNeronPort178

section Src_DotTwoNeronPort205

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace Algebra
namespace IsPushout

theorem ker_algebraMap_eq_map_ker
    (R B C P : Type*) [CommRing R] [CommRing B] [CommRing C] [CommRing P]
    [Algebra R B] [Algebra R C] [Algebra B P] [Algebra C P] [Algebra R P]
    [IsScalarTower R B P] [IsScalarTower R C P] [Algebra.IsPushout R B C P]
    (hC : Function.Surjective (algebraMap R C)) :
    RingHom.ker (algebraMap B P) = (RingHom.ker (algebraMap R C)).map (algebraMap R B) := by
  let e : B ⊗[R] C ≃ₐ[B] P := Algebra.IsPushout.equiv R B C P
  have h1 : algebraMap B P = e.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := C)).toRingHom := by
    ext b
    exact (e.commutes b).symm
  rw [h1, RingHom.ker_comp_of_injective _ e.toRingEquiv.injective]
  let g : R →ₐ[R] C := Algebra.ofId R C
  have h2 : (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := C)).toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id R B) g).toRingHom.comp
        (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := R)).toRingHom := by
    exact congrArg AlgHom.toRingHom
      ((Algebra.TensorProduct.map_comp_includeLeft (AlgHom.id R B) g).trans
        (AlgHom.comp_id _)).symm
  have h3 : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id R B) g).toRingHom =
      (RingHom.ker (algebraMap R C)).map
        (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := R)).toRingHom := by
    exact Algebra.TensorProduct.lTensor_ker (A := B) g hC
  rw [h2, ← RingHom.comap_ker, h3]
  let r : B ⊗[R] R ≃ₐ[R] B := Algebra.TensorProduct.rid R R B
  have h4 : (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := R)).toRingHom =
      (r.toRingEquiv.symm : B →+* B ⊗[R] R) := by
    ext b
    exact (Algebra.TensorProduct.rid_symm_apply R R b).symm
  have h5 : (algebraMap R B) = (r.toRingEquiv : B ⊗[R] R →+* B).comp
      (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := R)).toRingHom := by
    ext x
    exact ((Algebra.TensorProduct.rid_tmul R x (1 : B)).trans
      ((Algebra.smul_def x (1 : B)).trans (mul_one _))).symm
  rw [h4, h5, ← Ideal.map_map, Ideal.comap_coe, Ideal.map_coe, Ideal.comap_symm]

end IsPushout
end Algebra

namespace CommRingCat

universe u

theorem ker_eq_map_ker_of_isPushout {R B C P : CommRingCat.{u}} {f : R ⟶ B} {g : R ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr)
    (hg : Function.Surjective g.hom) :
    RingHom.ker inl.hom = (RingHom.ker g.hom).map f.hom := by
  algebraize [f.hom, g.hom, inl.hom, inr.hom, inl.hom.comp f.hom]
  have hw : inl.hom.comp f.hom = inr.hom.comp g.hom := by
    simpa only [CommRingCat.hom_comp] using (congrArg (fun zq => (zq).hom) h.w)
  have : IsScalarTower R C P := .of_algebraMap_eq' hw
  have : Algebra.IsPushout R B C P := CommRingCat.isPushout_iff_isPushout.mp h
  exact Algebra.IsPushout.ker_algebraMap_eq_map_ker R B C P hg

end CommRingCat

end Src_DotTwoNeronPort205

section Src_DotTwoNeronPort214

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_isIntegral_subscheme_vanishingIdeal

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open AlgebraicGeometry.Scheme

namespace AlgebraicGeometry
namespace Scheme
namespace IntegralSubscheme
universe u
section IntegralSubscheme

variable {V : Scheme.{u}}

theorem isReduced_vanishingIdeal (Z : Closeds V) :
    IsReduced (IdealSheafData.vanishingIdeal Z).subscheme := by
  have hchart : ∀ U : V.affineOpens,
      IsReduced ((IdealSheafData.vanishingIdeal Z).subschemeCover.openCover.X U) := by
    intro U
    change IsReduced (Spec (CommRingCat.of
      (Γ(V, U.1) ⧸ (IdealSheafData.vanishingIdeal Z).ideal U)))
    rw [affine_isReduced_iff]
    have hrad : ((IdealSheafData.vanishingIdeal Z).ideal U).IsRadical := by
      rw [IdealSheafData.vanishingIdeal_ideal]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    constructor
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, hn⟩ := hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hrad ⟨n, hn⟩)
  have : ∀ U : (IdealSheafData.vanishingIdeal Z).subschemeCover.openCover.I₀,
      IsReduced ((IdealSheafData.vanishingIdeal Z).subschemeCover.openCover.X U) :=
    fun U => hchart U
  exact AlgebraicGeometry.IsReduced.of_openCover
    (X := (IdealSheafData.vanishingIdeal Z).subscheme)
    (IdealSheafData.vanishingIdeal Z).subschemeCover.openCover

theorem support_vanishingIdeal (Z : Closeds V) :
    (IdealSheafData.vanishingIdeal Z).support = Z := by
  exact SetLike.coe_injective (IdealSheafData.coe_support_vanishingIdeal Z)

theorem irreducible_vanishingIdeal (Z : Closeds V)
    (hZ : IsIrreducible (Z : Set V)) :
    IrreducibleSpace (IdealSheafData.vanishingIdeal Z).subscheme := by
  exact Subtype.irreducibleSpace hZ

theorem isIntegral_vanishingIdeal (Z : Closeds V)
    (hZ : IsIrreducible (Z : Set V)) :
    IsIntegral (IdealSheafData.vanishingIdeal Z).subscheme := by
  have := isReduced_vanishingIdeal Z
  have := irreducible_vanishingIdeal Z hZ
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end IntegralSubscheme
end AlgebraicGeometry.Scheme.IntegralSubscheme

universe u
end Scheme_isIntegral_subscheme_vanishingIdeal
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_isIntegral_subscheme_vanishingIdeal
open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open AlgebraicGeometry.Scheme
universe u
open AlgebraicGeometry Scheme_isIntegral_subscheme_vanishingIdeal.AlgebraicGeometry
    TopologicalSpace in
theorem AlgebraicGeometry.Scheme.isIntegral_subscheme_vanishingIdeal {V : Scheme.{u}} (Z
    : Closeds V) (hZ : IsIrreducible (Z : Set V)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
  AlgebraicGeometry.Scheme.IntegralSubscheme.isIntegral_vanishingIdeal Z hZ
end
end ProofImplementation

end Src_DotTwoNeronPort214

section Src_DotTwoNeronPort220

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Module_Finite_of_ker_le_range_of_isNoetherianRing

end Module_Finite_of_ker_le_range_of_isNoetherianRing
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_Finite_of_ker_le_range_of_isNoetherianRing
theorem Module.Finite.of_ker_le_range_of_isNoetherianRing {R : Type*} [CommRing R]
    [IsNoetherianRing R] {M N₁ N₂ : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [Module.Finite R N₁]
      [Module.Finite R N₂]
    (α : N₁ →ₗ[R] M) (β : M →ₗ[R] N₂) (h : LinearMap.ker β ≤ LinearMap.range α) : Module.Finite
      R M := by
  have hN₁ : Module.Finite R N₁ := inferInstance
  have hN₂ : Module.Finite R N₂ := inferInstance
  have : IsNoetherian R (LinearMap.range α) :=
    isNoetherian_of_fg_of_noetherian _ (LinearMap.range_eq_map α ▸ (Module.finite_def.mp hN₁).map _)
  have : IsNoetherian R N₂ := isNoetherian_of_isNoetherianRing_of_finite R N₂
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker β ?_ ?_⟩
  · rw [Submodule.map_top]; exact IsNoetherian.noetherian _
  · rw [top_inf_eq]
    have hcomap : ((LinearMap.ker β).comap (LinearMap.range α).subtype).FG :=
      IsNoetherian.noetherian _
    have hmap := hcomap.map (LinearMap.range α).subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr h] at hmap
end
end ProofImplementation

end Src_DotTwoNeronPort220

section Src_DotTwoNeronPort292

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

theorem GeometricallyConnected.of_pullback_snd {X S S' : Scheme.{u}} (f : X ⟶ S) (σ : S' ⟶ S)
  [Surjective σ]
    [hgc : GeometricallyConnected (pullback.snd f σ)] : GeometricallyConnected f := by
  refine ⟨fun K _ k Z a b hZ => ?_⟩
  obtain ⟨z, -⟩ := (pullback.fst k σ).surjective default
  let ι := (pullback k σ).fromSpecResidueField z
  let kL : Spec ((pullback k σ).residueField z) ⟶ Spec (.of K) := ι ≫ pullback.fst k σ
  let l' : Spec ((pullback k σ).residueField z) ⟶ S' := ι ≫ pullback.snd k σ
  have hkl : kL ≫ k = l' ≫ σ := by simp only [kL, l', Category.assoc, pullback.condition]
  have : Surjective kL := ⟨fun y => ⟨default, Subsingleton.elim _ _⟩⟩
  have s : IsPullback (pullback.fst b kL ≫ a) (pullback.snd b kL) f (l' ≫ σ) := by
    rw [← hkl]
    exact (IsPullback.of_hasPullback b kL).paste_horiz hZ
  let m : pullback b kL ⟶ pullback f σ :=
    pullback.lift (pullback.fst b kL ≫ a) (pullback.snd b kL ≫ l')
      (by simpa only [Category.assoc] using s.w)
  have hm₁ : m ≫ pullback.fst f σ = pullback.fst b kL ≫ a := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd f σ = pullback.snd b kL ≫ l' := pullback.lift_snd _ _ _
  have s' : IsPullback (m ≫ pullback.fst f σ) (pullback.snd b kL) f (l' ≫ σ) := by rw [hm₁]; exact s
  have sq : IsPullback m (pullback.snd b kL) (pullback.snd f σ) l' :=
    IsPullback.of_right s' hm₂ (IsPullback.of_hasPullback f σ)
  have hc : ConnectedSpace ↥(pullback b kL) := hgc.geometrically_connectedSpace l' m (pullback.snd
    b kL) sq
  exact (pullback.fst b kL).surjective.connectedSpace (pullback.fst b kL).continuous

instance GeometricallyConnected.descendsAlong_surjective :
    MorphismProperty.DescendsAlong (@GeometricallyConnected : MorphismProperty Scheme.{u})
      (@Surjective : MorphismProperty Scheme.{u}) where
  of_isPullback {A X Y Z fst snd f g} h hf hfst := by
    have : Surjective f := hf
    have : MorphismProperty.RespectsIso
        (@GeometricallyConnected : MorphismProperty Scheme.{u}) := by
      rw [GeometricallyConnected.eq_geometrically, geometrically_eq_universally]
      exact MorphismProperty.universally_respectsIso _
    have : GeometricallyConnected (pullback.snd g f) := by
      apply (MorphismProperty.cancel_left_of_respectsIso (@GeometricallyConnected)
        h.flip.isoPullback.hom (pullback.snd g f)).mp
      rw [h.flip.isoPullback_hom_snd]
      exact hfst
    exact GeometricallyConnected.of_pullback_snd g f

end AlgebraicGeometry

end

end Src_DotTwoNeronPort292

section Src_DotTwoNeronPort298

open CategoryTheory

universe u

namespace AlgebraicGeometry

theorem Scheme.Hom.isIso_morphismRestrict_of_le_opensRange
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (hU : U ≤ f.opensRange) : IsIso (f ∣_ U) := by
  have hopen : IsOpenImmersion (f ∣_ U) := by
    unfold morphismRestrict
    infer_instance
  have hsurj : Surjective (f ∣_ U) := ⟨by
    intro y
    obtain ⟨x, hx⟩ := hU y.property
    have hxU : f x ∈ U := hx.symm ▸ y.property
    refine ⟨⟨x, hxU⟩, ?_⟩
    apply Subtype.ext
    exact (morphismRestrict_base_coe f U ⟨x, hxU⟩).trans hx⟩
  exact (isIso_iff_isOpenImmersion_and_surjective (f ∣_ U)).mpr ⟨hopen, hsurj⟩

theorem bijective_awayMap_of_basicOpen_le_opensRange
    {R S : CommRingCat.{u}} (f : R ⟶ S) [IsOpenImmersion (Spec.map f)]
    (r : R) (hr : PrimeSpectrum.basicOpen r ≤ (Spec.map f).opensRange) :
    Function.Bijective (Localization.awayMap f.hom r) := by
  have hrestr : IsIso (Spec.map f ∣_ PrimeSpectrum.basicOpen r) :=
    (Spec.map f).isIso_morphismRestrict_of_le_opensRange _ hr
  have : IsIso (Spec.map (CommRingCat.ofHom (Localization.awayMap f.hom r))) :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (SpecMapRestrictBasicOpenIso f r)).mp hrestr
  exact (isIso_SpecMap_iff
    (f := CommRingCat.ofHom (Localization.awayMap f.hom r))).mp inferInstance

end AlgebraicGeometry

end Src_DotTwoNeronPort298

section Src_DotTwoOddCongruenceTorsion

namespace DotTwoMerel
section Scalar
variable {C : Type*} [CommRing C]

private theorem nearOnePowLinear (z : C) (n : ℕ) :
    ∃ w : C, (1+z)^n = 1 + (n:C)*z + z^2*w := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w*(1+z)+(n:C), ?_⟩
    rw [pow_succ, hw, Nat.cast_succ]
    ring

private theorem nearOnePowQuadraticTwice (z : C) (n : ℕ) :
    ∃ w : C, 2*(1+z)^n = 2 + (2*(n:C))*z + (n:C)*((n:C)-1)*z^2 + z^3*w := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w*(1+z)+(n:C)*((n:C)-1), ?_⟩
    rw [pow_succ, ← mul_assoc, hw, Nat.cast_succ]
    ring

private theorem cast_add_prime_mul_ne_zero {l r : ℕ}
    (hco : l.Coprime r) (hunit : ¬ IsUnit (l:C)) (w : C) :
    (r:C)+(l:C)*w ≠ 0 := by
  intro h
  apply hunit
  apply (hco.cast (R := C)).isUnit_of_dvd
  refine ⟨-w, ?_⟩
  linear_combination h

variable [IsDomain C] [CharZero C]
private theorem nearOnePrimeOrder {l r : ℕ} (hl : l.Prime) (hl3 : 3 ≤ l)
    (hr : r.Prime) (hunit : ¬ IsUnit (l:C)) (u : C)
    (h : (1+(l:C)*u)^r = 1) : 1+(l:C)*u = 1 := by
  have hl0 : (l:C) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  by_cases hrl : r = l
  · subst r
    obtain ⟨w, hw⟩ := nearOnePowQuadraticTwice ((l:C)*u) l
    rw [h, mul_one] at hw
    have hx : (l:C)^2*u * (2+(l:C)*(((l:C)-1)*u+u^2*w)) = 0 := by
      linear_combination -hw
    have hc : l.Coprime 2 := (Nat.coprime_primes hl Nat.prime_two).2 (by omega)
    have hk : (2:C)+(l:C)*(((l:C)-1)*u+u^2*w) ≠ 0 :=
      cast_add_prime_mul_ne_zero hc hunit _
    have hz : u = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hk)).resolve_left
      (pow_ne_zero _ hl0))
    simp [hz]
  · obtain ⟨w, hw⟩ := nearOnePowLinear ((l:C)*u) r
    rw [h] at hw
    have hx : ((l:C)*u) * ((r:C)+(l:C)*u*w) = 0 := by
      linear_combination -hw
    have hc : l.Coprime r := (Nat.coprime_primes hl hr).2 (Ne.symm hrl)
    have hk : (r:C)+(l:C)*u*w ≠ 0 := by
      rw [mul_assoc]
      exact cast_add_prime_mul_ne_zero hc hunit _
    have hz : u = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hk)).resolve_left hl0
    simp [hz]

theorem nearOneTorsionFree {l : ℕ} (hl : l.Prime) (hl3 : 3 ≤ l)
    (hunit : ¬ IsUnit (l:C)) (u : C) (n : ℕ) (hn : 0<n)
    (h : (1+(l:C)*u)^n = 1) : 1+(l:C)*u = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · simpa [hn1] using h
    obtain ⟨r, hr, m, hm⟩ := Nat.exists_prime_and_dvd hn1
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h0; exact (Nat.ne_of_gt hn) (by simp [hm,h0]))
    have hmn : m < n := by
      calc
        m = 1*m := (one_mul m).symm
        _ < r*m := Nat.mul_lt_mul_of_pos_right (by have := hr.two_le; omega) hm0
        _ = n := hm.symm
    have hrpow : ((1+(l:C)*u)^m)^r = 1 := by
      rw [← pow_mul, Nat.mul_comm m r, ← hm]
      exact h
    obtain ⟨w, hw⟩ := nearOnePowLinear ((l:C)*u) m
    let v : C := (m:C)*u + (l:C)*u^2*w
    have hv : (1+(l:C)*u)^m = 1+(l:C)*v := by
      dsimp [v]
      rw [hw]
      ring
    rw [hv] at hrpow
    exact ih m hmn hm0 (hv.trans (nearOnePrimeOrder hl hl3 hr hunit v hrpow))
end Scalar
end DotTwoMerel

end Src_DotTwoOddCongruenceTorsion

section Src_DotTwoPeerMerelNumeric

namespace MerelMaximalWeilProof

theorem weil_factor_le (g D p q N : ℕ) (hq : q ≤ p ^ D)
    (hN : (N : ℝ) ≤ (1 + Real.sqrt (q : ℝ)) ^ (2 * g)) :
    (N : ℝ) ≤ (1 + Real.sqrt ((p : ℝ) ^ D)) ^ (2 * g) := by
  have hq' : (q : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hq
  have hs : Real.sqrt (q : ℝ) ≤ Real.sqrt ((p : ℝ) ^ D) := Real.sqrt_le_sqrt hq'
  have h0 : (0 : ℝ) ≤ 1 + Real.sqrt (q : ℝ) := by positivity
  exact hN.trans (pow_le_pow_left₀ h0 (by linarith) _)

theorem weil_product_le (g D q₂ q₃ N₂ N₃ : ℕ) (h2 : q₂ ≤ 2 ^ D) (h3 : q₃ ≤ 3 ^ D)
    (hN2 : (N₂ : ℝ) ≤ (1 + Real.sqrt (q₂ : ℝ)) ^ (2 * g))
    (hN3 : (N₃ : ℝ) ≤ (1 + Real.sqrt (q₃ : ℝ)) ^ (2 * g)) :
    N₂ * N₃ ≤ ⌈(1 + Real.sqrt ((2 : ℝ) ^ D)) ^ (2 * g) *
      (1 + Real.sqrt ((3 : ℝ) ^ D)) ^ (2 * g)⌉₊ := by
  have a2 := weil_factor_le g D 2 q₂ N₂ h2 hN2
  have a3 := weil_factor_le g D 3 q₃ N₃ h3 hN3
  have c2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have c3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [c2] at a2
  rw [c3] at a3
  have hpos : (0 : ℝ) ≤ (1 + Real.sqrt ((2 : ℝ) ^ D)) ^ (2 * g) := by positivity
  have hm : ((N₂ * N₃ : ℕ) : ℝ) ≤ (1 + Real.sqrt ((2 : ℝ) ^ D)) ^ (2 * g) *
      (1 + Real.sqrt ((3 : ℝ) ^ D)) ^ (2 * g) := by
    push_cast
    exact mul_le_mul a2 a3 (Nat.cast_nonneg _) hpos
  exact Nat.cast_le.mp (hm.trans (Nat.le_ceil _))

end MerelMaximalWeilProof

end Src_DotTwoPeerMerelNumeric

section Src_DotTwoPeerMerelResidue

open NumberField

namespace MerelMaximalWeilProof

theorem exists_maximal_over (L : Type) [Field L] [NumberField L] (p : ℕ) (hp : 2 ≤ p) :
    ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ (p : 𝓞 L) ∈ P := by
  have hne : Ideal.span {(p : 𝓞 L)} ≠ ⊤ := by
    intro h
    have h1 := Ideal.absNorm_span_natCast (S := 𝓞 L) p
    rw [h, Ideal.absNorm_top, RingOfIntegers.rank] at h1
    have hr : Module.finrank ℚ L ≠ 0 := (Module.finrank_pos (R := ℚ) (M := L)).ne'
    have h2 : 1 < p ^ Module.finrank ℚ L := Nat.one_lt_pow hr hp
    omega
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨P, hP, hle (Ideal.subset_span rfl)⟩

theorem card_quot_bounds (L : Type) [Field L] [NumberField L] (p : ℕ) (hp : 1 ≤ p)
    (P : Ideal (𝓞 L)) (hP : (p : 𝓞 L) ∈ P) :
    0 < Nat.card (𝓞 L ⧸ P) ∧ Nat.card (𝓞 L ⧸ P) ≤ p ^ Module.finrank ℚ L := by
  have hle : Ideal.span {(p : 𝓞 L)} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hP
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  have he : Ideal.absNorm P = Nat.card (𝓞 L ⧸ P) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [← he]
  have hpos : 0 < p ^ Module.finrank ℚ L := pow_pos hp _
  exact ⟨Nat.pos_of_dvd_of_pos hd hpos, Nat.le_of_dvd hpos hd⟩

end MerelMaximalWeilProof

end Src_DotTwoPeerMerelResidue

section Src_DotTwoPowerSeriesScale

open PowerSeries
namespace DotTwoMerel

universe u

noncomputable def rescaleEquiv {k : Type u} [Field k] (c : kˣ) : k⟦X⟧ ≃+* k⟦X⟧ where
  toFun := rescale (c : k)
  map_mul' := map_mul (rescale (c : k))
  map_add' := map_add (rescale (c : k))
  invFun := rescale ((c⁻¹ : kˣ) : k)
  left_inv x := by
    rw [rescale_rescale, Units.mul_inv, rescale_one, RingHom.id_apply]
  right_inv x := by
    rw [rescale_rescale, Units.inv_mul, rescale_one, RingHom.id_apply]

theorem rescaleEquiv_constantCoeff {k : Type u} [Field k] (c : kˣ) (x : k⟦X⟧) :
    constantCoeff (rescaleEquiv c x) = constantCoeff x := by
  change constantCoeff (rescale (c : k) x) = constantCoeff x
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

theorem rescaleEquiv_C {k : Type u} [Field k] (c : kˣ) (a : k) :
    rescaleEquiv c (C a) = C a := by
  apply PowerSeries.ext
  intro n
  change coeff n (rescale (c : k) (C a)) = coeff n (C a)
  cases n with
  | zero => simp [coeff_rescale]
  | succ n => simp [coeff_rescale]

noncomputable def fractionRescaleEquiv {k : Type u} [Field k] (c : kˣ) :
    FractionRing k⟦X⟧ ≃+* FractionRing k⟦X⟧ :=
  IsFractionRing.ringEquivOfRingEquiv (rescaleEquiv c)

theorem fractionRescaleEquiv_algebraMap {k : Type u} [Field k] (c : kˣ) (x : k⟦X⟧) :
    fractionRescaleEquiv c (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) x) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (rescaleEquiv c x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (rescaleEquiv c) x

end DotTwoMerel

end Src_DotTwoPowerSeriesScale

section Src_DotTwoPrimeSumDefinitions

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain
  UniqueFactorizationMonoid
open scoped ENNReal NNReal

namespace DotTwoFrobeniusDensity

section FiniteFactors
variable {K : Type*} [Field K] [NumberField K]

lemma finite_setOf_dvd {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ I}.Finite := by
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
      {v | v.asIdeal ∣ I} := fun v _ w _ h => HeightOneSpectrum.ext h
  refine Set.Finite.of_finite_image ?_ hinj
  refine (normalizedFactors I).toFinset.finite_toSet.subset ?_
  rintro J ⟨v, hv, rfl⟩
  change v.asIdeal ∈ (normalizedFactors I).toFinset
  exact Multiset.mem_toFinset.mpr ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hI).mpr ⟨v.prime, hv⟩)
end FiniteFactors
variable (K : Type*) [Field K] [NumberField K]

noncomputable def normRpow (s : ℝ) (I : Ideal (𝓞 K)) : ℝ≥0∞ :=
  (Ideal.absNorm I : ℝ≥0∞) ^ (-s)

noncomputable def idealSum (s : ℝ) : ℝ≥0∞ :=
  ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, normRpow K s I.1

noncomputable def primeSum (s : ℝ) : ℝ≥0∞ :=
  ∑' v : HeightOneSpectrum (𝓞 K), normRpow K s v.asIdeal

noncomputable def primeSqSum (s : ℝ) : ℝ≥0∞ :=
  ∑' v : HeightOneSpectrum (𝓞 K), normRpow K s v.asIdeal ^ 2

variable {K}

def IsFactoredBy (T : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  I ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ I → v ∈ T

variable (K) in

noncomputable def factoredSum (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) : ℝ≥0∞ :=
  ∑' I : {I : Ideal (𝓞 K) // IsFactoredBy T I}, normRpow K s I.1

lemma one_le_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : 1 ≤ Ideal.absNorm I :=
  Nat.one_le_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

variable (K) in

noncomputable def primeFactors (I : Ideal (𝓞 K)) : Finset (HeightOneSpectrum (𝓞 K)) :=
  if hI : I = ⊥ then ∅ else (finite_setOf_dvd hI).toFinset

variable (K)

noncomputable def idealCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

noncomputable def zetaTerm (s : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else idealCount K n * (n : ℝ) ^ (-s)

end DotTwoFrobeniusDensity

end Src_DotTwoPrimeSumDefinitions

section Src_DotTwoProperImageFactorizationDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel.ProperImageFactorizationDraft
noncomputable section
universe u

theorem proper_of_two_dominant_factorizations
    {X P B H S : Scheme.{u}} (a : X ⟶ P) (i : P ⟶ H) (b : X ⟶ B)
    (j : B ⟶ H) (h : H ⟶ S)
    [IsSchemeTheoreticallyDominant a] [IsClosedImmersion i]
    [IsSchemeTheoreticallyDominant b] [IsSeparated h] [LocallyOfFiniteType h]
    [IsProper (j ≫ h)] (e : a ≫ i = b ≫ j) : IsProper (i ≫ h) := by
  have he : j.ker = i.ker := calc
    j.ker = (b ≫ j).ker := by rw [Scheme.Hom.ker_comp, b.ker_eq_bot,
      Scheme.IdealSheafData.map_bot]
    _ = (a ≫ i).ker := congrArg (fun m : X ⟶ H => m.ker) e.symm
    _ = i.ker := by rw [Scheme.Hom.ker_comp, a.ker_eq_bot,
      Scheme.IdealSheafData.map_bot]
  have hz : i.ker = j.imageι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact he.symm
  let z : j.image ⟶ P := IsClosedImmersion.lift i j.imageι hz.le
  let _ : IsIso z := IsClosedImmersion.isIso_lift i j.imageι hz
  let f : B ⟶ P := j.toImage ≫ z
  have hf : f ≫ i = j := by
    change (j.toImage ≫ z) ≫ i = _
    rw [Category.assoc, show z ≫ i = j.imageι from IsClosedImmersion.lift_fac _ _ _,
      j.toImage_imageι]
  let _ : IsProper j := IsProper.of_comp j h
  let _ : Surjective j.toImage :=
    surjective_of_isDominant_of_isClosed_range _ j.toImage.isClosedMap.isClosed_range
  let _ : Surjective f := by
    change Surjective (j.toImage ≫ z)
    infer_instance
  let _ : UniversallyClosed (f ≫ i ≫ h) := by
    rw [← Category.assoc, hf]
    infer_instance
  have hc := UniversallyClosed.of_comp_surjective f (i ≫ h)
  exact (isProper_iff _).2 ⟨inferInstance, hc, inferInstance⟩

theorem isPullback_baseChangeMap
    {X P S T : Scheme.{u}} (f : X ⟶ S) (g : P ⟶ S) (q : T ⟶ S)
    (a : X ⟶ P) (ha : a ≫ g = f) :
    IsPullback
      (pullback.lift (pullback.fst f q ≫ a) (pullback.snd f q)
        (by rw [Category.assoc, ha, pullback.condition]))
      (pullback.fst f q) (pullback.fst g q) a := by
  let v : pullback f q ⟶ pullback g q :=
    pullback.lift (pullback.fst f q ≫ a) (pullback.snd f q)
        (by rw [Category.assoc, ha, pullback.condition])
  have hR : IsPullback (pullback.fst g q) (pullback.snd g q) g q :=
    IsPullback.of_hasPullback g q
  have hv : v ≫ pullback.snd g q = pullback.snd f q := by simp [v]
  have hB : IsPullback (v ≫ pullback.snd g q) (pullback.fst f q) q (a ≫ g) := by
    rw [hv, ha]
    exact (IsPullback.of_hasPullback f q).flip
  exact hB.of_right (by simp [v]) hR.flip

end
end DotTwoMerel.ProperImageFactorizationDraft

end Src_DotTwoProperImageFactorizationDraft

section Src_DotTwoRatioFixedFieldDraft

namespace DotTwoMerel

theorem exists_ratio_fixed_field
    {K Ω C : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω] [Group C]
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (δ : (Ω ≃ₐ[K] Ω) →* C) (hδ : E.fixingSubgroup ≤ δ.ker) :
    ∃ F : IntermediateField K E, ∃ hF : IsGalois K F,
      (letI := hF
       ∀ σ : Ω ≃ₐ[K] Ω,
         AlgEquiv.restrictNormalHom F (AlgEquiv.restrictNormalHom E σ) = 1 ↔ δ σ = 1) := by
  let r : (Ω ≃ₐ[K] Ω) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  have hk : r.ker ≤ δ.ker := by
    change (AlgEquiv.restrictNormalHom E).ker ≤ δ.ker
    rwa [E.restrictNormalHom_ker]
  let d := (r.liftOfSurjective hr) ⟨δ, hk⟩
  have hd (σ : Ω ≃ₐ[K] Ω) : d (r σ) = δ σ :=
    r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hr) ⟨δ, hk⟩ σ
  let F := IntermediateField.fixedField d.ker
  letI : IsGalois K F := IsGalois.of_fixedField_normal_subgroup d.ker
  refine ⟨F, inferInstance, ?_⟩
  intro σ
  change AlgEquiv.restrictNormalHom F (r σ) = 1 ↔ δ σ = 1
  rw [← hd σ]
  change r σ ∈ (AlgEquiv.restrictNormalHom F).ker ↔ r σ ∈ d.ker
  rw [F.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]

theorem ratio_eq_one_of_finrank_one
    {K F G C : Type*} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [IsGalois K F] [Group G] [Group C]
    (r : G →* (F ≃ₐ[K] F)) (δ : G →* C)
    (h : ∀ s : G, r s = 1 ↔ δ s = 1) (hF : Module.finrank K F = 1) : δ = 1 := by
  have hcard : Nat.card (F ≃ₐ[K] F) = 1 := (IsGalois.card_aut_eq_finrank K F).trans hF
  letI := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact MonoidHom.ext fun s => (h s).mp (Subsingleton.elim _ _)

end DotTwoMerel

end Src_DotTwoRatioFixedFieldDraft

section Src_DotTwoRationalRank

open scoped BigOperators TensorProduct

namespace MerelRationalRank

universe u v

theorem rankInt_eq_of_integer_tests {M : Type u} [AddCommGroup M] {n : ℕ}
    (h : ∀ j : ℕ,
      (∃ v : Fin j → M, ∀ c : Fin j → ℤ,
        (∑ i, c i • v i) = 0 → ∀ i, c i = 0) ↔ j ≤ n) :
    Module.rank ℤ M = (n : Cardinal) := by
  have test (j : ℕ) : (j : Cardinal) ≤ Module.rank ℤ M ↔ j ≤ n := by
    rw [Module.le_rank_iff]
    simpa only [Fintype.linearIndependent_iff] using h j
  refine le_antisymm ?_ ((test n).mpr le_rfl)
  apply Cardinal.lt_natCast_add_one_iff.mp
  apply lt_of_not_ge
  intro hs
  exact Nat.not_succ_le_self n ((test (n + 1)).mp
    (by simpa only [Nat.cast_add, Nat.cast_one] using hs))

theorem rankRat_eq_of_integer_tests {M D : Type u} [AddCommGroup M] [AddCommGroup D]
    [Module ℚ D] [IsScalarTower ℤ ℚ D] {n : ℕ}
    {f : M →ₗ[ℤ] D} (hbc : IsBaseChange ℚ f)
    (h : ∀ j : ℕ,
      (∃ v : Fin j → M, ∀ c : Fin j → ℤ,
        (∑ i, c i • v i) = 0 → ∀ i, c i = 0) ↔ j ≤ n) :
    Module.rank ℚ D = (n : Cardinal) ∧ Module.finrank ℚ D = n := by
  have hm := rankInt_eq_of_integer_tests h
  refine ⟨hbc.rank_eq.trans hm, ?_⟩
  rw [hbc.finrank_eq, Module.finrank, hm, Cardinal.toNat_natCast]

theorem rankRatTensor_eq_of_integer_tests {M : Type u} [AddCommGroup M] {n : ℕ}
    (h : ∀ j : ℕ,
      (∃ v : Fin j → M, ∀ c : Fin j → ℤ,
        (∑ i, c i • v i) = 0 → ∀ i, c i = 0) ↔ j ≤ n) :
    Module.rank ℚ (ℚ ⊗[ℤ] M) = (n : Cardinal) ∧ Module.finrank ℚ (ℚ ⊗[ℤ] M) = n :=
  rankRat_eq_of_integer_tests (TensorProduct.isBaseChange ℤ M ℚ) h

theorem rankRatTensor_eq_of_evaluation_tests {M : Type u} {P : Type v}
    [AddCommGroup M] [AddCommGroup P] {n : ℕ}
    (ev : M →ₗ[ℤ] P) (hev : Function.Injective ev)
    (h : ∀ j : ℕ,
      (∃ v : Fin j → M, ∀ c : Fin j → ℤ,
        (∑ i, c i • ev (v i)) = 0 → ∀ i, c i = 0) ↔ j ≤ n) :
    Module.rank ℚ (ℚ ⊗[ℤ] M) = (n : Cardinal) ∧ Module.finrank ℚ (ℚ ⊗[ℤ] M) = n := by
  apply rankRatTensor_eq_of_integer_tests
  have hs (j : ℕ) (v : Fin j → M) (c : Fin j → ℤ) :
      (∑ i, c i • ev (v i)) = 0 ↔ (∑ i, c i • v i) = 0 := by
    simp_rw [← ev.map_smul]
    rw [← map_sum, ← ev.map_zero, hev.eq_iff]
  intro j
  simpa only [hs] using h j

theorem rankRatTensor_eq_of_pointwise_tests {M : Type u} {ι : Type v}
    {P : ι → Type*} [AddCommGroup M] [∀ k : ι, AddCommGroup (P k)] {n : ℕ}
    (ev : M →ₗ[ℤ] (∀ k : ι, P k)) (hev : Function.Injective ev)
    (h : ∀ j : ℕ,
      (∃ v : Fin j → M, ∀ c : Fin j → ℤ,
        (∀ k : ι, (∑ i, c i • ev (v i) k) = 0) → ∀ i, c i = 0) ↔ j ≤ n) :
    Module.rank ℚ (ℚ ⊗[ℤ] M) = (n : Cardinal) ∧ Module.finrank ℚ (ℚ ⊗[ℤ] M) = n := by
  apply rankRatTensor_eq_of_evaluation_tests ev hev
  have hs (j : ℕ) (v : Fin j → M) (c : Fin j → ℤ) :
      (∀ k : ι, (∑ i, c i • ev (v i) k) = 0) ↔
        (∑ i, c i • ev (v i)) = 0 := by
    constructor
    · intro hz
      funext k
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using hz k
    · intro hz k
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hz k
  intro j
  simpa only [hs] using h j

end MerelRationalRank

end Src_DotTwoRationalRank

section Src_DotTwoRationalTateFixedDraft

open scoped TensorProduct

namespace DotTwoMerel

theorem baseChange_fixed_eq_common_fixed_of_fractionRing
    {R F M G : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    (ρ : G → Module.End R M) (P : G → Prop) (s : G) (hs : P s)
    (h : ∀ x : M, ρ s x = x → ∀ g : G, P g → ρ g x = x)
    (y : F ⊗[R] M) :
    (ρ s).baseChange F y = y ↔ ∀ g : G, P g → (ρ g).baseChange F y = y := by
  let S := nonZeroDivisors R
  let i : M →ₗ[R] F ⊗[R] M := TensorProduct.mk R F M 1
  letI : IsLocalizedModule S i := inferInstanceAs
    (IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R F M 1))
  have hinj : Function.Injective i := by
    intro x z hx
    obtain ⟨d, hd⟩ := (IsLocalizedModule.eq_iff_exists S i).mp hx
    exact smul_right_injective M (nonZeroDivisors.coe_ne_zero d) hd
  have hmap (g : G) (x : M) : (ρ g).baseChange F (i x) = i (ρ g x) := rfl
  have hsmul (g : G) (d : S) (z : F ⊗[R] M) :
      (ρ g).baseChange F (d • z) = d • ((ρ g).baseChange F z) := by
    change (ρ g).baseChange F ((d : R) • z) = (d : R) • ((ρ g).baseChange F z)
    exact ((ρ g).baseChange F).map_smul_of_tower (d : R) z
  constructor
  · intro hy g hg
    obtain ⟨⟨x, d⟩, hd⟩ := IsLocalizedModule.surj S i y
    have hx : ρ s x = x := by
      apply hinj
      rw [← hmap, ← hd, hsmul, hy]
    apply IsLocalizedModule.smul_injective i d
    change d • ((ρ g).baseChange F y) = d • y
    rw [← hsmul, hd, hmap, h x hx g hg]
  · exact fun hAll => hAll s hs

end DotTwoMerel

end Src_DotTwoRationalTateFixedDraft

section Src_DotTwoResidueRoots

open scoped BigOperators
namespace DotTwoResidue

theorem eq_of_pow_eq_one_of_map_eq
    {S k : Type*} [CommRing S] [IsDomain S] [Field k] (f : S →+* k)
    {n : ℕ} (hn : (n : k) ≠ 0) {x y : S} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hxy : f x = f y) : x = y := by
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact hn Nat.cast_zero
  have hy0 : f y ≠ 0 := by
    intro h
    have h1 := congrArg f hy
    rw [map_pow, map_one, h, zero_pow hn0] at h1
    exact zero_ne_one h1
  let s := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have hs : f s ≠ 0 := by
    dsimp [s]
    simpa only [map_sum, map_mul, map_pow, hxy, geom_sum₂_self] using
      mul_ne_zero hn (pow_ne_zero (n - 1) hy0)
  have he : s * (x - y) = 0 := by
    dsimp [s]
    rw [geom_sum₂_mul, hx, hy, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (fun e => hs (by rw [e, map_zero])))

theorem frobenius_pow_apply_on_roots
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    (φ : S →ₐ[R] S) (Q : Ideal S) (hf : φ.IsArithFrobAt Q)
    {n : ℕ} (hn : (n : S) ∉ Q) {x : S} (hx : x ^ n = 1) (t : ℕ) :
    (φ ^ t) x = x ^ Nat.card (R ⧸ Q.under R) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, map_pow, hf.apply_of_pow_eq_one hx hn,
      ← pow_mul, pow_succ']

theorem cast_card_pow_pred_ne_zero {k L : Type*} [Field k] [Field L] [Algebra k L]
    [Finite k] {r : ℕ} (hr : r ≠ 0) :
    ((Nat.card k ^ r - 1 : ℕ) : L) ≠ 0 := by
  let := Fintype.ofFinite k
  change ((Nat.card k ^ r - 1 : ℕ) : L) ≠ 0
  rw [Nat.card_eq_fintype_card]
  rw [Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_pow,
    Nat.cast_one, ← map_natCast (algebraMap k L), FiniteField.cast_card_eq_zero,
    map_zero, zero_pow hr, zero_sub]
  simp

theorem mem_range_of_q_frobenius_fixed
    {k L : Type*} [Field k] [Field L] [Algebra k L] [Finite k] [Finite L]
    {x : L} (hx : x ^ Nat.card k = x) : x ∈ Set.range (algebraMap k L) := by
  let := Fintype.ofFinite k
  have : IsGalois k L := inferInstance
  have h (σ : L ≃ₐ[k] L) : σ x = x := by
    obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).2 σ
    have hfix := (show FiniteField.frobeniusAlgEquivOfAlgebraic k L x = x from by
      simpa only [Nat.card_eq_fintype_card, FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using hx)
    have hn (i : ℕ) : (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ i) x = x := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, hfix]
    exact hn n
  exact IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed (F := k) x).2 h)

end DotTwoResidue

end Src_DotTwoResidueRoots

section Src_DotTwoSchemeEqualizer

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DotTwoMerel

theorem scheme_homs_eq_of_closedPoint_in_diagonal
    {R : Type*} [CommRing R] [IsLocalRing R]
    {X Y : Scheme} (f : X ⟶ Y) [FormallyUnramified f] [LocallyOfFiniteType f]
    (u v : Spec (CommRingCat.of R) ⟶ X)
    (h : u ≫ f = v ≫ f)
    (hc : (pullback.lift u v h) (IsLocalRing.closedPoint R) ∈
      Set.range (pullback.diagonal f)) : u = v := by
  let j := pullback.lift u v h
  have hj : Set.range j ⊆ Set.range (pullback.diagonal f) := by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map j.continuous).mem_open
      (IsOpenImmersion.isOpen_range (pullback.diagonal f)) hc
  let w := IsOpenImmersion.lift (pullback.diagonal f) j hj
  have hw : w ≫ pullback.diagonal f = j :=
    IsOpenImmersion.lift_fac (pullback.diagonal f) j hj
  have hu : w = u := by
    have hu' := congrArg (fun q => q ≫ pullback.fst f f) hw
    simpa [j, Category.assoc] using hu'
  have hv : w = v := by
    have hv' := congrArg (fun q => q ≫ pullback.snd f f) hw
    simpa [j, Category.assoc] using hv'
  exact hu.symm.trans hv

theorem scheme_homs_eq_of_agree_on_residue
    {R : Type*} [CommRing R] [IsLocalRing R]
    {X Y : Scheme} (f : X ⟶ Y) [FormallyUnramified f] [LocallyOfFiniteType f]
    (u v : Spec (CommRingCat.of R) ⟶ X)
    (h : u ≫ f = v ≫ f)
    (hres : Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ u =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ v) : u = v := by
  apply scheme_homs_eq_of_closedPoint_in_diagonal f u v h
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let z := pullback.lift u v h
  have hr : r ≫ z = (r ≫ u) ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simp [z, Category.assoc]
    · simpa [z, Category.assoc, r] using hres.symm
  let a : Spec (CommRingCat.of (IsLocalRing.ResidueField R)) :=
    (⊥ : PrimeSpectrum (IsLocalRing.ResidueField R))
  have ha : r a = IsLocalRing.closedPoint R := by
    change PrimeSpectrum.comap (IsLocalRing.residue R) a = IsLocalRing.closedPoint R
    exact IsLocalRing.PrimeSpectrum.comap_residue R a
  have eqp := congrArg (fun q : Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶
    pullback f f => q a) hr
  change z (r a) = pullback.diagonal f (u (r a)) at eqp
  rw [ha] at eqp
  exact ⟨u (IsLocalRing.closedPoint R), eqp.symm⟩

end DotTwoMerel

end Src_DotTwoSchemeEqualizer

section Src_DotTwoSinglePointCoordinateFieldDraft

namespace DotTwoMerel

section PointCoordinateField

variable {K C Ω : Type*} [Field K] [CommRing C] [Field Ω]
variable [Algebra K C] [Algebra K Ω] [FiniteDimensional K C]

private theorem singlePointRange_finite (φ : C →ₐ[K] Ω) :
    Module.Finite K φ.range :=
  Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective

noncomputable def singlePointCoordinateField (φ : C →ₐ[K] Ω) : IntermediateField K Ω := by
  letI : Module.Finite K φ.range := singlePointRange_finite φ
  exact Algebra.IsAlgebraic.toIntermediateField φ.range

theorem singlePointCoordinateField_toSubalgebra (φ : C →ₐ[K] Ω) :
    (singlePointCoordinateField φ).toSubalgebra = φ.range :=
  rfl

theorem mem_singlePointCoordinateField (φ : C →ₐ[K] Ω) {a : Ω} :
    a ∈ singlePointCoordinateField φ ↔ ∃ c : C, φ c = a :=
  φ.mem_range

theorem singlePointCoordinateField_finite (φ : C →ₐ[K] Ω) :
    FiniteDimensional K (singlePointCoordinateField φ) := by
  change Module.Finite K φ.range
  exact singlePointRange_finite φ

noncomputable def singlePointCoordinateHom (φ : C →ₐ[K] Ω) :
    C →ₐ[K] singlePointCoordinateField φ := by
  change C →ₐ[K] φ.range
  exact φ.rangeRestrict

theorem singlePointCoordinateHom_surjective (φ : C →ₐ[K] Ω) :
    Function.Surjective (singlePointCoordinateHom φ) :=
  φ.rangeRestrict_surjective

theorem singlePointCoordinateHom_comp (φ : C →ₐ[K] Ω) :
    (singlePointCoordinateField φ).val.comp (singlePointCoordinateHom φ) = φ := by
  apply AlgHom.ext
  intro c
  rfl

theorem mem_singlePointCoordinateField_fixingSubgroup_iff
    (φ : C →ₐ[K] Ω) (σ : Ω ≃ₐ[K] Ω) :
    σ ∈ (singlePointCoordinateField φ).fixingSubgroup ↔ σ.toAlgHom.comp φ = φ := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    apply AlgHom.ext
    intro c
    exact h _ ((mem_singlePointCoordinateField φ).mpr ⟨c, rfl⟩)
  · intro h a ha
    obtain ⟨c, rfl⟩ := (mem_singlePointCoordinateField φ).mp ha
    exact DFunLike.congr_fun h c

theorem singlePointCoordinateField_fixingSubgroup_of_point_fixed
    (φ : C →ₐ[K] Ω) (I : Subgroup (Ω ≃ₐ[K] Ω))
    (hfix : ∀ σ ∈ I, σ.toAlgHom.comp φ = φ) :
    I ≤ (singlePointCoordinateField φ).fixingSubgroup := by
  intro σ hσ
  exact (mem_singlePointCoordinateField_fixingSubgroup_iff φ σ).mpr (hfix σ hσ)

end PointCoordinateField

end DotTwoMerel

end Src_DotTwoSinglePointCoordinateFieldDraft

section Src_DotTwoTamePort005

noncomputable section

namespace RamificationTheory.HilbertRamification.DiscreteValuationRing

universe u

private theorem mem_principalUnitGroup_iff_exists_principal_unit
    {L : Type u} [Field L] (V : ValuationSubring L) (q : Lˣ) :
    q ∈ V.principalUnitGroup ↔
      ∃ a : Vˣ, ((a : V) : L) = (q : L) ∧
        (a : V) - 1 ∈ IsLocalRing.maximalIdeal V := by
  constructor
  · intro hq
    let aq : V.unitGroup := ⟨q, V.principal_units_le_units hq⟩
    refine ⟨V.unitGroupMulEquiv aq, V.coe_unitGroupMulEquiv_apply aq, ?_⟩
    apply (V.valuation_lt_one_iff ((V.unitGroupMulEquiv aq : V) - 1)).mpr
    change V.valuation (((V.unitGroupMulEquiv aq : V) : L) - 1) < 1
    rw [V.coe_unitGroupMulEquiv_apply aq]
    exact (V.mem_principalUnitGroup_iff q).mp hq
  · rintro ⟨a, ha, hprincipal⟩
    apply (V.mem_principalUnitGroup_iff q).mpr
    have hval := (V.valuation_lt_one_iff ((a : V) - 1)).mp hprincipal
    change V.valuation (((a : V) : L) - 1) < 1 at hval
    rwa [ha] at hval

theorem principalUnitMultipliers_iff_unitQuotients
    {L : Type u} [Field L] (V : ValuationSubring L)
    (σ : L →+* L) (τ : V →+* V)
    (hcompat : V.subtype.comp τ = σ.comp V.subtype) :
    (∀ x : V, ∃ a : Vˣ,
      τ x = x * (a : V) ∧ (a : V) - 1 ∈ IsLocalRing.maximalIdeal V) ↔
      ∀ x : Lˣ, Units.map σ.toMonoidHom x / x ∈ V.principalUnitGroup := by
  constructor
  · intro h
    have hsmall (x : Lˣ) (hx : (x : L) ∈ V) :
        Units.map σ.toMonoidHom x / x ∈ V.principalUnitGroup := by
      obtain ⟨a, ha, hres⟩ := h ⟨x, hx⟩
      have haL : σ (x : L) = (x : L) * ((a : V) : L) :=
        (RingHom.congr_fun hcompat ⟨x, hx⟩).symm.trans (congrArg (fun z : V => (z : L)) ha)
      apply (mem_principalUnitGroup_iff_exists_principal_unit V _).mpr
      refine ⟨a, ?_, hres⟩
      rw [Units.val_div_eq_div_val, Units.coe_map]
      change ((a : V) : L) = σ (x : L) / (x : L)
      apply (eq_div_iff (Units.ne_zero x)).mpr
      exact (mul_comm _ _).trans haL.symm
    intro x
    rcases V.mem_or_inv_mem (x : L) with hx | hx
    · exact hsmall x hx
    · have hx' : ((x⁻¹ : Lˣ) : L) ∈ V := by
        rw [Units.val_inv_eq_inv_val]
        exact hx
      have h := hsmall x⁻¹ hx'
      have heq : Units.map σ.toMonoidHom x⁻¹ / x⁻¹ =
          (Units.map σ.toMonoidHom x / x)⁻¹ := by
        rw [map_inv, inv_div, div_inv_eq_mul, div_eq_mul_inv, mul_comm]
      rw [heq] at h
      exact V.principalUnitGroup.inv_mem_iff.mp h
  · intro h x
    by_cases hx : x = 0
    · subst x
      refine ⟨1, ?_, ?_⟩
      · rw [map_zero, zero_mul]
      · change (1 : V) - 1 ∈ IsLocalRing.maximalIdeal V
        rw [sub_self]
        exact (IsLocalRing.maximalIdeal V).zero_mem
    · have hxL : (x : L) ≠ 0 := fun hzero => hx (Subtype.ext hzero)
      let xL : Lˣ := Units.mk0 (x : L) hxL
      obtain ⟨a, ha, hres⟩ :=
        (mem_principalUnitGroup_iff_exists_principal_unit V _).mp (h xL)
      refine ⟨a, ?_, hres⟩
      apply Subtype.ext
      change (τ x : L) = (x : L) * ((a : V) : L)
      have hc : (τ x : L) = σ (x : L) := RingHom.congr_fun hcompat x
      rw [hc, ha]
      rw [Units.val_div_eq_div_val, Units.coe_map]
      change σ (x : L) = (x : L) * (σ (x : L) / (x : L))
      rw [mul_comm, div_mul_cancel₀ _ hxL]

end RamificationTheory.HilbertRamification.DiscreteValuationRing

end

end Src_DotTwoTamePort005

section Src_DotTwoTamePort022

universe u

namespace Algebra

variable {ι : Type*}

instance {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S]
    (n : ℕ) : IsStandardSmoothOfRelativeDimension n R S := by
  let P' : Generators R S (Fin (n + 1)) := .ofSurjective (fun _ : Fin (n + 1) ↦ 0) <| by
    intro s
    exact ⟨0, Subsingleton.elim _ _⟩
  have hker : P'.ker = ⊤ := le_antisymm le_top (fun x _ ↦ Subsingleton.elim _ _)
  let P : SubmersivePresentation R S (Fin (n + 1)) Unit :=
    { __ := P'
      relation _ := 1
      span_range_relation_eq_ker := by rw [Set.range_const, Ideal.span_singleton_one, hker]
      map _ := (0 : Fin (n + 1))
      map_inj _ _ _ := rfl
      jacobian_isUnit := isUnit_of_subsingleton _ }
  refine ⟨Fin (n + 1), Unit, inferInstance, inferInstance, P, ?_⟩
  rw [Presentation.dimension, Nat.card_fin, Nat.card_unique, Nat.add_sub_cancel]

instance (priority := low) {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsStandardSmooth R S] [FormallyUnramified R S] :
    IsStandardSmoothOfRelativeDimension 0 R S := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · infer_instance
  obtain ⟨α, β, _, _, ⟨P⟩⟩ := IsStandardSmooth.out (R := R) (S := S)
  have : Module.rank S (Ω[S⁄R]) = P.dimension := P.rank_kaehlerDifferential
  have : Subsingleton (Ω[S⁄R]) := inferInstance
  refine ⟨α, β, inferInstance, inferInstance, P, ?_⟩
  apply Nat.cast_injective (R := Cardinal)
  rw [← P.rank_kaehlerDifferential, rank_subsingleton', CharP.cast_eq_zero]

end Algebra

namespace RingHom

lemma Etale.eq_and :
    @Etale = fun R S (_ : CommRing R) (_ : CommRing S) f ↦ f.FormallyUnramified ∧ f.Smooth := by
  ext
  rw [etale_iff_formallyUnramified_and_smooth]

theorem Etale.iff_locally_isStandardSmoothOfRelativeDimension
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    f.Etale ↔ Locally (IsStandardSmoothOfRelativeDimension 0) f := by
  rw [etale_iff_formallyUnramified_and_smooth, smooth_iff_locally_isStandardSmooth]
  refine ⟨fun ⟨hr, hs⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · have : Locally (fun f ↦ f.FormallyUnramified ∧ f.IsStandardSmooth) f := by
      obtain ⟨s, hs, H⟩ := hs
      refine ⟨s, hs, fun t ht ↦ ⟨?_, H t ht⟩⟩
      exact
        FormallyUnramified.propertyIsLocal.StableUnderCompositionWithLocalizationAwayTarget _ t _ hr
    refine locally_of_locally ?_ this
    intro R S _ _ f hf
    algebraize [f]
    have : Algebra.FormallyUnramified R S := hf.1
    have : Algebra.IsStandardSmooth R S := hf.2
    change Algebra.IsStandardSmoothOfRelativeDimension 0 R S
    infer_instance
  · rw [← locally_iff_of_localizationSpanTarget FormallyUnramified.respectsIso
      FormallyUnramified.ofLocalizationSpanTarget]
    refine locally_of_locally ?_ h
    intro R S _ _ f hf
    algebraize [f]
    have : Algebra.IsStandardSmoothOfRelativeDimension 0 R S := hf
    change Algebra.FormallyUnramified R S
    infer_instance
  · refine locally_of_locally ?_ h
    intro R S _ _ f hf
    exact hf.isStandardSmooth

end RingHom

end Src_DotTwoTamePort022

section Src_DotTwoTamePort041

namespace RamificationTheory

noncomputable section

open scoped Pointwise

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
variable [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B]
variable [ContinuousSMul G B] [Algebra.IsInvariant A B G]

namespace Ideal.Quotient

private noncomputable local instance s5QuotField {R : Type*} [CommRing R] (I : Ideal R)
    [I.IsMaximal] : Field (R ⧸ I) :=
  Ideal.Quotient.field I

include G

theorem normal_of_profinite
    (P : Ideal A) (Q : Ideal B) [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P] :
    Normal (A ⧸ P) (B ⧸ Q) := by
  cases subsingleton_or_nontrivial B
  · cases ‹Q.IsMaximal›.ne_top (Subsingleton.elim _ _)
  have hIntegral : Algebra.IsIntegral A B :=
    Algebra.IsInvariant.isIntegral_of_profinite (G := G)
  constructor
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨N, hN⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (stabilizer_isOpen G x) (MulAction.mem_stabilizer_iff.mpr (one_smul G x))
  let B' := FixedPoints.subalgebra A B N.1.1
  let x' : B' := ⟨x, fun g ↦ hN g.2⟩
  let j : B' →ₐ[A] B := B'.val
  have hjx : j x' = x := rfl
  let : Algebra.IsInvariant A B' (G ⧸ N.1.1) := inferInstance
  cases nonempty_fintype (G ⧸ N.1.1)
  obtain ⟨p, hp, _hdegree, hpmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic
      (Algebra.IsInvariant.charpoly_mem_lifts A B' (G ⧸ N.1.1) x')
      (MulSemiringAction.monic_charpoly (G ⧸ N.1.1) x')
  let qB : B →+* B ⧸ Q := Ideal.Quotient.mk Q
  let qB' : B' →+* B ⧸ Q := qB.comp j.toRingHom
  have hroot : Polynomial.aeval (Ideal.Quotient.mk Q x)
      (p.map (algebraMap A (A ⧸ P))) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hmap :
        (p.map (algebraMap A B')).map qB' =
          p.map ((algebraMap (A ⧸ P) (B ⧸ Q)).comp
            (Ideal.Quotient.mk P)) := by
      rw [Polynomial.map_map]
      apply congrArg (fun f : A →+* B ⧸ Q ↦ p.map f)
      ext a
      rfl
    calc
      Polynomial.eval (Ideal.Quotient.mk Q x)
          ((p.map (algebraMap A (A ⧸ P))).map
            (algebraMap (A ⧸ P) (B ⧸ Q))) =
          Polynomial.eval (Ideal.Quotient.mk Q x)
            ((p.map (algebraMap A B')).map qB') := by
        rw [hmap, Polynomial.map_map, Ideal.Quotient.algebraMap_eq]
      _ = 0 := by
        rw [hp, show Ideal.Quotient.mk Q x = qB' x' from rfl,
          Polynomial.eval_map_apply, MulSemiringAction.eval_charpoly, map_zero]
  have hdiv := minpoly.dvd (A ⧸ P) (Ideal.Quotient.mk Q x)
    (p := p.map (algebraMap A (A ⧸ P))) hroot
  refine Polynomial.Splits.of_dvd ?_ ?_ ((Polynomial.map_dvd_map' _).mpr hdiv)
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq A B', ← Polynomial.map_map, hp,
      MulSemiringAction.charpoly_eq, Polynomial.map_prod]
    exact Polynomial.Splits.prod
      (fun _ _ ↦ (Polynomial.Splits.X_sub_C _).map _)
  · exact ((hpmonic.map _).map _).ne_zero

end Ideal.Quotient

end

end RamificationTheory

end Src_DotTwoTamePort041

section Src_DotTwoTamePort043

namespace ValuationTheory.Henselian

variable {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]

theorem exists_standardEtale_lift
    (P : StandardEtalePair R) (σ : P.Ring →ₐ[R] R ⧸ I) :
    ∃ τ : P.Ring →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp τ = σ := by
  let q : R →ₐ[R] R ⧸ I := Ideal.Quotient.mkₐ R I
  have hσ : P.HasMap (σ P.X) := P.hasMap_X.map σ
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (σ P.X)
  change q a₀ = σ P.X at ha₀
  have hroot : P.f.eval a₀ ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (Polynomial.aeval a₀ P.f) = 0
    rw [← Polynomial.aeval_algHom_apply, ha₀]
    exact hσ.1
  have hsimple : IsUnit (Ideal.Quotient.mk I (P.f.derivative.eval a₀)) := by
    change IsUnit (q (Polynomial.aeval a₀ P.f.derivative))
    rw [← Polynomial.aeval_algHom_apply, ha₀]
    exact StandardEtalePair.HasMap.isUnit_derivative_f P hσ
  obtain ⟨a, ha, hacongr⟩ := HenselianRing.is_henselian P.f P.monic_f a₀ hroot hsimple
  have hqa : q a = σ P.X := by
    exact (Ideal.Quotient.eq.mpr hacongr).trans ha₀
  have hdenom : IsUnit (Polynomial.aeval a P.g) := by
    let : IsLocalHom (Ideal.Quotient.mk I) :=
      isLocalHom_of_le_jacobson HenselianRing.jac
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    change IsUnit (q (Polynomial.aeval a P.g))
    rw [← Polynomial.aeval_algHom_apply, hqa]
    exact hσ.2
  have haP : P.HasMap a := ⟨ha, hdenom⟩
  refine ⟨P.lift a haP, ?_⟩
  apply P.hom_ext
  rw [AlgHom.comp_apply, P.lift_X]
  exact hqa

theorem exists_isStandardEtale_lift
    {S : Type*} [CommRing S] [Algebra R S] [Algebra.IsStandardEtale R S]
    (σ : S →ₐ[R] R ⧸ I) :
    ∃ τ : S →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp τ = σ := by
  let P : StandardEtalePresentation R S :=
    Classical.choice (inferInstance : Nonempty (StandardEtalePresentation R S))
  obtain ⟨τ, hτ⟩ := exists_standardEtale_lift P.P
    (σ.comp P.equivRing.symm.toAlgHom)
  refine ⟨τ.comp P.equivRing.toAlgHom, ?_⟩
  apply AlgHom.ext
  intro s
  change Ideal.Quotient.mk I (τ (P.equivRing s)) = σ s
  calc
    Ideal.Quotient.mk I (τ (P.equivRing s)) =
        σ (P.equivRing.symm (P.equivRing s)) := DFunLike.congr_fun hτ (P.equivRing s)
    _ = σ s := congrArg σ (P.equivRing.symm_apply_apply s)

end ValuationTheory.Henselian

end Src_DotTwoTamePort043

section Src_DotTwoTamePort076

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

def IsCompleteForAbsoluteValue {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  @CompleteSpace K v.uniformSpace

theorem absoluteValue_uniformSpace_eq_toNormedField
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    v.uniformSpace = (AbsoluteValue.toNormedField v).toUniformSpace := by
  let : NormedField K := AbsoluteValue.toNormedField v
  ext s
  rw [(AbsoluteValue.hasBasis_uniformity v).mem_iff,
    Metric.uniformity_basis_dist.mem_iff]
  have hdist : ∀ p : K × K, dist p.1 p.2 = v (p.1 - p.2) := by
    intro p
    change v (-p.1 + p.2) = v (p.1 - p.2)
    simpa [sub_eq_add_neg, add_comm] using (v.map_sub p.1 p.2).symm
  simp [hdist, AbsoluteValue.map_sub]

theorem absoluteValueCompleteness_completeSpace_withAbs_iff_complete
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    CompleteSpace (WithAbs v) ↔ IsCompleteForAbsoluteValue v := by
  let : NormedField K := AbsoluteValue.toNormedField v
  let e : WithAbs v ≃ᵢ K :=
    { toEquiv := (WithAbs.equiv v).toEquiv
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        simp only [dist_eq_norm_sub,
          WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub]
        rfl }
  rw [e.completeSpace_iff]
  change @CompleteSpace K (AbsoluteValue.toNormedField v).toUniformSpace ↔
    @CompleteSpace K v.uniformSpace
  rw [← absoluteValue_uniformSpace_eq_toNormedField v]

theorem completeSpace_withAbs_of_isCompleteForAbsoluteValue
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v) :
    CompleteSpace (WithAbs v) :=
  (absoluteValueCompleteness_completeSpace_withAbs_iff_complete v).2 hcomplete

theorem absoluteValueCompleteness_complete_iff_cauchySeq_converges
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    IsCompleteForAbsoluteValue v ↔
      ∀ u : ℕ → WithAbs v, CauchySeq u →
        ∃ a : WithAbs v, Filter.Tendsto u Filter.atTop (nhds a) := by
  constructor
  · intro hcomplete u hu
    let : CompleteSpace (WithAbs v) :=
      completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
    exact cauchySeq_tendsto_of_complete hu
  · intro hseq
    exact (absoluteValueCompleteness_completeSpace_withAbs_iff_complete v).1
      (Metric.complete_of_cauchySeq_tendsto hseq)

abbrev withAbsNontriviallyNormedField
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    NontriviallyNormedField (WithAbs v) :=
  NontriviallyNormedField.ofNormNeOne
    (by
      rcases hv with ⟨x, hx0, hx1⟩
      refine ⟨(WithAbs.equiv v).symm x, ?_, ?_⟩
      · intro hx
        apply hx0
        simpa using congrArg (WithAbs.equiv v) hx
      · simpa [WithAbs.norm_eq_apply_ofAbs] using hx1)

def finiteExtensionNormFormulaValue
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) : ℝ :=
  Real.rpow (v (Algebra.norm K x)) (1 / (Module.finrank K L : ℝ))

theorem finiteExtensionNormFormulaValue_nonneg
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    0 ≤ finiteExtensionNormFormulaValue v x :=
  Real.rpow_nonneg (v.nonneg _) _

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort076

section Src_DotTwoTensorIntCharpolyDraft

open Polynomial
open scoped TensorProduct
namespace DotTwoMerel

theorem charpoly_int_map_of_baseChange_conj
    {K E W T : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    [AddCommGroup T] [Module E T] [Module.Finite E T]
    (A : Module.End K W) (B : Module.End E T) (e : (E ⊗[K] W) ≃ₗ[E] T)
    (he : e.conj (A.baseChange E) = B) (P : ℤ[X])
    (hP : A.charpoly = P.map (Int.castRingHom K)) : B.charpoly = P.map (Int.castRingHom E) := by
  calc
    _ = (e.conj (A.baseChange E)).charpoly := congrArg (fun f : Module.End E T => f.charpoly) he.symm
    _ = (A.baseChange E).charpoly := LinearEquiv.charpoly_conj e (A.baseChange E)
    _ = A.charpoly.map (algebraMap K E) := LinearMap.charpoly_baseChange A E
    _ = _ := by
      rw [hP, Polynomial.map_map]
      rw [RingHom.ext_int ((algebraMap K E).comp (Int.castRingHom K)) (Int.castRingHom E)]

theorem reciprocal_eigen_integral_of_int_charpoly
    {E T : Type*} [Field E] [AddCommGroup T] [Module E T] [Module.Finite E T]
    (B : Module.End E T) (P : ℤ[X]) (q : ℕ)
    (hP : B.charpoly = P.map (Int.castRingHom E))
    (hRec : ∀ a : E, a ≠ 0 → aeval a P = 0 → IsIntegral ℤ ((q : E) / a))
    (a : E) (ha : a ≠ 0) (he : Module.End.HasEigenvalue B a) : IsIntegral ℤ ((q : E) / a) := by
  have h := (Module.End.hasEigenvalue_iff_isRoot_charpoly B a).mp he
  rw [hP] at h
  change (P.map (algebraMap ℤ E)).eval a = 0 at h
  exact hRec a ha ((Polynomial.eval_map_algebraMap P a).symm.trans h)
end DotTwoMerel

end Src_DotTwoTensorIntCharpolyDraft

section Src_DotTwoToricCharacter

namespace DotTwoMerel

theorem division_action_finrank_le
    {k D V : Type*} [Field k] [DivisionRing D] [Algebra k D]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (act : D →ₐ[k] Module.End k V) {v : V} (hv : v ≠ 0) :
    Module.finrank k D ≤ Module.finrank k V := by
  classical
  let ev : D →ₗ[k] V := (LinearMap.applyₗ (R := k) v).comp act.toLinearMap
  have hzero : ∀ d : D, ev d = 0 → d = 0 := by
    intro d hd
    by_contra hne
    change act d v = 0 at hd
    have hm : act (d⁻¹) * act d = (1 : Module.End k V) := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    have hv' : act (d⁻¹) (act d v) = v :=
      congrArg (fun f : Module.End k V => f v) hm
    rw [hd, map_zero] at hv'
    exact hv hv'.symm
  have hinj : Function.Injective ev := by
    intro a b hab
    exact sub_eq_zero.mp (hzero (a - b) (by rw [map_sub, hab, sub_self]))
  exact LinearMap.finrank_le_finrank_of_injective hinj

theorem toric_character_finrank_zero
    {D V : Type*} [DivisionRing D] [Algebra ℚ D]
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (act : (Dᵐᵒᵖ) →ₐ[ℚ] Module.End ℚ V) {g : ℕ}
    (hg : 0 < g) (hD : Module.finrank ℚ D = 2 * g)
    (hV : Module.finrank ℚ V ≤ g) : Module.finrank ℚ V = 0 := by
  have hDop : Module.finrank ℚ (Dᵐᵒᵖ) = 2 * g :=
    (MulOpposite.opLinearEquiv ℚ (M := D)).finrank_eq.symm.trans hD
  have hz : ∀ v : V, v = 0 := by
    intro v
    by_contra hv
    have hle := division_action_finrank_le act hv
    omega
  let _ : Subsingleton V := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact Module.finrank_eq_zero_of_subsingleton ℚ V

end DotTwoMerel

end Src_DotTwoToricCharacter

section Src_DotTwoTorusNYLL01

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry

variable {S S' : Scheme.{u}}

class IsAbelianScheme (G : CommGrp (Over S)) : Prop extends
    Smooth G.X.hom, IsProper G.X.hom, GeometricallyConnected G.X.hom

namespace GroupSchemes

def baseChange (f : S' ⟶ S) : CommGrp (Over S) ⥤ CommGrp (Over S') where
  obj H :=
    { X := (Over.pullback f).obj H.X
      grp := ((Over.pullback f).mapCommGrp.obj H).grp
      comm := ((Over.pullback f).mapCommGrp.obj H).comm }
  map g := (Over.pullback f).mapCommGrp.map g
  map_id H := (Over.pullback f).mapCommGrp.map_id H
  map_comp g h := (Over.pullback f).mapCommGrp.map_comp g h

theorem baseChange_eq_mapCommGrp (f : S' ⟶ S) :
    baseChange f = (Over.pullback f).mapCommGrp := rfl

theorem baseChange_carrier (f : S' ⟶ S) (G : CommGrp (Over S)) :
    ((baseChange f).obj G).X.left = pullback G.X.hom f := rfl

theorem baseChange_toBase (f : S' ⟶ S) (G : CommGrp (Over S)) :
    ((baseChange f).obj G).X.hom = pullback.snd G.X.hom f := rfl

def product (G H : CommGrp (Over S)) : CommGrp (Over S) :=
  ⟨G.X ⊗ H.X⟩

theorem product_toBase (G H : CommGrp (Over S)) :
    (product G H).X.hom = pullback.fst G.X.hom H.X.hom ≫ G.X.hom := rfl

theorem property_of_overIso (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    {X Y : Over S} (e : X ≅ Y) (h : P X.hom) : P Y.hom := by
  have hs : e.inv.left ≫ X.hom = Y.hom ≫ 𝟙 S := by
    rw [Category.comp_id]
    exact Over.w e.inv
  exact P.of_isPullback (IsPullback.of_horiz_isIso (CommSq.mk hs)) h

end GroupSchemes

namespace IsAbelianScheme

variable {G H : CommGrp (Over S)}

theorem of_iso (e : G ≅ H) [IsAbelianScheme G] : IsAbelianScheme H where
  toSmooth := GroupSchemes.property_of_overIso (@Smooth) ((CommGrp.forget _).mapIso e)
    (inferInstanceAs (Smooth G.X.hom))
  toIsProper := GroupSchemes.property_of_overIso (@IsProper) ((CommGrp.forget _).mapIso e)
    (inferInstanceAs (IsProper G.X.hom))
  toGeometricallyConnected := GroupSchemes.property_of_overIso (@GeometricallyConnected)
    ((CommGrp.forget _).mapIso e) (inferInstanceAs (GeometricallyConnected G.X.hom))

theorem iso_iff (e : G ≅ H) : IsAbelianScheme G ↔ IsAbelianScheme H :=
  ⟨fun _ => of_iso e, fun _ => of_iso e.symm⟩

instance baseChange (f : S' ⟶ S) [IsAbelianScheme G] :
    IsAbelianScheme ((GroupSchemes.baseChange f).obj G) where
  toSmooth := by
    change Smooth (pullback.snd G.X.hom f)
    infer_instance
  toIsProper := by
    change IsProper (pullback.snd G.X.hom f)
    infer_instance
  toGeometricallyConnected := by
    change GeometricallyConnected (pullback.snd G.X.hom f)
    infer_instance

instance product [IsAbelianScheme G] [IsAbelianScheme H] :
    IsAbelianScheme (GroupSchemes.product G H) where
  toSmooth := by
    change Smooth (pullback.fst G.X.hom H.X.hom ≫ G.X.hom)
    infer_instance
  toIsProper := by
    change IsProper (pullback.fst G.X.hom H.X.hom ≫ G.X.hom)
    infer_instance
  toGeometricallyConnected := by
    change GeometricallyConnected (pullback.fst G.X.hom H.X.hom ≫ G.X.hom)
    exact GeometricallyConnected.comp _ _

end IsAbelianScheme

end AlgebraicGeometry

end

end Src_DotTwoTorusNYLL01

section Src_DotTwoValuativeExtension

open AlgebraicGeometry CategoryTheory

namespace DotTwoMerel

universe u

theorem proper_unique_valuative_lift
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (q : ValuativeCommSq f) :
    Nonempty (Unique q.commSq.LiftStruct) := by
  have hp : IsProper f := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  have hc : ValuativeCriterion f := hp.1.1.1
  exact hc q

theorem proper_existsUnique_extension
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (a : Spec (CommRingCat.of K) ⟶ X) (b : Spec (CommRingCat.of R) ⟶ Y)
    (h : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ b) :
    ∃! s : Spec (CommRingCat.of R) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = a ∧ s ≫ f = b := by
  let q : ValuativeCommSq f := {
    R := R
    K := K
    i₁ := a
    i₂ := b
    commSq := ⟨h⟩ }
  obtain ⟨hu⟩ := proper_unique_valuative_lift f q
  let _ : Unique q.commSq.LiftStruct := hu
  let s : q.commSq.LiftStruct := default
  refine ⟨s.l, ⟨s.fac_left, s.fac_right⟩, ?_⟩
  intro t ht
  let T : q.commSq.LiftStruct := ⟨t, ht.1, ht.2⟩
  exact congrArg (fun l : q.commSq.LiftStruct => l.l) (hu.uniq T)

theorem proper_residue_eq_of_extensions
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (a : Spec (CommRingCat.of K) ⟶ X) (b : Spec (CommRingCat.of R) ⟶ Y)
    (h : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ b)
    (s t : Spec (CommRingCat.of R) ⟶ X)
    (hs : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = a ∧ s ≫ f = b)
    (ht : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ t = a ∧ t ≫ f = b) :
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ s =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ t := by
  obtain ⟨w, _, hw⟩ := proper_existsUnique_extension f a b h
  rw [hw s hs, hw t ht]

end DotTwoMerel

end Src_DotTwoValuativeExtension
