import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M018
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M116

section Src_DotTwoActualChevalleyDimensionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel.MarkedChevalleyActionDraft.ActualChevalley

universe u
variable {k : Type u} [Field k] {G : CG k} (E : ActualChevalley G)

theorem kernelDim_le {g : ℕ} (hG : topologicalKrullDim G.X.left ≤ (g : WithBot ℕ∞)) :
    E.h ≤ g := by
  let _ : SmoothOfRelativeDimension E.h E.affine.X.hom := E.affine_dim
  let _ : Nonempty E.affine.X.left := E.affine_connected.toNonempty
  let _ : IsClosedImmersion E.inclusion.hom.hom.hom.left := E.inclusion_closed
  have hinc : topologicalKrullDim E.affine.X.left ≤ topologicalKrullDim G.X.left :=
    E.inclusion.hom.hom.hom.left.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  have h := (SmoothOfRelativeDimension.le_topologicalKrullDim E.affine.X.hom E.h).trans
    (hinc.trans hG)
  exact_mod_cast h

end DotTwoMerel.MarkedChevalleyActionDraft.ActualChevalley

end Src_DotTwoActualChevalleyDimensionDraft

section Src_DotTwoChevalleyPort010

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicCurve

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {K : Type u} [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

theorem functionFieldMap_baseToFunctionField
    (c : X ⟶ Spec (.of K)) (f : Y ⟶ X) (hf : DenseRange f) (a : K) :
    f.functionFieldMap hf (baseToFunctionField c a) =
      baseToFunctionField (f ≫ c) a := by
  have : Nonempty (⊤ : X.Opens) :=
    ⟨⟨Classical.choice (inferInstance : Nonempty X), trivial⟩⟩
  have : Nonempty (⊤ : Y.Opens) :=
    ⟨⟨Classical.choice (inferInstance : Nonempty Y), trivial⟩⟩
  have h := DFunLike.congr_fun (f.functionFieldMap_comp_germToFunctionField_top hf)
    (c.appTop ((Scheme.ΓSpecIso (.of K)).inv a))
  change f.functionFieldMap hf (baseToFunctionField c a) =
    Y.germToFunctionField ⊤ (f.appTop (c.appTop ((Scheme.ΓSpecIso (.of K)).inv a))) at h
  change f.functionFieldMap hf (baseToFunctionField c a) =
    Y.germToFunctionField ⊤ ((f ≫ c).appTop ((Scheme.ΓSpecIso (.of K)).inv a))
  rw [Scheme.Hom.comp_appTop]
  exact h

def functionFieldAlgHomOver
    (c : X ⟶ Spec (.of K)) (f : Y ⟶ X) (hf : DenseRange f) :
    let : Algebra K X.functionField := (baseToFunctionField c).toAlgebra
    let : Algebra K Y.functionField := (baseToFunctionField (f ≫ c)).toAlgebra
    X.functionField →ₐ[K] Y.functionField := by
  intro targetAlgebra sourceAlgebra
  exact
    { f.functionFieldMap hf with
      commutes' := functionFieldMap_baseToFunctionField c f hf }

end AlgebraicGeometry.Scheme.Hom

end

end Src_DotTwoChevalleyPort010

section Src_DotTwoChevalleyPort015

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.bijective_appTop_pullback_snd_of_bijective_appTop

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

end bijective_appTop_pullback_snd_of_bijective_appTop
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.bijective_appTop_pullback_snd_of_bijective_appTop
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
universe u
open AlgebraicCurves.Geometry.Schemes.Proofs in
open isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct in
theorem AlgebraicGeometry.bijective_appTop_pullback_snd_of_bijective_appTop
    {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
    [CompactSpace X] [QuasiSeparatedSpace X]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (A : Type u) [CommRing A] [Algebra k A] :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop).hom :=
  FBC0.bijective_appTop_snd fX hX A
end
end ProofImplementation

end Src_DotTwoChevalleyPort015

section Src_DotTwoChevalleyPort031

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve

structure CurveModel (K : Type u) [Field K] (L : Type v) [Field L] [Algebra K L] where

  C : Scheme.{u}

  toBase : C ⟶ Spec (CommRingCat.of K)

  [isIntegral : IsIntegral C]

  [isProper : IsProper toBase]

  [smooth : SmoothOfRelativeDimension 1 toBase]

  ffEquiv : L ≃+* C.functionField

  ffEquiv_algebraMap : ∀ a : K, ffEquiv (algebraMap K L a) = baseToFunctionField toBase a

  placeOfPoint : closedPoints C → Place K L

  placeOfPoint_bijective : Function.Bijective placeOfPoint

  range_stalk_eq : ∀ x : closedPoints C,
    ((ffEquiv.symm : C.functionField ≃+* L).toRingHom.comp
        (algebraMap (C.presheaf.stalk x.1) C.functionField)).range =
      (placeOfPoint x).toValuationSubring.toSubring

  finset_subset_affineOpen : ∀ F : Finset C, ∃ U : C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U

namespace CurveModel

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

instance instIsIntegralC (M : CurveModel K L) : IsIntegral M.C := M.isIntegral

instance instIsProperToBase (M : CurveModel K L) : IsProper M.toBase := M.isProper

instance instSmoothToBase (M : CurveModel K L) : SmoothOfRelativeDimension 1 M.toBase := M.smooth

abbrev functionFieldAlgebra (M : CurveModel K L) : Algebra K M.C.functionField :=
  (baseToFunctionField M.toBase).toAlgebra

def ffAlgEquiv (M : CurveModel K L) :
    letI := M.functionFieldAlgebra
    L ≃ₐ[K] M.C.functionField :=
  letI := M.functionFieldAlgebra
  AlgEquiv.ofRingEquiv (f := M.ffEquiv) M.ffEquiv_algebraMap

theorem ffAlgEquiv_apply (M : CurveModel K L) (f : L) : M.ffAlgEquiv f = M.ffEquiv f := rfl

def placeEquiv (M : CurveModel K L) : closedPoints M.C ≃ Place K L :=
  Equiv.ofBijective M.placeOfPoint M.placeOfPoint_bijective

theorem placeEquiv_apply (M : CurveModel K L) (x : closedPoints M.C) :
    M.placeEquiv x = M.placeOfPoint x := rfl

def pointEquivPlace [IsAlgClosed K] (M : CurveModel K L) :
    {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _} ≃ Place K L :=
  (pointEquivClosedPoint M.toBase).trans M.placeEquiv

theorem pointEquivPlace_apply [IsAlgClosed K] (M : CurveModel K L)
    (p : {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) :
    M.pointEquivPlace p = M.placeOfPoint (pointEquivClosedPoint M.toBase p) := rfl

end CurveModel

end AlgebraicCurve

end

end Src_DotTwoChevalleyPort031

section Src_DotTwoCoalgebraCoefficientMatrixDraft

open scoped BigOperators TensorProduct

namespace DotTwoMerel
noncomputable section

universe u v

open AbelianVarieties.NOSProofs.Reduction_Support_CommutativeAlgebra_CoalgebraExistsFiniteDimensionalLeComulMemSpan.S17Tb0 in
theorem exists_faithful_coalgebra_coefficientMatrix
    (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A]
    [Coalgebra k A] [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (a : Matrix (Fin n) (Fin n) A),
      (∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j) ∧
      (∀ i j, Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0) ∧
      Algebra.adjoin k (Set.range (Function.uncurry a)) = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k A).out
  obtain ⟨D, hDfin, hsD, hD⟩ := exists_finiteSubcoalgebra_containing_finset (k := k) s
  letI : FiniteDimensional k D := hDfin
  let n := Module.finrank k D
  let b : Module.Basis (Fin n) k D := Module.finBasis k D
  let e (i : Fin n) : A := (b i).val
  have hspan : Submodule.span k (Set.range e) = D := by
    change Submodule.span k (Set.range (D.subtype ∘ b)) = D
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hext : ∀ i : Fin n, ∃ p : A →ₗ[k] k, p ∘ₗ D.subtype = b.coord i :=
    fun i => LinearMap.exists_extend (b.coord i)
  choose p hp using hext
  have hp' (i j : Fin n) : p i (e j) = if i = j then 1 else 0 := by
    have h := congrArg (fun f : D →ₗ[k] k => f (b j)) (hp i)
    change p i (e j) = b.coord i (b j) at h
    rw [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  let a : Matrix (Fin n) (Fin n) A := fun i j =>
    cR (p j) (Coalgebra.comul (R := k) (e i))
  have hΔ (i : Fin n) : Coalgebra.comul (R := k) (e i) =
      ∑ j, a i j ⊗ₜ[k] e j := by
    apply eq_sum_cR_tmul e p hp' D
    rw [hspan]
    exact hD _ (b i).2
  refine ⟨n, a, ?_, ?_, ?_⟩
  · intro i j
    have h := congrArg (LinearMap.lTensor A (cR (p j)))
      (Coalgebra.coassoc_apply (R := k) (e i))
    rw [hΔ i] at h
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      lTensor_cR_assoc, hp', ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  · intro i j
    have h := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) (e i))
    rw [hΔ i] at h
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul] at h
    have heval : p j (∑ l, Coalgebra.counit (R := k) (a i l) • e l) =
        Coalgebra.counit (R := k) (a i j) := by
      rw [map_sum, Finset.sum_eq_single j]
      · rw [map_smul, hp', if_pos rfl, smul_eq_mul, mul_one]
      · intro l _ hlj
        rw [map_smul, hp', if_neg (Ne.symm hlj), smul_zero]
      · simp
    have h' := congrArg (fun x : A => p j x) h
    rw [heval, hp'] at h'
    simpa only [eq_comm] using h'
  · let B : Subalgebra k A := Algebra.adjoin k (Set.range (Function.uncurry a))
    have hemem (i : Fin n) : e i ∈ B := by
      have h := congrArg (TensorProduct.rid k A)
        (Coalgebra.lTensor_counit_comul (R := k) (e i))
      rw [hΔ i] at h
      simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] at h
      rw [← h]
      simp_rw [Algebra.smul_def]
      exact B.sum_mem fun j _ => B.mul_mem (B.algebraMap_mem _)
        (Algebra.subset_adjoin ⟨(i,j), rfl⟩)
    have hDB : D ≤ B.toSubmodule := by
      rw [← hspan]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hemem i)
    apply top_unique
    rw [← hs]
    exact Algebra.adjoin_le (fun x hx => hDB (hsD x hx))

end
end DotTwoMerel

end Src_DotTwoCoalgebraCoefficientMatrixDraft

section Src_DotTwoCommonTorsionGeneratorDraft

namespace DotTwoMerel

noncomputable def rangeMapOfKerLe {G H J : Type*} [Group G] [Group H] [Group J]
    (f : G →* H) (g : G →* J) (h : f.ker ≤ g.ker) : f.range →* g.range :=
  (QuotientGroup.lift f.ker g.rangeRestrict (by simpa only [MonoidHom.ker_rangeRestrict] using h)).comp
    (QuotientGroup.quotientKerEquivRange f).symm.toMonoidHom

@[simp] theorem rangeMapOfKerLe_apply {G H J : Type*} [Group G] [Group H] [Group J]
    (f : G →* H) (g : G →* J) (h : f.ker ≤ g.ker) (x : G) :
    rangeMapOfKerLe f g h (f.rangeRestrict x) = g.rangeRestrict x := by
  let e := QuotientGroup.quotientKerEquivRange f
  have he : e (QuotientGroup.mk' f.ker x) = f.rangeRestrict x := rfl
  change (QuotientGroup.lift f.ker g.rangeRestrict
    (by simpa only [MonoidHom.ker_rangeRestrict] using h)) (e.symm (f.rangeRestrict x)) = _
  rw [← he, e.symm_apply_apply]
  rfl

theorem levelTorsPerm_ker_le {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (l : ℕ) {n m : ℕ} (h : n ≤ m) :
    (levelTorsPerm G A (l ^ m)).ker ≤ (levelTorsPerm G A (l ^ n)).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro x
  have hxm : l ^ m • x.val = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_comm, mul_nsmul', x.property, smul_zero]
  let y : LevelTors A (l ^ m) := ⟨x.val, hxm⟩
  apply Subtype.ext
  have hh := MonoidHom.mem_ker.mp hg
  exact congrArg (fun p : Equiv.Perm (LevelTors A (l ^ m)) => (p y).val) hh

theorem exists_common_levelTorsion_fixed_generator
    {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (l : ℕ) [Fact l.Prime]
    (h1 : ∀ (g : G) (x : A), l • x = 0 → g • x = x)
    (hC : ∀ n : ℕ, IsCyclic (levelTorsPerm G A (l ^ n)).range) :
    ∃ s : G, ∀ (n : ℕ) (x : A), l ^ n • x = 0 → s • x = x → ∀ g : G, g • x = x := by
  classical
  let r (n : ℕ) := levelTorsPerm G A (l ^ n)
  have htriv (n : ℕ) (hn : ¬ Nontrivial (r n).range) (x : A) (hx : l ^ n • x = 0)
      (g : G) : g • x = x := by
    letI : Subsingleton (r n).range := not_nontrivial_iff_subsingleton.mp hn
    let y : LevelTors A (l ^ n) := ⟨x, hx⟩
    have hh : (r n).rangeRestrict g = 1 := Subsingleton.elim _ _
    exact congrArg (fun z : (r n).range => ((z : Equiv.Perm (LevelTors A (l ^ n))) y).val) hh
  by_cases H : ∃ n : ℕ, Nontrivial (r n).range
  · let m := Nat.find H
    letI : Nontrivial (r m).range := Nat.find_spec H
    obtain ⟨c, hc⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := (r m).range)).mp (hC m)
    obtain ⟨s, hs⟩ := (r m).rangeRestrict_surjective c
    refine ⟨s, ?_⟩
    intro n x hx hsx g
    by_cases hmn : m ≤ n
    · let f := rangeMapOfKerLe (r n) (r m) (levelTorsPerm_ker_le l hmn)
      have hf : f ((r n).rangeRestrict s) = c :=
        (rangeMapOfKerLe_apply (r n) (r m) (levelTorsPerm_ker_le l hmn) s).trans hs
      letI : IsCyclic (r n).range := hC n
      have hpn : IsPGroup l (r n).range := levelTorsPerm_range_isPGroup l h1 n
      letI : Finite (r n).range := by
        obtain ⟨a, ha⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := (r n).range)).mp (hC n)
        obtain ⟨j, hj⟩ := hpn a
        have haFin : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr
          ⟨l ^ j, pow_pos (Fact.out : l.Prime).pos j, hj⟩
        apply Nat.finite_of_card_ne_zero
        rw [← orderOf_eq_card_of_zpowers_eq_top ha]
        exact Nat.ne_of_gt haFin.orderOf_pos
      have hgen := zpowers_eq_top_of_map_eq_top_of_cyclic_pgroup l
        (levelTorsPerm_range_isPGroup l h1 n) f ((r n).rangeRestrict s)
        (show Subgroup.zpowers (f ((r n).rangeRestrict s)) = ⊤ by rw [hf]; exact hc)
      let y : LevelTors A (l ^ n) := ⟨x, hx⟩
      let P := MulAction.stabilizer ((r n).range) y
      have hsP : (r n).rangeRestrict s ∈ P :=
        MulAction.mem_stabilizer_iff.mpr (Subtype.ext hsx)
      have hsub : Subgroup.zpowers ((r n).rangeRestrict s) ≤ P := Subgroup.zpowers_le.mpr hsP
      have hgP : (r n).rangeRestrict g ∈ P := by
        apply hsub
        rw [hgen]
        exact Subgroup.mem_top _
      exact congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hgP)
    · exact htriv n (Nat.find_min H (Nat.lt_of_not_ge hmn)) x hx g
  · exact ⟨1, fun n x hx _ g => htriv n (fun hn => H ⟨n, hn⟩) x hx g⟩

end DotTwoMerel

end Src_DotTwoCommonTorsionGeneratorDraft

section Src_DotTwoFiniteFieldSchemeFrobeniusPowerDraft

open AlgebraicGeometry CategoryTheory

namespace DotTwoMerel

def FiniteFieldSchemePowerRule
    {k : Type} [Field k] [Fintype k] {X : Over (Spec (CommRingCat.of k))}
    (F : X ⟶ X) : Prop :=
  ∀ (L : Type) [CommRing L] (σ : L →+* L),
    (∀ a : L, σ a = a ^ Fintype.card k) →
    ∀ x : Spec (CommRingCat.of L) ⟶ X.left,
      x ≫ F.left = Spec.map (CommRingCat.ofHom σ) ≫ x

theorem exists_finiteFieldSchemeFrobenius_of_power
    {k : Type} [Field k] [Fintype k] (X : Over (Spec (CommRingCat.of k))) :
    ∃ F : X ⟶ X, FiniteFieldSchemePowerRule F := by
  obtain ⟨F, hF⟩ := exists_finiteFieldSchemeFrobenius X
  refine ⟨F, fun L _ σ hσ x => ?_⟩
  exact (hF _ x).trans (congrArg (fun f => f ≫ x)
    (FiniteFieldAffineFrobenius.affineFrobenius_eq_of_power (x ≫ X.hom) σ hσ))

end DotTwoMerel

end Src_DotTwoFiniteFieldSchemeFrobeniusPowerDraft

section Src_DotTwoFlatUnipotentSetupDraft

open Polynomial
open scoped TensorProduct
namespace DotTwoMerel

theorem flatBaseChange_unipotent_setup
    {K E V : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (U : Module.End K V) (F : V ≃ₗ[K] V)
    (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (q : ℕ) (hU : IsNilpotent U) (hH : U.ker ≤ U.ker.comap F.symm.toLinearMap)
    (hConj : F.toLinearMap * U * F.symm.toLinearMap = (1 + U) ^ q - 1) :
    let UE : Module.End E (E ⊗[K] V) := U.baseChange E
    let FE : (E ⊗[K] V) ≃ₗ[E] (E ⊗[K] V) := F.baseChange K E V V
    IsNilpotent UE ∧ (UE.ker ≤ UE.ker.comap FE.toLinearMap) ∧
      (UE.ker ≤ UE.ker.comap FE.symm.toLinearMap) ∧
      FE.toLinearMap * UE * FE.symm.toLinearMap = (1 + UE) ^ q - 1 := by
  intro UE FE
  have hi : FE.symm.toLinearMap = F.symm.toLinearMap.baseChange E := by
    change (F.baseChange K E V V).symm.toLinearMap = _
    rw [← LinearEquiv.baseChange_symm] <;> rfl
  let hFE : UE.ker ≤ UE.ker.comap FE.toLinearMap := flatBaseChangeKer_stable E U _ hF
  have hHE : UE.ker ≤ UE.ker.comap FE.symm.toLinearMap := by
    rw [hi]
    exact flatBaseChangeKer_stable E U _ hH
  have hUE : IsNilpotent UE := hU.map (Module.End.baseChangeHom K E V)
  have hConjE : FE.toLinearMap * UE * FE.symm.toLinearMap = (1 + UE) ^ q - 1 := by
    rw [hi]
    change (F.toLinearMap.baseChange E) * (U.baseChange E) * (F.symm.toLinearMap.baseChange E) = (1 + U.baseChange E)^q - 1
    simpa only [LinearMap.baseChange_mul, LinearMap.baseChange_pow, LinearMap.baseChange_add,
      LinearMap.baseChange_sub, LinearMap.baseChange_one] using
      congrArg (fun u : Module.End K V => u.baseChange E) hConj
  exact ⟨hUE, hFE, hHE, hConjE⟩

theorem exists_flat_baseChange_kernel_conj
    {K E V : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (U : Module.End K V) (F : V ≃ₗ[K] V)
    (hF : U.ker ≤ U.ker.comap F.toLinearMap) :
    let UE : Module.End E (E ⊗[K] V) := U.baseChange E
    let FE : (E ⊗[K] V) ≃ₗ[E] (E ⊗[K] V) := F.baseChange K E V V
    ∀ hFE : UE.ker ≤ UE.ker.comap FE.toLinearMap,
    ∃ e : (E ⊗[K] ↥U.ker) ≃ₗ[E] ↥UE.ker,
       e.conj ((F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)).baseChange E) = (FE.toLinearMap.restrict (p := UE.ker) (q := UE.ker) (fun _ hx => hFE hx)) := by
  intro UE FE hFE
  let e : (E ⊗[K] ↥U.ker) ≃ₗ[E] ↥UE.ker := flatBaseChangeKerEquiv E U
  let A : Module.End K ↥U.ker := F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)
  let AE : Module.End E ↥UE.ker := FE.toLinearMap.restrict (p := UE.ker) (q := UE.ker) (fun _ hx => hFE hx)
  have he : e.toLinearMap.comp (A.baseChange E) = AE.comp e.toLinearMap :=
    flatBaseChangeKerEquiv_natural E U F.toLinearMap hF hFE
  have hCE : e.conj (A.baseChange E) = AE := by
    apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun he (e.symm x)
    change e (A.baseChange E (e.symm x)) = AE (e (e.symm x)) at h
    calc
      e.conj (A.baseChange E) x = e (A.baseChange E (e.symm x)) := rfl
      _ = AE (e (e.symm x)) := h
      _ = AE x := congrArg AE (e.apply_symm_apply x)
  exact ⟨e, hCE⟩

theorem flatBaseChange_end_eq_zero
    {K E V : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (U : Module.End K V) (h : U.baseChange E = 0) : U = 0 := by
  apply LinearMap.baseChangeHom_injective (R := K) (S := E) (M := V) (N := V)
  change U.baseChange E = (0 : Module.End K V).baseChange E
  rwa [LinearMap.baseChange_zero]

end DotTwoMerel

end Src_DotTwoFlatUnipotentSetupDraft

section Src_DotTwoIdentityNYLL06

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

abbrev baseChangeScheme (f : A ⟶ Spec (CommRingCat.of R)) : Scheme.{u} :=
  pullback f ι

abbrev baseChangeStr (f : A ⟶ Spec (CommRingCat.of R)) :
    baseChangeScheme ι f ⟶ Spec (CommRingCat.of R') :=
  pullback.snd f ι

def baseChangePointToBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (x : SchemeHomOver t' (baseChangeStr ι f)) : SchemeHomOver (t' ≫ ι) f :=
  ⟨x.1 ≫ pullback.fst f ι, by rw [Category.assoc, pullback.condition, ← Category.assoc, x.2]⟩

def baseChangePointOfBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (y : SchemeHomOver (t' ≫ ι) f) : SchemeHomOver t' (baseChangeStr ι f) :=
  ⟨pullback.lift y.1 t' y.2, pullback.lift_snd _ _ _⟩
@[simp]
theorem baseChangePointToBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (x : SchemeHomOver t' (baseChangeStr ι f)) :
    (baseChangePointToBase ι x).1 = x.1 ≫ pullback.fst f ι :=
  rfl
@[simp]
theorem baseChangePointOfBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (y : SchemeHomOver (t' ≫ ι) f) :
    (baseChangePointOfBase ι y).1 = pullback.lift y.1 t' y.2 :=
  rfl
@[simp]
theorem baseChangePointToBase_ofBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (y : SchemeHomOver (t' ≫ ι) f) :
    baseChangePointToBase ι (baseChangePointOfBase ι y) = y :=
  Subtype.ext (pullback.lift_fst _ _ _)
@[simp]
theorem baseChangePointOfBase_toBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (x : SchemeHomOver t' (baseChangeStr ι f)) :
    baseChangePointOfBase ι (baseChangePointToBase ι x) = x := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [baseChangePointOfBase_coe, pullback.lift_fst, baseChangePointToBase_coe]
  · rw [baseChangePointOfBase_coe, pullback.lift_snd]
    exact x.2.symm

def baseChangePointEquiv {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R')) :
    SchemeHomOver t' (baseChangeStr ι f) ≃ SchemeHomOver (t' ≫ ι) f where
  toFun := baseChangePointToBase ι
  invFun := baseChangePointOfBase ι
  left_inv := baseChangePointOfBase_toBase ι
  right_inv := baseChangePointToBase_ofBase ι

theorem baseChangePointToBase_schemeHomOverComp {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R')) (t' : T' ⟶ Spec (CommRingCat.of R')) (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (x : SchemeHomOver t (baseChangeStr ι f)) :
    baseChangePointToBase ι (schemeHomOverComp ψ hψ x) =
      schemeHomOverComp ψ (by rw [← Category.assoc, hψ]) (baseChangePointToBase ι x) :=
  Subtype.ext (Category.assoc _ _ _)

theorem baseChangePointToBase_comp_fibreRestrictAlong {B : Scheme.{u}}
    {g : B ⟶ Spec (CommRingCat.of R)} (φ : SchemeHomOver g f)
    {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')} (x : SchemeHomOver t' (baseChangeStr ι g))
      :
    baseChangePointToBase ι (NeronModelInfra.schemeHomOverComp x (fibreRestrictAlong ι f g φ)) =
      NeronModelInfra.schemeHomOverComp (baseChangePointToBase ι x) φ := by
  apply Subtype.ext
  simp only [baseChangePointToBase_coe, NeronModelInfra.schemeHomOverComp_coe, Category.assoc,
    fibreRestrictAlong_coe_comp_fst]

end GoodReductionJacobian.RelativeGroupLaw

end

end Src_DotTwoIdentityNYLL06

section Src_DotTwoImageNYLL02

noncomputable section

universe u

open CategoryTheory hiding IsConnected
open AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian

section AbstractCarriers

variable (R : Type u) [CommRing R]

structure AbelianSchemePropertyBundle {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R)) :
    Prop where

  smooth : Smooth f

  proper : IsProper f

  connectedFibres : ∀ s : Spec (CommRingCat.of R), IsConnected (f.base ⁻¹' {s})

  hasGroupLaw : Nonempty (RelativeGroupLaw R f)

end AbstractCarriers

end GoodReductionJacobian

end

end Src_DotTwoImageNYLL02

section Src_DotTwoImageNYLL10

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.GroupSchemes

variable (R : Type u) [CommRing R]

def splitTorusZeroHopfIso :
    CommHopfAlgCat.of R R ≅ CommHopfAlgCat.of R (splitTorusAlgebra R 0) :=
  CommHopfAlgCat.isoMk
    (AddMonoidAlgebra.bialgEquivOfSubsingleton (R := R) (Fin 0 → ℤ)).symm

def hopfSpecUnderlyingIso {A B : CommHopfAlgCat.{u} R} (e : A ≅ B) :
    ((hopfSpec (CommRingCat.of R)).obj (op B)).X ≅
      ((hopfSpec (CommRingCat.of R)).obj (op A)).X :=
  (Grp.forget (Over (Spec (CommRingCat.of R)))).mapIso
    ((hopfSpec (CommRingCat.of R)).mapIso e.op)

def hopfSpecSelfBaseIso :
    ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R R))).X ≅
      Over.mk (𝟙 (Spec (CommRingCat.of R))) := by
  refine Over.isoMk (Iso.refl (Spec (CommRingCat.of R))) ?_
  change 𝟙 (Spec (CommRingCat.of R)) ≫ 𝟙 _ =
    Spec.map (CommRingCat.ofHom (algebraMap R R))
  rw [Category.id_comp, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

def splitTorusZeroBaseIso : (splitTorus R 0).X ≅ Over.mk (𝟙 (Spec (CommRingCat.of R))) :=
  hopfSpecUnderlyingIso R (splitTorusZeroHopfIso R) ≪≫ hopfSpecSelfBaseIso R

def splitTorusZeroIsTerminal : IsTerminal (splitTorus R 0).X :=
  Over.mkIdTerminal.ofIso (splitTorusZeroBaseIso R).symm

end AlgebraicGeometry.GroupSchemes

end

end Src_DotTwoImageNYLL10

section Src_DotTwoInertiaFixedTateRestrictionDraft

namespace DotTwoMerel

universe u v w i

def fixedTestPointSubgroup {B : Type v} [AddCommGroup B] {I : Type i}
    (act : I → B →+ B) : AddSubgroup B where
  carrier := {x | ∀ a, act a x = x}
  zero_mem' := fun a => (act a).map_zero; add_mem' := fun {x y} hx hy a => by rw [map_add, hx a, hy a]
  neg_mem' := fun {x} hx a => by rw [map_neg, hx a]

theorem mem_range_fixedTate_subtype_iff
    {B : Type v} [AddCommGroup B] {I : Type i} (act : I → B →+ B)
    (ℓ : ℕ) [Fact ℓ.Prime] (x : TateModule ℓ B) :
    x ∈ (TateModule.map ℓ (fixedTestPointSubgroup act).subtype).range ↔
      ∀ a, TateModule.map ℓ (act a) x = x := by
  constructor
  · rintro ⟨y, rfl⟩ a
    apply Subtype.ext
    funext n
    exact ((y : ℕ → fixedTestPointSubgroup act) n).2 a
  · intro hx
    let y (n : ℕ) : fixedTestPointSubgroup act := ⟨(x : ℕ → B) n,
      fun a => congrArg (fun z : TateModule ℓ B => (z : ℕ → B) n) (hx a)⟩
    let z : TateModule ℓ (fixedTestPointSubgroup act) := ⟨y, fun n =>
      ⟨Subtype.ext (TateModule.torsion x n), Subtype.ext (TateModule.compat x n)⟩⟩
    exact ⟨z, Subtype.ext (funext fun _ => rfl)⟩

def fixedTateGenericPointMap {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (g : A →+ B) (F : AddSubgroup B) : F.comap g →+ F where
  toFun x := ⟨g x.1, x.2⟩
  map_zero' := Subtype.ext g.map_zero
  map_add' x y := Subtype.ext (g.map_add x.1 y.1)

def fixedTateResiduePointMap {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : A →+ B) (r : A →+ C) (F : AddSubgroup B) : F.comap g →+ C :=
  r.comp (F.comap g).subtype

theorem exists_fixedTateSpecializationEquiv_of_pointLifts
    {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ℓ : ℕ) [Fact ℓ.Prime] (g : A →+ B) (r : A →+ C) (F : AddSubgroup B)
    (hg : Function.Injective g)
    (hFixed : ∀ (n : ℕ) (x : A), ℓ ^ n • x = 0 → g x ∈ F)
    (hGen : ∀ (n : ℕ) (y : F), ℓ ^ n • (y : B) = 0 →
      ∃ x : A, ℓ ^ n • x = 0 ∧ g x = (y : B))
    (hRed : ∀ (n : ℕ) (y : C), ℓ ^ n • y = 0 →
      ∃! x : A, ℓ ^ n • x = 0 ∧ r x = y) :
    Function.Bijective (TateModule.map ℓ (fixedTateGenericPointMap g F)) ∧
    ∃ e : TateModule ℓ F ≃ₗ[ℤ_[ℓ]] TateModule ℓ C,
      e.toLinearMap.comp (TateModule.map ℓ (fixedTateGenericPointMap g F)) =
        TateModule.map ℓ (fixedTateResiduePointMap g r F) := by
  let g₀ := fixedTateGenericPointMap g F
  let r₀ := fixedTateResiduePointMap g r F
  have hg₀ := tateMap_bijective_of_unique_torsion_lifts ℓ g₀ (by
    intro n y hy
    obtain ⟨x, hx, hxy⟩ := hGen n y (congrArg Subtype.val hy)
    refine ⟨⟨x, hFixed n x hx⟩, ⟨Subtype.ext hx, Subtype.ext hxy⟩, ?_⟩
    intro z hz
    exact Subtype.ext (hg ((congrArg Subtype.val hz.2).trans hxy.symm)))
  have hr₀ := tateMap_bijective_of_unique_torsion_lifts ℓ r₀ (by
    intro n y hy
    obtain ⟨x, ⟨hx, hxy⟩, hu⟩ := hRed n y hy
    refine ⟨⟨x, hFixed n x hx⟩, ⟨Subtype.ext hx, hxy⟩, ?_⟩
    intro z hz
    exact Subtype.ext (hu _ ⟨congrArg Subtype.val hz.1, hz.2⟩))
  let eg := LinearEquiv.ofBijective (TateModule.map ℓ g₀) hg₀
  let er := LinearEquiv.ofBijective (TateModule.map ℓ r₀) hr₀
  refine ⟨hg₀, eg.symm.trans er, ?_⟩
  apply LinearMap.ext
  intro x
  change er (eg.symm (eg x)) = er x
  rw [eg.symm_apply_apply]

theorem fixedTateSpecialization_naturality_of_pointSquares
    {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ℓ : ℕ) [Fact ℓ.Prime] (g : A →+ B) (r : A →+ C) (F : AddSubgroup B)
    (a : A →+ A) (b : B →+ B) (c : C →+ C)
    (hg : g.comp a = b.comp g) (hr : r.comp a = c.comp r)
    (hb : ∀ y ∈ F, b y ∈ F)
    (hgs : Function.Surjective (TateModule.map ℓ (fixedTateGenericPointMap g F)))
    (s : TateModule ℓ F →ₗ[ℤ_[ℓ]] TateModule ℓ C)
    (hs : s.comp (TateModule.map ℓ (fixedTateGenericPointMap g F)) =
      TateModule.map ℓ (fixedTateResiduePointMap g r F)) :
    let b₀ : F →+ F :=
      { toFun := fun x => ⟨b x.1, hb x.1 x.2⟩
        map_zero' := Subtype.ext b.map_zero
        map_add' := fun x y => Subtype.ext (b.map_add x.1 y.1) }
    s.comp (TateModule.map ℓ b₀) = (TateModule.map ℓ c).comp s := by
  intro b₀
  let a₀ : F.comap g →+ F.comap g :=
    { toFun := fun x => ⟨a x.1, by
        change g (a x.1) ∈ F
        rw [show g (a x.1) = b (g x.1) from DFunLike.congr_fun hg x.1]
        exact hb _ x.2⟩
      map_zero' := Subtype.ext a.map_zero
      map_add' := fun x y => Subtype.ext (a.map_add x.1 y.1) }
  apply tateSpecialization_naturality_of_restriction ℓ
    (fixedTateGenericPointMap g F) (fixedTateResiduePointMap g r F) a₀ b₀ c _ _ hgs s hs
  · exact AddMonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun hg x.1)
  · exact AddMonoidHom.ext fun x => DFunLike.congr_fun hr x.1

end DotTwoMerel

end Src_DotTwoInertiaFixedTateRestrictionDraft

section Src_DotTwoNYLL08

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq
    {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [SmoothOfRelativeDimension n f]
    (y : ↥Y) (hy : (f.base ⁻¹' {y}).Nonempty) :
    topologicalKrullDim ↥(f.base ⁻¹' {y}) = n := by
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (fun {X Y : Scheme.{u}} (h : X ⟶ Y) => SmoothOfRelativeDimension n h) :=
    smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
  have : SmoothOfRelativeDimension n (f.fiberToSpecResidueField y) :=
    hbc.of_isPullback (IsPullback.of_hasPullback f (Y.fromSpecResidueField y))
      ‹SmoothOfRelativeDimension n f›
  have hne : Nonempty ↥(f.fiber y) := by
    obtain ⟨x, hx⟩ := hy
    exact ⟨(f.fiberHomeo y).symm ⟨x, hx⟩⟩
  have h1 : (n : WithBot ℕ∞) ≤ topologicalKrullDim ↥(f.fiber y) :=
    AlgebraicGeometry.SmoothOfRelativeDimension.le_topologicalKrullDim
      (K := ↑(Y.residueField y)) (f.fiberToSpecResidueField y) n
  have h2 : topologicalKrullDim ↥(f.fiber y) ≤ n :=
    AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le
      (K := ↑(Y.residueField y)) (f.fiberToSpecResidueField y) n
  have h3 : topologicalKrullDim ↥(f.fiber y) = topologicalKrullDim ↥(f.base ⁻¹' {y}) :=
    IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo y).isHomeomorph
  rw [← h3]
  exact le_antisymm h2 h1
end
end ProofImplementation

end Src_DotTwoNYLL08

section Src_DotTwoNYLLUFD04

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace RingTheory_Sequence_isWeaklyRegular_of_free

open scoped Pointwise TensorProduct

end RingTheory_Sequence_isWeaklyRegular_of_free
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.RingTheory_Sequence_isWeaklyRegular_of_free
open scoped Pointwise TensorProduct
theorem RingTheory.Sequence.isWeaklyRegular_of_free {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Nontrivial M] {s : List R} :
    RingTheory.Sequence.IsWeaklyRegular M s ↔ RingTheory.Sequence.IsWeaklyRegular R s := by
  let b := Module.Free.chooseBasis R M
  have : Nontrivial R := Module.nontrivial R M
  rw [b.repr.isWeaklyRegular_congr, RingTheory.Sequence.isWeaklyRegular_of_free_aux]
end
end ProofImplementation

end Src_DotTwoNYLLUFD04

section Src_DotTwoNativeTateCongruenceDraft

namespace DotTwoMerel
private theorem tate_natCast_smul_coordinate {l : ℕ} [Fact l.Prime]
    {A : Type*} [AddCommGroup A] (a : ℕ) (x : TateModule l A) (n : ℕ) :
    ((((a : ℤ_[l]) • x : TateModule l A) : ℕ → A) n) =
      (a : ℤ) • (x : ℕ → A) n := by
  rw [TateModule.smul_apply]
  apply TateModule.natCast_smul_eq_of_zmod_eq (TateModule.torsion x n)
  rw [← TateModule.toZModPow_eq_appr, map_natCast]

private theorem tate_eq_prime_smul_of_level_one_zero {l : ℕ} [Fact l.Prime]
    {A : Type*} [AddCommGroup A] (x : TateModule l A) (h : (x : ℕ → A) 1 = 0) :
    ∃ y : TateModule l A, x = (l : ℤ_[l]) • y := by
  let y : TateModule l A := ⟨fun n => (x : ℕ → A) (n + 1), fun n => ⟨by
    simpa only [Nat.add_comm 1 n, h] using TateModule.compat_pow x 1 n,
    TateModule.compat x (n + 1)⟩⟩
  refine ⟨y, Subtype.ext (funext fun n => ?_)⟩
  change (x : ℕ → A) n = (((l : ℤ_[l]) • y : TateModule l A) : ℕ → A) n
  rw [tate_natCast_smul_coordinate]
  exact (TateModule.compat x n).symm

theorem nativeTateMatrix_one_add_prime_smul
    (l : ℕ) [Fact l.Prime] {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[l] (TateModule l A)) (s : G)
    (h1 : ∀ x : A, l • x = 0 → s • x = x) :
    ∃ N : Matrix ι ι ℤ_[l], LinearMap.toMatrixAlgEquiv b (nativeTateAction l G A s) =
      1 + (l : ℤ_[l]) • N := by
  classical
  let D : Module.End ℤ_[l] (TateModule l A) := nativeTateAction l G A s - 1
  have hD (x : TateModule l A) : ∃ y : TateModule l A, D x = (l : ℤ_[l]) • y := by
    apply tate_eq_prime_smul_of_level_one_zero
    have hx : l • (x : ℕ → A) 1 = 0 := by
      simpa only [pow_one, natCast_zsmul] using TateModule.torsion x 1
    change s • (x : ℕ → A) 1 - (x : ℕ → A) 1 = 0
    rw [h1 _ hx, sub_self]
  choose y hy using fun j : ι => hD (b j)
  let N : Matrix ι ι ℤ_[l] := fun i j => b.repr (y j) i
  have hN : LinearMap.toMatrixAlgEquiv b D = (l : ℤ_[l]) • N := by
    ext i j
    rw [LinearMap.toMatrixAlgEquiv_apply, hy j, map_smul]
    rfl
  refine ⟨N, ?_⟩
  rw [← hN, show D = nativeTateAction l G A s - 1 from rfl, map_sub, map_one]
  abel
end DotTwoMerel

end Src_DotTwoNativeTateCongruenceDraft

section Src_DotTwoNativeTateMarkTransportDraft

namespace DotTwoMerel

universe u v w x

noncomputable section

variable {G : Type u} {H : Type v} {A : Type w} {B : Type x}
variable [Monoid G] [Monoid H] [AddCommGroup A] [AddCommGroup B]
variable [DistribMulAction G A] [DistribMulAction H B]

theorem nativeTateAction_eq_one_of_torsion_fixed
    (ℓ : ℕ) [Fact ℓ.Prime] (g : G)
    (h : ∀ (n : ℕ) (a : A), ℓ ^ n • a = 0 → g • a = a) :
    nativeTateAction ℓ G A g = 1 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext n
  change g • (y : ℕ → A) n = (y : ℕ → A) n
  exact h n _ (by simpa only [natCast_zsmul] using TateModule.torsion y n)

theorem addEquiv_torsion_fixed_of_smul
    (e : A ≃+ B) (g : G) (h : H) (he : ∀ a, e (g • a) = h • e a)
    (n : ℕ) (hf : ∀ a : A, n • a = 0 → g • a = a)
    (b : B) (hb : n • b = 0) : h • b = b := by
  obtain ⟨a, rfl⟩ := e.surjective b
  have ha : n • a = 0 := by
    apply e.injective
    simpa only [map_nsmul, map_zero] using hb
  exact (he a).symm.trans (congrArg e (hf a ha))

theorem nativeTateAction_intertwines_addEquiv
    (ℓ : ℕ) [Fact ℓ.Prime] (e : A ≃+ B) (g : G) (h : H)
    (he : ∀ a, e (g • a) = h • e a) :
    (TateModule.congr ℓ e).toLinearMap.comp (nativeTateAction ℓ G A g) =
      (nativeTateAction ℓ H B h).comp (TateModule.congr ℓ e).toLinearMap := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  funext n
  change e (g • (y : ℕ → A) n) = h • e ((y : ℕ → A) n)
  exact he _

end

end DotTwoMerel

end Src_DotTwoNativeTateMarkTransportDraft

section Src_DotTwoNaturalEndRing

open CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel
universe v u

section NaturalAdditiveEnd
variable {C : Type u} [Category.{v} C] {B X : C}

def NaturalAdditivePointFamily (B X : C) (J : ∀ T : C, AddCommGroup (T ⟶ X)) :=
  { F : NaturalPointFamily B X //
    ∀ (T : C) (p : T ⟶ B) (x y : T ⟶ X),
      F.1 T p (@Add.add _ (J T).toAdd x y)
        = @Add.add _ (J T).toAdd (F.1 T p x) (F.1 T p y) }

variable (J : ∀ T : C, AddCommGroup (T ⟶ X))
variable (hn : ∀ (T U : C) (a : T ⟶ U) (x y : U ⟶ X),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

def naturalAdditiveFamilyAt (F : NaturalAdditivePointFamily B X J) (T : C) (p : T ⟶ B) :
    let _ := J T
    AddMonoid.End (T ⟶ X) := by
  let _ := J T
  exact AddMonoidHom.mk' (F.1.1 T p) (F.2 T p)

def naturalAdditiveFamilyZero : NaturalAdditivePointFamily B X J :=
  ⟨⟨fun T _ _ => @Zero.zero _ (J T).toZero, by
    intro T U a p x
    exact (naturalPrecompAddHom X J hn a).map_zero⟩, by
    intro T p x y
    let _ := J T
    exact (zero_add (0 : T ⟶ X)).symm⟩

def naturalAdditiveFamilyOne : NaturalAdditivePointFamily B X J :=
  ⟨⟨fun _ _ x => x, by intros; rfl⟩, by intros; rfl⟩

def naturalAdditiveFamilyAdd (F G : NaturalAdditivePointFamily B X J) :
    NaturalAdditivePointFamily B X J :=
  ⟨⟨fun T p x => @Add.add _ (J T).toAdd (F.1.1 T p x) (G.1.1 T p x), by
    intro T U a p x
    let _ := J T
    let _ := J U
    rw [hn T U a, F.1.2 T U a p x, G.1.2 T U a p x]⟩, by
    intro T p x y
    let _ := J T
    exact congrArg₂ (· + ·) (F.2 T p x y) (G.2 T p x y) |>.trans
      (add_add_add_comm _ _ _ _)⟩

def naturalAdditiveFamilyNeg (F : NaturalAdditivePointFamily B X J) :
    NaturalAdditivePointFamily B X J :=
  ⟨⟨fun T p x => @Neg.neg _ (J T).toNeg (F.1.1 T p x), by
    intro T U a p x
    let _ := J T
    let _ := J U
    change (naturalPrecompAddHom X J hn a) (-(F.1.1 U p x)) = -(F.1.1 T (a ≫ p) (a ≫ x))
    rw [map_neg]
    exact congrArg Neg.neg (F.1.2 T U a p x)⟩, by
    intro T p x y
    let _ := J T
    exact congrArg Neg.neg (F.2 T p x y) |>.trans (neg_add _ _)⟩

def naturalAdditiveFamilyMul (F G : NaturalAdditivePointFamily B X J) :
    NaturalAdditivePointFamily B X J :=
  ⟨⟨fun T p x => F.1.1 T p (G.1.1 T p x), by
    intro T U a p x
    rw [F.1.2 T U a p (G.1.1 U p x), G.1.2 T U a p x]⟩, by
    intro T p x y
    change F.1.1 T p (G.1.1 T p (@Add.add _ (J T).toAdd x y)) =
      @Add.add _ (J T).toAdd (F.1.1 T p (G.1.1 T p x)) (F.1.1 T p (G.1.1 T p y))
    rw [G.2 T p x y, F.2 T p]⟩

variable [HasBinaryProduct B X]

theorem naturalAdditiveFamilyAt_injective :
    Function.Injective (fun F : NaturalAdditivePointFamily B X J =>
      naturalAdditiveFamilyAt J F (B ⨯ X) (prod.fst : (B ⨯ X) ⟶ B)) := by
  intro F G h
  apply Subtype.ext
  apply (naturalPointFamilyEquiv B X).injective
  exact congrArg (fun m => m (prod.snd : (B ⨯ X) ⟶ X)) h

noncomputable def naturalAdditiveEndSubring :
    let _ := J (B ⨯ X)
    Subring (AddMonoid.End ((B ⨯ X) ⟶ X)) := by
  let _ := J (B ⨯ X)
  refine
    { carrier := Set.range (fun F : NaturalAdditivePointFamily B X J =>
        naturalAdditiveFamilyAt J F (B ⨯ X) (prod.fst : (B ⨯ X) ⟶ B))
      zero_mem' := ⟨naturalAdditiveFamilyZero J hn, rfl⟩
      one_mem' := ⟨naturalAdditiveFamilyOne J, rfl⟩, add_mem' := by
        rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
        exact ⟨naturalAdditiveFamilyAdd J hn F G, rfl⟩
      neg_mem' := by
        rintro _ ⟨F, rfl⟩
        exact ⟨naturalAdditiveFamilyNeg J hn F, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
        exact ⟨naturalAdditiveFamilyMul J F G, rfl⟩ }

noncomputable def naturalAdditiveEndEquiv :
    NaturalAdditivePointFamily B X J ≃ ↥(naturalAdditiveEndSubring (B := B) J hn) :=
  Equiv.ofBijective
    (fun F => ⟨naturalAdditiveFamilyAt J F (B ⨯ X) (prod.fst : (B ⨯ X) ⟶ B), ⟨F, rfl⟩⟩)
    ⟨fun _ _ h => naturalAdditiveFamilyAt_injective J (congrArg Subtype.val h),
      fun Y => by
        obtain ⟨F, hF⟩ := Y.property
        exact ⟨F, Subtype.ext hF⟩⟩

end NaturalAdditiveEnd
end DotTwoMerel

end Src_DotTwoNaturalEndRing

section Src_DotTwoNeronPort003

section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

section PartialMultiplication

variable {S Y : Scheme.{u}} (y : Y ⟶ S)
variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

abbrev firstMultiplicationChart : (U : Scheme.{u}) ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
    ((Category.assoc _ _ _).trans m.2.symm)

abbrev secondMultiplicationChart : (U : Scheme.{u}) ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
    (m.2.trans (by rw [Category.assoc, pullback.condition]))

abbrev tripleFiberProduct : Scheme.{u} := pullback (pullback.fst y y ≫ y) y

abbrev multiplicationGraph : (U : Scheme.{u}) ⟶ tripleFiberProduct y :=
  pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.1 m.2.symm

abbrev firstSecondProjection : tripleFiberProduct y ⟶ pullback y y :=
  pullback.fst (pullback.fst y y ≫ y) y

abbrev firstThirdProjection : tripleFiberProduct y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y)
    (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y)
    (pullback.snd (pullback.fst y y ≫ y) y)
    (by rw [Category.assoc]; exact pullback.condition)

abbrev secondThirdProjection : tripleFiberProduct y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y)
    (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.snd y y)
    (pullback.snd (pullback.fst y y ≫ y) y)
    (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact pullback.condition)

end PartialMultiplication

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
variable {X Y : Scheme.{u}}

def NeronUniqueExtension (f : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of R)), Smooth t →
    Function.Bijective (genericFibreRestrict R K f t)

structure NeronModelPropertyBundle [IsDedekindDomain R] [IsFractionRing R K]
    (f : X ⟶ Spec (CommRingCat.of R)) : Prop where

  smooth : Smooth f

  separated : IsSeparated f

  locallyOfFiniteType : LocallyOfFiniteType f

  quasiCompact : QuasiCompact f

  neronMapping : NeronUniqueExtension R K f

section Extension

variable {R K}
variable [IsDedekindDomain R] [IsFractionRing R K]
variable {f : X ⟶ Spec (CommRingCat.of R)}

theorem NeronModelPropertyBundle.existsUnique_extension
    (h : NeronModelPropertyBundle R K f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} (ht : Smooth t)
    (v : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃! φ : SchemeHomOver t f, genericFibreRestrict R K f t φ = v :=
  (h.neronMapping T t ht).existsUnique v

end Extension

section Restriction

variable {R K}

theorem genericFibreRestrict_coe_eq_pullbackMap
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (φ : SchemeHomOver g f)
    (eq₁ : g ≫ 𝟙 (Spec (CommRingCat.of R)) = φ.1 ≫ f)
    (eq₂ : specGenericFibreInclusion R K ≫ 𝟙 (Spec (CommRingCat.of R)) =
      𝟙 (Spec (CommRingCat.of K)) ≫ specGenericFibreInclusion R K) :
    (genericFibreRestrict R K f g φ).1 =
      pullback.map g (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K)
        φ.1 (𝟙 (Spec (CommRingCat.of K))) (𝟙 (Spec (CommRingCat.of R))) eq₁ eq₂ :=
  fibreRestrictAlong_coe_eq_pullbackMap (specGenericFibreInclusion R K) f g φ eq₁ eq₂

end Restriction

theorem genericFibreRestrict_bijective_of_isIso
    (f : X ⟶ Spec (CommRingCat.of R)) [IsIso f]
    (g : Y ⟶ Spec (CommRingCat.of R)) :
    Function.Bijective (genericFibreRestrict R K f g) := by
  constructor
  · intro a b _
    exact (subsingleton_schemeHomOver_of_isIso g f).allEq a b
  · intro v
    obtain ⟨φ⟩ := nonempty_schemeHomOver_of_isIso g f
    exact ⟨φ, (subsingleton_schemeHomOver_of_isIso
      (pullback.snd g (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))).allEq _ v⟩

theorem neronUniqueExtension_of_isIso
    (f : X ⟶ Spec (CommRingCat.of R)) [IsIso f] :
    NeronUniqueExtension R K f :=
  fun _ t _ => genericFibreRestrict_bijective_of_isIso R K f t

end NeronModelInfra

end
end

end Src_DotTwoNeronPort003

section Src_DotTwoNeronPort014

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Smooth_isReduced_of_isReduced_of_isLocallyNoetherian

universe u

open CategoryTheory AlgebraicGeometry

namespace REDsol

theorem geometricallyReduced_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
  GeometricallyReduced f := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have : Smooth snd := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  exact AlgebraicGeometry.isReduced_of_smooth_of_field snd

end REDsol

end Smooth_isReduced_of_isReduced_of_isLocallyNoetherian
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_isReduced_of_isReduced_of_isLocallyNoetherian
universe u
open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsReduced Y] [IsLocallyNoetherian Y] :
    IsReduced X := by
  have := REDsol.geometricallyReduced_of_smooth f
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
end
end ProofImplementation

end Src_DotTwoNeronPort014

section Src_DotTwoNeronPort036

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

def kaehlerPresheaf : X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' f.constToPresheaf

local instance kaehlerPresheafModule (U : X.Opens) :
    Module Γ(X, U) (f.kaehlerPresheaf.obj (op U)) :=
  (f.kaehlerPresheaf.obj (op U)).isModule

def kaehler : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj f.kaehlerPresheaf

def topDifferentials (d : ℕ) : X.Modules :=
  Scheme.Modules.det d f.kaehler

abbrev topPresheaf (d : ℕ) : X.PresheafOfModules :=
  (Scheme.Modules.presheafExteriorPower X d).obj f.kaehlerPresheaf

@[simp] lemma kaehlerPresheaf_obj (U : (X.Opens)ᵒᵖ) :
    f.kaehlerPresheaf.obj U = CommRingCat.KaehlerDifferential (f.constToPresheaf.app U) := rfl

def kaehlerToSections (U : X.Opens) :
    (f.kaehlerPresheaf.obj (op U) : Type u) → (Γ(f.kaehler, U) : Type u) :=
  fun s => (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    f.kaehlerPresheaf).app (op U)).hom s

def kaehlerToSectionsₗ (U : X.Opens) :
    (f.kaehlerPresheaf.obj (op U)) →ₗ[Γ(X, U)] (Γ(f.kaehler, U) : Type u) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    f.kaehlerPresheaf).app (op U)).hom

def topToSections (d : ℕ) (U : X.Opens) :
    (⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U)) : Type u) → (Γ(f.topDifferentials d, U) : Type u)
      :=
  fun s => (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      ((Scheme.Modules.presheafExteriorPower X d).obj f.kaehler.val)).app (op U)).hom
    (exteriorPower.map d (f.kaehlerToSectionsₗ U) s)

theorem kaehlerToSections_add (U : X.Opens) (s t : f.kaehlerPresheaf.obj (op U)) :
    f.kaehlerToSections U (s + t) = f.kaehlerToSections U s + f.kaehlerToSections U t :=
  map_add (f.kaehlerToSectionsₗ U) s t

theorem kaehlerPresheaf_nontrivial_polynomial (A : Type u) [CommRing A] [Nontrivial A] :
    letI f : Spec (CommRingCat.of (Polynomial A)) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
    Nontrivial (f.kaehlerPresheaf.obj (op ⊤)) := by
  set f : Spec (CommRingCat.of (Polynomial A)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) with hf
  let Γ' : Type u := Γ(Spec (CommRingCat.of (Polynomial A)), ⊤)
  let algA : Algebra A Γ' := f.sectionsAlgebra ⊤
  let e : Γ' ≃+* Polynomial A := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial
    A))).commRingCatIsoToRingEquiv
  let : Algebra Γ' (Polynomial A) := e.toRingHom.toAlgebra
  have hcomp : (algebraMap Γ' (Polynomial A)).comp (algebraMap A Γ') = algebraMap A (Polynomial A)
    := by
    refine RingHom.ext fun a => ?_
    change (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).hom.hom
      ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)) = algebraMap A
        (Polynomial A) a
    have h1 : f.appLE ⊤ ⊤ le_top = f.appTop := by
      unfold Scheme.Hom.appLE
      have ht : (show op (⊤ : (Spec (CommRingCat.of (Polynomial A))).Opens) ⟶ op ⊤ from
          (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of (Polynomial A))).Opens) ≤ f ⁻¹ᵁ ⊤)).op) =
          𝟙 (op ⊤) := Subsingleton.elim _ _
      have hm : (Spec (CommRingCat.of (Polynomial A))).presheaf.map
          (show op (⊤ : (Spec (CommRingCat.of (Polynomial A))).Opens) ⟶ op ⊤ from
            (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of (Polynomial A))).Opens) ≤ f ⁻¹ᵁ ⊤)).op) =
          𝟙 Γ(Spec (CommRingCat.of (Polynomial A)), ⊤) :=
        (congrArg (fun i : op (⊤ : (Spec (CommRingCat.of (Polynomial A))).Opens) ⟶ op ⊤ =>
          (Spec (CommRingCat.of (Polynomial A))).presheaf.map i) ht).trans
          (CategoryTheory.Functor.map_id _ _)
      exact (congrArg (fun k : Γ(Spec (CommRingCat.of (Polynomial A)), ⊤) ⟶
          Γ(Spec (CommRingCat.of (Polynomial A)), ⊤) => f.appTop ≫ k) hm).trans
        (Category.comp_id f.appTop)
    rw [h1]
    have h2 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A (Polynomial A)))
    rw [← hf] at h2
    have h3 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)) h2
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    rw [h3]
    change algebraMap A (Polynomial A) (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom).hom a) = _
    rw [Iso.inv_hom_id]; rfl
  have : IsScalarTower A Γ' (Polynomial A) := IsScalarTower.of_algebraMap_eq' hcomp.symm
  have hsurj : Function.Surjective (KaehlerDifferential.map A A Γ' (Polynomial A)) :=
    KaehlerDifferential.map_surjective_of_surjective A A (h := e.surjective)
  have : Nontrivial (Ω[Polynomial A⁄A]) :=
    (KaehlerDifferential.polynomialEquiv A).toEquiv.nontrivial
  exact hsurj.nontrivial

end AlgebraicGeometry.Scheme.Hom

end

end Src_DotTwoNeronPort036

section Src_DotTwoNeronPort045

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace isRegularLocalRing_localization_atPrime_of_isStandardSmooth

end isRegularLocalRing_localization_atPrime_of_isStandardSmooth
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.isRegularLocalRing_localization_atPrime_of_isStandardSmooth
theorem isRegularLocalRing_localization_atPrime_of_isStandardSmooth
    (k B : Type*) [Field k] [CommRing B] [Algebra k B]
    [Algebra.IsStandardSmooth k B] (q : Ideal B) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  classical
  obtain ⟨m, hm⟩ :=
    Algebra.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension_of_field (k := k) (B := B)
  have := hm
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial m k B
  let : Algebra (MvPolynomial (Fin m) k) B := g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin m) k) B := hg
  have : IsScalarTower k (MvPolynomial (Fin m) k) B :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have hbase := isRegularLocalRing_localization_atPrime_mvPolynomial k m
    (q.comap (algebraMap (MvPolynomial (Fin m) k) B))
  exact isRegularLocalRing_localization_atPrime_of_etale_of_comap
    (MvPolynomial (Fin m) k) B q hbase
end
end ProofImplementation

end Src_DotTwoNeronPort045

section Src_DotTwoNeronPort049

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Smooth_isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end Smooth_isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem
  AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] (x : T) :
    IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed (T.presheaf.stalk x) := by
  classical
  obtain ⟨U, hU, V, hV, hxV, hle, -⟩ := Smooth.exists_isStandardSmooth (f := t) x
  have hle' : V ≤ t ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := le_top
  have hQ : (t.appLE ⊤ V hle').hom.Smooth :=
    HasRingHomProperty.appLE @Smooth t inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ hle'
  let e : R ≃+* Γ(Spec (CommRingCat.of R), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  let ψ : R →+* Γ(T, V) := (t.appLE ⊤ V hle').hom.comp e.toRingHom
  have hψ : ψ.Smooth := RingHom.Smooth.respectsIso.2 _ e hQ
  let : Algebra R Γ(T, V) := ψ.toAlgebra
  have : Algebra.Smooth R Γ(T, V) := RingHom.smooth_algebraMap.mp hψ
  let : Algebra Γ(T, V) (T.presheaf.stalk x) := (T.presheaf.germ V x hxV).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  exact Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime R Γ(T, V)
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal (T.presheaf.stalk x)
end
end ProofImplementation

end Src_DotTwoNeronPort049

section Src_DotTwoNeronPort059

section ProofImplementation

open PresheafOfModules

namespace
  AlgebraicCurves.Foundations.Algebra.Proofs.PresheafOfModules_isMonoidal_inverseImage_W_toPresheaf

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory.Limits

noncomputable section

namespace PresheafOfModules
namespace IsMonoidalW

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}) (R : Sheaf J RingCat.{u})
  (α : 𝒪 ⋙ forget₂ CommRingCat RingCat ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

abbrev PMod := PresheafOfModules.{u} (𝒪 ⋙ forget₂ CommRingCat RingCat)

abbrev W : MorphismProperty (PMod 𝒪) :=
  (J.W (A := AddCommGrpCat.{u})).inverseImage
    (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat))

abbrev shf : PMod 𝒪 ⥤ SheafOfModules.{u} R := PresheafOfModules.sheafification α

abbrev inc : SheafOfModules.{u} R ⥤ PMod 𝒪 :=
  SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars α

abbrev adj : shf 𝒪 R α ⊣ inc 𝒪 R α := PresheafOfModules.sheafificationAdjunction α

scoped instance : (inc 𝒪 R α).Faithful := (adj 𝒪 R α).fullyFaithfulROfIsIsoCounit.faithful
scoped instance : (inc 𝒪 R α).Full := (adj 𝒪 R α).fullyFaithfulROfIsIsoCounit.full

lemma W_eq : W (J := J) 𝒪 = (MorphismProperty.isomorphisms _).inverseImage (shf 𝒪 R α) :=
  PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms α

lemma isIso_unit_app_of_isSheaf (N : PMod 𝒪) (hN : Presheaf.IsSheaf J N.presheaf) :
    IsIso ((adj 𝒪 R α).unit.app N) := by
  have : IsIso ((PresheafOfModules.toPresheaf _).map ((adj 𝒪 R α).unit.app N)) := by
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact isIso_toSheafify J hN
  exact isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf _)

lemma isIso_shf_map_unit_whiskerRight (d d' : PMod 𝒪) :
    IsIso ((shf 𝒪 R α).map (((adj 𝒪 R α).unit.app d) ▷ d')) := by
  have h := (Monoidal.Reflective.isIso_tfae (adj 𝒪 R α)).out 1 3
  refine (h.mp ?_) d d'
  intro c d
  apply isIso_unit_app_of_isSheaf
  exact PresheafOfModules.isSheaf_ihomObj _ _ c.isSheaf

include R α in
lemma W_whiskerRight {d₁ d₂ : PMod 𝒪} (g : d₁ ⟶ d₂) (hg : W (J := J) 𝒪 g) (d' : PMod 𝒪) :
    W (J := J) 𝒪 (g ▷ d') := by
  have two3 : (W (J := J) 𝒪).HasTwoOutOfThreeProperty := by
    rw [W_eq 𝒪 R α]; infer_instance
  have hη : ∀ d : PMod 𝒪, W (J := J) 𝒪 ((adj 𝒪 R α).unit.app d ▷ d') := fun d => by
    rw [W_eq 𝒪 R α]
    exact isIso_shf_map_unit_whiskerRight 𝒪 R α d d'
  have hiso : W (J := J) 𝒪 ((inc 𝒪 R α).map ((shf 𝒪 R α).map g) ▷ d') := by
    rw [W_eq 𝒪 R α] at hg ⊢
    simp only [MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff] at hg ⊢
    have : IsIso ((inc 𝒪 R α).map ((shf 𝒪 R α).map g)) := Functor.map_isIso _ _
    infer_instance
  have e := (adj 𝒪 R α).unit_naturality g
  have hη₁ := hη d₁
  have hη₂ := hη d₂
  dsimp only [Functor.comp_obj, Functor.id_obj] at e hη₁ hη₂ hiso ⊢
  have h' := (W (J := J) 𝒪).comp_mem _ _ hη₁ hiso
  rw [← comp_whiskerRight, e, comp_whiskerRight] at h'
  exact (W (J := J) 𝒪).of_postcomp _ _ hη₂ h'

end PresheafOfModules.IsMonoidalW

end

end
  AlgebraicCurves.Foundations.Algebra.Proofs.PresheafOfModules_isMonoidal_inverseImage_W_toPresheaf

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory.Limits
open AlgebraicCurves.Foundations.Algebra.Proofs.PresheafOfModules_isMonoidal_inverseImage_W_toPresheaf

open PresheafOfModules.IsMonoidalW in
theorem PresheafOfModules.isMonoidal_inverseImage_W_toPresheaf {C : Type u} [Category.{u} C]
  {J : GrothendieckTopology C}
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}) (R : Sheaf J RingCat.{u})
    (α : 𝒪 ⋙ forget₂ CommRingCat RingCat ⟶ R.obj)
    [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}] :
    ((J.W (A := AddCommGrpCat.{u})).inverseImage
      (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat))).IsMonoidal where
  whiskerRight g hg d' := W_whiskerRight 𝒪 R α g hg d'
  whiskerLeft d g₁ g₂ g hg :=
    ((W (J := J) 𝒪).arrow_mk_iso_iff (Arrow.isoMk' (g ▷ d) (d ◁ g) (β_ g₁ d) (β_ g₂ d)
      (BraidedCategory.braiding_naturality_left g d).symm)).1 (W_whiskerRight 𝒪 R α g hg d)
end ProofImplementation

end Src_DotTwoNeronPort059

section Src_DotTwoNeronPort076

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsLocalRing_ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem

open IsLocalRing RingTheory
open scoped Pointwise

namespace W2RLR

universe u v

theorem maximalIdeal_ne_bot_of_ringKrullDim_pos (R : Type u) [CommRing R] [IsLocalRing R] (hdim : 0
  < ringKrullDim R) :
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
    ∃ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p :=
  open IsRegularLocalRing_isDomain.W2RLR.No4PatchingCore renaming
    exists_parameter_notMem_minimalPrimes → sharedProof in
  sharedProof R hdim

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
        (maximalIdeal R).spanFinrank :=
  open IsRegularLocalRing_isDomain.W2RLR.No4PatchingCore renaming
    isRegularLocalRing_quotient_span_singleton_of_forall_notMem_minimalPrimes →
      quotientRegularity in
  quotientRegularity R hx hx2 hxmin

end QuotientRegularity

section MatsumuraDomain

theorem isDomain_of_isRegularLocalRing_aux :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = n → IsDomain R :=
  fun _ R _ _ _ => IsRegularLocalRing.isDomain R

theorem isDomain_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux ((maximalIdeal R).spanFinrank) R rfl

end MatsumuraDomain

end No4PatchingCore

end W2RLR

open IsLocalRing

end IsLocalRing_ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation

end Src_DotTwoNeronPort076

section Src_DotTwoNeronPort112

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Smooth_exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing

universe u

open IsLocalRing CategoryTheory AlgebraicGeometry

namespace HenselSmoothSection

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

theorem exists_lift_of_smooth
    (S : Type u) [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (φ : S →ₐ[R] ResidueField R) :
    ∃ ψ : S →ₐ[R] R, ∀ s, algebraMap R (ResidueField R) (ψ s) = φ s := by
  have := RingHom.ker_isPrime φ
  exact HenselianLocalRing.exists_algHom_lift_of_isSmoothAt S φ

theorem exists_section {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (x₀ : Spec (CommRingCat.of (ResidueField R)) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))) :
    ∃ s : Spec (CommRingCat.of R) ⟶ X, s ≫ f = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ s = x₀ := by
  let x : X := x₀.base (IsLocalRing.closedPoint (ResidueField R))
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let ι : Spec Γ(X, V) ⟶ X := hV.fromSpec
  have : IsOpenImmersion ι := IsAffineOpen.isOpenImmersion_fromSpec hV
  have hrange : Set.range x₀.base ⊆ Set.range ι.base := by
    rintro _ ⟨p, rfl⟩
    obtain rfl : p = IsLocalRing.closedPoint (ResidueField R) := Subsingleton.elim _ _
    rw [hV.range_fromSpec]
    exact hxV
  let y₀ : Spec (CommRingCat.of (ResidueField R)) ⟶ Spec Γ(X, V) :=
    IsOpenImmersion.lift ι x₀ hrange
  have hy₀ : y₀ ≫ ι = x₀ := IsOpenImmersion.lift_fac ι x₀ hrange
  let g : Spec Γ(X, V) ⟶ Spec (CommRingCat.of R) := ι ≫ f
  let φ : CommRingCat.of R ⟶ Γ(X, V) := Spec.preimage g
  have hφ : Spec.map φ = g := Spec.map_preimage g
  let π : Γ(X, V) ⟶ CommRingCat.of (ResidueField R) := Spec.preimage y₀
  have hπ : Spec.map π = y₀ := Spec.map_preimage y₀
  have hcomp : φ ≫ π = CommRingCat.ofHom (algebraMap R (ResidueField R)) := by
    rw [← Spec.map_inj, Spec.map_comp, hπ, hφ]
    change y₀ ≫ ι ≫ f = _
    rw [← Category.assoc, hy₀, hx₀]
  have hs : Smooth (Spec.map φ) := by rw [hφ]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hs
  let : Algebra R Γ(X, V) := φ.hom.toAlgebra
  have : Algebra.Smooth R Γ(X, V) := hs
  let πa : Γ(X, V) →ₐ[R] ResidueField R :=
    { π.hom with
      commutes' := fun r => by
        change π.hom (φ.hom r) = algebraMap R (ResidueField R) r
        rw [← CommRingCat.comp_apply, hcomp]
        rfl }
  obtain ⟨ψ, hψ⟩ := exists_lift_of_smooth (R := R) Γ(X, V) πa
  have hψφ : φ ≫ CommRingCat.ofHom ψ.toRingHom = 𝟙 _ := by
    ext r
    change ψ (φ.hom r) = r
    exact ψ.commutes r
  have hψπ : CommRingCat.ofHom ψ.toRingHom ≫
      CommRingCat.ofHom (algebraMap R (ResidueField R)) = π := by
    ext a
    exact hψ a
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ ι, ?_, ?_⟩
  · change Spec.map _ ≫ g = 𝟙 _
    rw [← hφ, ← Spec.map_comp, hψφ, Spec.map_id]
  · rw [← Category.assoc, ← Spec.map_comp, hψπ, hπ, hy₀]

end HenselSmoothSection

end Smooth_exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing
universe u
open IsLocalRing CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.Smooth.exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (x₀ : Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶ X)
    (hx₀ : x₀ ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))) :
    ∃ s : Spec (CommRingCat.of R) ⟶ X, s ≫ f = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R))) ≫ s = x₀ :=
  HenselSmoothSection.exists_section f x₀ hx₀
end
end ProofImplementation

end Src_DotTwoNeronPort112

section Src_DotTwoNeronPort117

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}

abbrev actionSource (f : J ⟶ Spec (CommRingCat.of R)) {E : Scheme.{u}} (ι : E ⟶ J) :
    pullback (ι ≫ f) f ⟶ Spec (CommRingCat.of R) :=
  pullback.snd (ι ≫ f) f ≫ f

def actionFstPoint (_L : RelativeGroupLaw R f) {E : Scheme.{u}} (ι : E ⟶ J) :
    SchemeHomOver (actionSource f ι) f :=
  ⟨pullback.fst (ι ≫ f) f ≫ ι, by rw [Category.assoc, pullback.condition]⟩

def actionSndPoint (_L : RelativeGroupLaw R f) {E : Scheme.{u}} (ι : E ⟶ J) :
    SchemeHomOver (actionSource f ι) f :=
  ⟨pullback.snd (ι ≫ f) f, rfl⟩

def action (L : RelativeGroupLaw R f) {E : Scheme.{u}} (ι : E ⟶ J) : pullback (ι ≫ f) f ⟶ J :=
  (L.mul (actionSource f ι) (L.actionFstPoint ι) (L.actionSndPoint ι)).1

theorem action_def (L : RelativeGroupLaw R f) {E : Scheme.{u}} (ι : E ⟶ J) :
    L.action ι = (L.mul (actionSource f ι) (L.actionFstPoint ι) (L.actionSndPoint ι)).1 := rfl

@[simp] theorem actionFstPoint_coe (L : RelativeGroupLaw R f) {E : Scheme.{u}} (ι : E ⟶ J) :
    (L.actionFstPoint ι).1 = pullback.fst (ι ≫ f) f ≫ ι := rfl

@[simp] theorem actionSndPoint_coe (L : RelativeGroupLaw R f) {E : Scheme.{u}} (ι : E ⟶ J) :
    (L.actionSndPoint ι).1 = pullback.snd (ι ≫ f) f := rfl

theorem action_over (L : RelativeGroupLaw R f) {E : Scheme.{u}} (ι : E ⟶ J) :
    L.action ι ≫ f = actionSource f ι :=
  (L.mul (actionSource f ι) (L.actionFstPoint ι) (L.actionSndPoint ι)).2

end GoodReductionJacobian.RelativeGroupLaw

end

end Src_DotTwoNeronPort117

section Src_DotTwoNeronPort248

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_d_sq
open ProjSpaceCech

universe u

noncomputable section

open Finset Function

namespace ProjSpaceCech

section AltCech

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

namespace Twist
open Twist
end Twist
open scoped Twist in
theorem Twist.d_sq (i : ℕ) :
    Twist.d R n d (i + 1) ∘ₗ Twist.d R n d i = 0 := by
  refine LinearMap.ext fun f => funext fun s => ?_
  rw [LinearMap.comp_apply, Twist.d_apply, LinearMap.zero_apply, Pi.zero_apply]
  simp only [Twist.d_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul,
    ← pow_add]
  simp only [Twist.faceRes]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  set S : Finset (Fin (i + 3) × Fin (i + 2)) := {ab | (ab.1 : ℕ) ≤ (ab.2 : ℕ)}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun ab (hab : ab ∈ S) =>
      (ab.2.succ, Fin.castLT ab.1
        (Nat.lt_of_le_of_lt (Finset.mem_filter.mp hab).2 ab.2.isLt)))
    ?hmem ?hinj ?hsurj ?hterm
  case hmem =>
    rintro ⟨a, b⟩ hab
    simp only [S, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, not_le, Fin.val_castLT]
    exact Nat.lt_succ_of_le (Finset.mem_filter.mp hab).2
  case hinj =>
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (Fin.eq_of_val_eq (by simpa using congrArg Fin.val h2))
      (Fin.succ_injective _ h1)
  case hsurj =>
    rintro ⟨a', b'⟩ hab'
    have hlt : (b' : ℕ) < (a' : ℕ) := by
      simpa [S, Finset.compl_filter, Finset.mem_filter, not_le] using hab'
    have ha'0 : a' ≠ 0 := by
      intro h
      have hlt0 : (b' : ℕ) < 0 := by simpa only [h, Fin.val_zero] using hlt
      exact (Nat.not_lt_zero _) hlt0
    refine ⟨(Fin.castSucc b', a'.pred ha'0), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_pred]; omega
    · exact Prod.ext (Fin.succ_pred a' ha'0)
        (Fin.eq_of_val_eq (by simp only [Fin.val_castLT, Fin.val_castSucc]))
  case hterm =>
    rintro ⟨a, b⟩ hab
    have hba : (a : ℕ) ≤ (b : ℕ) := (Finset.mem_filter.mp hab).2
    set a' : Fin (i + 2) := Fin.castLT a (Nat.lt_of_le_of_lt hba b.isLt)
    have halt : a' ≤ b := Fin.le_def.mpr (by simpa [a'] using hba)
    have hacs : a'.castSucc = a := Fin.eq_of_val_eq rfl
    have hface :
        Idx.face n (Idx.face n s a) b
          = Idx.face n (Idx.face n s b.succ) a' := by
      apply Subtype.ext
      change s.1 ∘ (Fin.succAbove a ∘ Fin.succAbove b)
        = s.1 ∘ (Fin.succAbove b.succ ∘ Fin.succAbove a')
      rw [← hacs, Fin.succAbove_comp_succAbove_of_le halt]
    have hsign : ((-1 : ℤ) ^ ((a : ℕ) + (b : ℕ)))
        = -((-1 : ℤ) ^ (((b.succ : Fin (i + 3)) : ℕ) + (a' : ℕ))) := by
      simp only [Fin.val_succ, a', Fin.val_castLT]
      rw [show ((b : ℕ) + 1 + (a : ℕ)) = ((a : ℕ) + (b : ℕ)) + 1 from by ring, pow_succ]
      ring
    simp only [Fin.val_succ, a', Fin.val_castLT] at hsign ⊢
    rw [hsign, neg_smul]
    refine congrArg Neg.neg (congrArg₂ (· • ·) rfl ?_)
    have key : ∀ {t t' : Idx n i} (heq : t = t')
        {K K'} (h1 : Idx.img n t ⊆ K) (h1' : K ⊆ Idx.img n s)
        (h2 : Idx.img n t' ⊆ K') (h2' : K' ⊆ Idx.img n s),
        (Finsupp.lmapDomain R R (Twist.Mon.incl n d h1'))
          ((Finsupp.lmapDomain R R (Twist.Mon.incl n d h1)) (f t))
          = (Finsupp.lmapDomain R R (Twist.Mon.incl n d h2'))
            ((Finsupp.lmapDomain R R (Twist.Mon.incl n d h2)) (f t')) := by
      rintro t _ rfl K K' h1 h1' h2 h2'
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Finsupp.lmapDomain_comp,
        ← Finsupp.lmapDomain_comp]
      rfl
    exact key hface (Idx.img_face_subset n _ b)
      (Idx.img_face_subset n s a)
      (Idx.img_face_subset n _ a')
      (Idx.img_face_subset n s b.succ)

end AltCech

end ProjSpaceCech

end
end ProjSpaceCech_Twist_d_sq
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_d_sq
universe u
open Finset Function
open AlgebraicCurves.Cohomology.Cech.Proofs in
theorem ProjSpaceCech.Twist.d_sq (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (i : ℕ) :
    ProjSpaceCech.Twist.d R n d (i + 1) ∘ₗ ProjSpaceCech.Twist.d R n d i = 0 :=
  ProjSpaceCech_Twist_d_sq.ProjSpaceCech.Twist.d_sq R n d i
end
end ProofImplementation

end Src_DotTwoNeronPort248

section Src_DotTwoNilpotentQuotientIntegralDraft

namespace DotTwoMerel

theorem isIntegral_quotient_inverse_det_of_nilpotent_kernel
    {E V : Type*} [Field E] [IsAlgClosed E] [CharZero E]
    [AddCommGroup V] [Module E V] [Module.Finite E V]
    (q : ℕ) (hq : (q : E) ≠ 0) (U : Module.End E V) (F : V ≃ₗ[E] V)
    (hU : IsNilpotent U)
    (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (hH : U.ker ≤ U.ker.comap F.symm.toLinearMap)
    (hStep : ∀ (j : ℕ) (x : V), (U ^ (j + 1)) x = 0 →
      (U ^ j) (F.symm x) = (q : E) ^ j • F.symm ((U ^ j) x))
    (hKer : ∀ a : E, a ≠ 0 → Module.End.HasEigenvalue
      (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)) a →
      IsIntegral ℤ ((q : E) / a)) : IsIntegral ℤ (U.ker.mapQ U.ker F.symm.toLinearMap hH).det := by
  classical
  let A := U.ker.mapQ U.ker F.symm.toLinearMap hH
  change IsIntegral ℤ A.det
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits A.charpoly)]
  apply IsIntegral.multiset_prod
  intro b hb
  have hEig := (Module.End.hasEigenvalue_iff_isRoot_charpoly A b).2
    (Polynomial.isRoot_of_mem_roots hb)
  obtain ⟨i, a, ha, hEigA, rfl⟩ :=
    quotient_inverse_eigenvalue_of_nilpotent_kernel q hq U F hU hF hH hStep b hEig
  exact IsIntegral.mul ((isIntegral_natCast (R := ℤ) (B := E) q).pow i) (hKer a ha hEigA)

theorem isIntegral_quotient_inverse_det_of_unipotent_conjugacy
    {E V : Type*} [Field E] [IsAlgClosed E] [CharZero E]
    [AddCommGroup V] [Module E V] [Module.Finite E V]
    (q : ℕ) (hq : (q : E) ≠ 0) (U : Module.End E V) (F : V ≃ₗ[E] V)
    (hU : IsNilpotent U)
    (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (hH : U.ker ≤ U.ker.comap F.symm.toLinearMap)
    (hConj : F.toLinearMap * U * F.symm.toLinearMap = (1 + U) ^ q - 1)
    (hKer : ∀ a : E, a ≠ 0 → Module.End.HasEigenvalue
      (F.toLinearMap.restrict (p := U.ker) (q := U.ker) (fun _ hx => hF hx)) a →
      IsIntegral ℤ ((q : E) / a)) : IsIntegral ℤ (U.ker.mapQ U.ker F.symm.toLinearMap hH).det := by
  obtain ⟨P, hUP, hP, hfac⟩ := exists_frobenius_unipotent_factor U q
  exact isIntegral_quotient_inverse_det_of_nilpotent_kernel q hq U F hU hF hH
    (fun j x hj => unipotent_inverse_on_last_iterate U P F q hUP hP (hConj.trans hfac.symm) x j hj)
    hKer

end DotTwoMerel

end Src_DotTwoNilpotentQuotientIntegralDraft

section Src_DotTwoNumberFieldCompletedDVR

open scoped NumberField
namespace DotTwoMerel
noncomputable section

structure NumberFieldCompletedDVR (L : Type) [Field L] [NumberField L]
    (P : Ideal (𝓞 L)) (p : ℕ) where
  R : Type
  [rRing : CommRing R]
  [rDomain : IsDomain R]
  [rDVR : IsDiscreteValuationRing R]
  [rHenselian : HenselianLocalRing R]
  [rComplete : IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  F : Type
  [fField : Field F]
  [fAlgebra : Algebra R F]
  [fFrac : IsFractionRing R F]
  [fCharZero : CharZero F]
  [resChar : CharP (IsLocalRing.ResidueField R) p]
  [resFinite : Finite (IsLocalRing.ResidueField R)]
  embed : L →+* F
  residueEquiv : IsLocalRing.ResidueField R ≃+* ((𝓞 L) ⧸ P)

theorem exists_numberFieldCompletedDVR {L : Type} [Field L] [NumberField L]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (p : ℕ) (hp : p.Prime) (hpP : (p : 𝓞 L) ∈ P) :
    Nonempty (NumberFieldCompletedDVR L P p) := by
  let O := 𝓞 L
  let D := Localization.AtPrime P
  letI : IsDiscreteValuationRing D :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O (NeZero.ne P) D
  let R := AdicCompletion (IsLocalRing.maximalIdeal D) D
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨hDom, hDVR, hComp, _, _, _⟩ :=
    IsDiscreteValuationRing.adicCompletion_isDomain_isDiscreteValuationRing_isAdicComplete D π hπ
  letI : IsDomain R := hDom
  letI : IsDiscreteValuationRing R := hDVR
  letI : IsAdicComplete (IsLocalRing.maximalIdeal R) R := hComp
  letI : HenselianLocalRing R :=
    { toIsLocalRing := inferInstance
      is_henselian := fun q hq a ha hder =>
        HenselianRing.is_henselian q hq a ha
          (hder.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))) }
  let F := FractionRing R
  let ofO : O →+* F := (algebraMap R F).comp ((algebraMap D R).comp (algebraMap O D))
  have hOD : Function.Injective (algebraMap O D) :=
    IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  have hDR : Function.Injective (algebraMap D R) :=
    AdicCompletion.of_injective (IsLocalRing.maximalIdeal D) D
  have ho : Function.Injective ofO :=
    (IsFractionRing.injective R F).comp (hDR.comp hOD)
  let a : L →+* F := IsFractionRing.lift (K := L) ho
  letI : CharZero F := charZero_of_injective_ringHom a.injective
  let k := O ⧸ P
  letI : Field k := Ideal.Quotient.field P
  let eD : k ≃+* IsLocalRing.ResidueField D :=
    RingEquiv.ofBijective (algebraMap k P.ResidueField) (P.bijective_algebraMap_quotient_residueField)
  let eR : IsLocalRing.ResidueField D ≃+* IsLocalRing.ResidueField R :=
    RingEquiv.ofBijective (IsLocalRing.ResidueField.map (algebraMap D R))
      (AdicCompletion.residueField_map_bijective D)
  let ek : IsLocalRing.ResidueField R ≃+* k := (eD.trans eR).symm
  let _ : Finite k := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne P)
  let _ : Finite (IsLocalRing.ResidueField R) := Finite.of_injective ek ek.injective
  have hp0 : (p : k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpP
  letI : CharP (IsLocalRing.ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    apply ek.injective
    simpa only [map_natCast, map_zero] using hp0)
  exact ⟨{ R := R, F := F, embed := a, residueEquiv := ek }⟩

end
end DotTwoMerel

end Src_DotTwoNumberFieldCompletedDVR

section Src_DotTwoOverRelative

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel

universe u
noncomputable section

def overPointEquiv {R : Type u} [CommRing R]
    (X T : Over (Spec (CommRingCat.of R))) :
    SchemeHomOver T.hom X.hom ≃ (T ⟶ X) where
  toFun x := Over.homMk x.1 x.2
  invFun x := ⟨x.left, Over.w x⟩
  left_inv _x := Subtype.ext rfl
  right_inv _x := Over.OverMorphism.ext rfl

def overRelativeGroupLaw {R : Type u} [CommRing R]
    (X : Over (Spec (CommRingCat.of R)))
    (J : ∀ T : Over (Spec (CommRingCat.of R)), AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : Over (Spec (CommRingCat.of R))) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y)) :
    RelativeGroupLaw R X.hom := by
  let E {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :=
    overPointEquiv X (Over.mk t)
  let H {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
      Group (SchemeHomOver t X.hom) := by
    letI := J (Over.mk t)
    exact ((E t).trans Multiplicative.ofAdd).group
  refine {
    mul := fun t => (H t).mul
    one := fun t => (H t).one
    inv := fun t => (H t).inv
    mul_assoc := fun t => (H t).mul_assoc
    one_mul := fun t => (H t).one_mul
    mul_one := fun t => (H t).mul_one
    inv_mul_cancel := fun t => (H t).inv_mul_cancel
    mul_natural := ?_ }
  intro T U t s a ha x y
  apply (E s).injective
  let _ := J (Over.mk t)
  let _ := J (Over.mk s)
  let b : Over.mk s ⟶ Over.mk t := Over.homMk a ha
  change b ≫ ((E t) x + (E t) y) = (b ≫ (E t) x) + (b ≫ (E t) y)
  exact hn (Over.mk s) (Over.mk t) b ((E t) x) ((E t) y)

theorem overRelativeGroupLaw_comm {R : Type u} [CommRing R]
    (X : Over (Spec (CommRingCat.of R)))
    (J : ∀ T : Over (Spec (CommRingCat.of R)), AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : Over (Spec (CommRingCat.of R))) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y)) :
    (overRelativeGroupLaw X J hn).IsCommutative := by
  intro T t x y
  let _ := J (Over.mk t)
  apply (overPointEquiv X (Over.mk t)).injective
  change overPointEquiv X (Over.mk t) x + overPointEquiv X (Over.mk t) y =
      overPointEquiv X (Over.mk t) y + overPointEquiv X (Over.mk t) x
  exact add_comm _ _

end
end DotTwoMerel

end Src_DotTwoOverRelative

section Src_DotTwoProperImageDimensionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order

namespace DotTwoMerel.ProperImageDimensionDraft
noncomputable section
universe u

open ProperImageFactorizationDraft FlatImagePropertiesDraft

section Dimension
private local instance s5SpecOrder {X : Type*} [TopologicalSpace X] [T0Space X] : PartialOrder X :=
  specializationOrder X

theorem dim_le_of_closed_surjective
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [T0Space Y]
    [QuasiSober X] [QuasiSober Y] (v : X → Y) (hc : Continuous v)
    (hclosed : IsClosedMap v) (hs : Function.Surjective v) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  have eX : topologicalKrullDim X = krullDim X := krullDim_eq_of_orderIso irreducibleSetEquivPoints
  have eY : topologicalKrullDim Y = krullDim Y := krullDim_eq_of_orderIso irreducibleSetEquivPoints
  rw [eX, eY]
  have hlift (p : LTSeries Y) :
      ∃ q : LTSeries X, q.length = p.length ∧ v q.head = p.head := by
    induction p using RelSeries.inductionOn with
    | singleton y =>
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨RelSeries.singleton {(a, b) : X × X | a < b} x, rfl, rfl⟩
    | cons p y hy ih =>
      obtain ⟨q, hlen, hq⟩ := ih
      have hp : v q.head ⤳ y := by rw [hq]; exact hy.le
      obtain ⟨x, hspec, heq⟩ := hclosed.specializingMap hp
      have hxlt : x < q.head := by
        refine lt_of_le_of_ne hspec ?_
        intro hx
        exact hy.ne (heq.symm.trans ((congrArg v hx).trans hq))
      exact ⟨q.cons x hxlt, by simp [hlen], by simpa only [RelSeries.head_cons] using heq⟩
  exact iSup_le fun p ↦ by
    obtain ⟨q, hlen, _⟩ := hlift p
    rw [← hlen]
    exact LTSeries.length_le_krullDim q

end Dimension

theorem dim_le_of_geometric_dominant_factor
    {X P H B S U : Scheme.{u}} (f : X ⟶ S) (g : P ⟶ S) (h : H ⟶ S) (t : U ⟶ S)
    (a : X ⟶ P) (i : P ⟶ H) (ha : a ≫ g = f) (hi : i ≫ h = g)
    [IsSchemeTheoreticallyDominant a] [QuasiCompact a]
    [IsClosedImmersion i] [IsSeparated h] [LocallyOfFiniteType h]
    [Surjective t] [Flat t] [IsIntegralHom t]
    (b : pullback f t ⟶ B) (j : B ⟶ pullback h t)
    [IsSchemeTheoreticallyDominant b] [IsProper (j ≫ pullback.snd h t)]
    (e : fibreMap f g t a ha ≫ fibreMap g h t i hi = b ≫ j) :
    topologicalKrullDim P ≤ topologicalKrullDim B := by
  let a' := fibreMap f g t a ha
  let i' := fibreMap g h t i hi
  let _ : Flat (pullback.fst g t) := inferInstance
  let _ : IsSchemeTheoreticallyDominant a' :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_baseChangeMap f g t a ha).flip
  let _ : IsClosedImmersion i' := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) (isPullback_baseChangeMap g h t i hi).flip inferInstance
  obtain ⟨v, -, hsurj, hproper⟩ := exists_proper_surj_of_two_dominant_factorizations
    a' i' b j (pullback.snd h t) e
  let _ : Surjective v := hsurj
  let _ : IsProper v := hproper
  let w := pullback.fst g t
  have h₁ : topologicalKrullDim P ≤ topologicalKrullDim ↥(pullback g t : Scheme.{u}) :=
    dim_le_of_closed_surjective w w.continuous w.isClosedMap w.surjective
  have h₂ : topologicalKrullDim ↥(pullback g t : Scheme.{u}) ≤ topologicalKrullDim B :=
    dim_le_of_closed_surjective v v.continuous v.isClosedMap v.surjective
  exact h₁.trans h₂

end
end DotTwoMerel.ProperImageDimensionDraft

end Src_DotTwoProperImageDimensionDraft

section Src_DotTwoTamePort004

namespace RamificationTheory.HilbertRamification.DiscreteValuationRing

open IsLocalRing

universe u v

private theorem residue_eq_one_iff_sub_one_mem
    {R : Type u} [CommRing R] [IsLocalRing R] (x : R) :
    residue R x = 1 ↔ x - 1 ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]

theorem mem_principalUnitInertia_iff_sub_one_mem
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (G : Type v) [Group G] [MulSemiringAction G R]
    (σ : (maximalIdeal R).inertia G) :
    σ ∈ principalUnitInertia R G ↔
      ∀ x : R, ∃ a : Rˣ,
        (σ : G) • x = x * (a : R) ∧ (a : R) - 1 ∈ maximalIdeal R := by
  change (∀ x : R, ∃ a : Rˣ,
    (σ : G) • x = x * (a : R) ∧ residue R (a : R) = 1) ↔ _
  simp only [residue_eq_one_iff_sub_one_mem]

end RamificationTheory.HilbertRamification.DiscreteValuationRing

end Src_DotTwoTamePort004

section Src_DotTwoTamePort009

namespace RamificationTheory.HilbertRamification.ValuationSubring

universe u v

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

theorem ramificationGroup_isPGroup_of_residueChar
    (A : ValuationSubring L) (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField A) p] [Finite (ramificationGroup K A)] :
    IsPGroup p (ramificationGroup K A) := by
  intro σ
  obtain ⟨a, m, hm, hfactor⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos σ).ne' p (Fact.out : p.Prime).ne_one
  refine ⟨a, ?_⟩
  apply ramificationGroup_eq_one_of_pow_eq_one_of_residue_natCast_ne_zero K A
    (σ ^ (p ^ a)) m ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p m).not.mpr hm)
  rw [← pow_mul, ← hfactor]
  exact pow_orderOf_eq_one σ

theorem ramificationGroup_eq_bot_of_residueCharZero
    (A : ValuationSubring L) [CharZero (IsLocalRing.ResidueField A)]
    [Finite (ramificationGroup K A)] :
    ramificationGroup K A = ⊥ := by
  apply bot_unique
  intro σ hσ
  change σ = 1
  let τ : ramificationGroup K A := ⟨σ, hσ⟩
  have hτ : τ = 1 :=
    ramificationGroup_eq_one_of_pow_eq_one_of_residue_natCast_ne_zero K A
      τ (orderOf τ) (Nat.cast_ne_zero.mpr (orderOf_pos τ).ne') (pow_orderOf_eq_one τ)
  exact congrArg (fun t : ramificationGroup K A => (t : inertiaGroup K A)) hτ

end RamificationTheory.HilbertRamification.ValuationSubring

end Src_DotTwoTamePort009

section Src_DotTwoTamePort045

namespace ValuationTheory.Henselian

open Polynomial

variable {R : Type*} [CommRing R] {I : Ideal R} [I.IsMaximal] [HenselianRing R I]

theorem exists_coprime_factor_lift
    (f : R[X]) (gbar hbar : (R ⧸ I)[X])
    (hf : f.Monic) (hgbar : gbar.Monic) (hhbar : hbar.Monic)
    (hfac : f.map (Ideal.Quotient.mk I) = gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ g h : R[X], g.Monic ∧ h.Monic ∧ f = g * h ∧
      g.natDegree = gbar.natDegree ∧ h.natDegree = hbar.natDegree ∧
      g.map (Ideal.Quotient.mk I) = gbar ∧ h.map (Ideal.Quotient.mk I) = hbar ∧
      IsCoprime g h := by
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top (inferInstance : I.IsMaximal))
  have hn : f.natDegree = gbar.natDegree + hbar.natDegree := by
    calc
      f.natDegree = (f.map (Ideal.Quotient.mk I)).natDegree :=
        (hf.natDegree_map (Ideal.Quotient.mk I)).symm
      _ = gbar.natDegree + hbar.natDegree := by
        rw [hfac, hgbar.natDegree_mul hhbar]
  let p : MonicDegreeEq R f.natDegree := MonicDegreeEq.mk f hf rfl
  let g₀ : MonicDegreeEq (R ⧸ I) gbar.natDegree := MonicDegreeEq.mk gbar hgbar rfl
  let h₀ : MonicDegreeEq (R ⧸ I) hbar.natDegree := MonicDegreeEq.mk hbar hhbar rfl
  let c : { q : MonicDegreeEq (R ⧸ I) gbar.natDegree ×
      MonicDegreeEq (R ⧸ I) hbar.natDegree //
      q.1.1 * q.2.1 = p.1.map (algebraMap R (R ⧸ I)) ∧ IsCoprime q.1.1 q.2.1 } :=
    ⟨(g₀, h₀), hfac.symm, hcop⟩
  let σ : UniversalCoprimeFactorizationRing gbar.natDegree hbar.natDegree hn p →ₐ[R]
      R ⧸ I :=
    (UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I)
      gbar.natDegree hbar.natDegree hn p).symm c
  obtain ⟨τ, hτ⟩ := exists_etale_lift σ
  let factors := UniversalCoprimeFactorizationRing.homEquiv R
    gbar.natDegree hbar.natDegree hn p τ
  have hres : (UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I)
      gbar.natDegree hbar.natDegree hn p ((Ideal.Quotient.mkₐ R I).comp τ)).1 = c.1 := by
    rw [hτ]
    exact congrArg Subtype.val
      ((UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I)
        gbar.natDegree hbar.natDegree hn p).apply_symm_apply c)
  have hg : factors.1.1.1.map (Ideal.Quotient.mk I) = gbar := by
    have heq := UniversalCoprimeFactorizationRing.homEquiv_comp_fst R
      gbar.natDegree hbar.natDegree hn p τ (Ideal.Quotient.mkₐ R I)
    have hfst := congrArg (fun q => q.1.1) hres
    rw [heq] at hfst
    exact hfst
  have hh : factors.1.2.1.map (Ideal.Quotient.mk I) = hbar := by
    have heq := UniversalCoprimeFactorizationRing.homEquiv_comp_snd R
      gbar.natDegree hbar.natDegree hn p τ (Ideal.Quotient.mkₐ R I)
    have hsnd := congrArg (fun q => q.2.1) hres
    rw [heq] at hsnd
    exact hsnd
  refine ⟨factors.1.1.1, factors.1.2.1, factors.1.1.monic, factors.1.2.monic,
    ?_, ?_, ?_, hg, hh, factors.2.2⟩
  · simpa only [Algebra.algebraMap_self, Polynomial.map_id, p, MonicDegreeEq.mk_coe]
      using factors.2.1.symm
  · exact ((factors.1.1.monic.natDegree_map (Ideal.Quotient.mk I)).symm).trans
      (congrArg Polynomial.natDegree hg)
  · exact ((factors.1.2.monic.natDegree_map (Ideal.Quotient.mk I)).symm).trans
      (congrArg Polynomial.natDegree hh)

end ValuationTheory.Henselian

end Src_DotTwoTamePort045

section Src_DotTwoTamePort063

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_map_natDegree_le_of_natDegree_le
    {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
    {P : R[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    (P.map φ).natDegree ≤ d :=
  Polynomial.natDegree_map_le.trans hP

theorem henselFactorization_natDegree_eq_of_residue_eq_of_le
    {R : Type*} [CommRing R] [IsLocalRing R]
    {P : R[X]} {gbar : (IsLocalRing.ResidueField R)[X]} {m : ℕ}
    (hP : P.natDegree ≤ m)
    (hmap : P.map (IsLocalRing.residue R) = gbar)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0) :
    P.natDegree = m := by
  refine le_antisymm hP ?_
  have hcoeff_map :=
    congrArg (fun Q : (IsLocalRing.ResidueField R)[X] => Q.coeff m) hmap
  have hcoeff :
      IsLocalRing.residue R (P.coeff m) = gbar.coeff m := by
    simpa [Polynomial.coeff_map] using hcoeff_map
  have hgcoeff : gbar.coeff m ≠ 0 := by
    simpa [Polynomial.leadingCoeff, hgbar_nat] using hglead
  have hPcoeff : P.coeff m ≠ 0 := by
    intro hzero
    apply hgcoeff
    rw [← hcoeff, hzero, map_zero]
  exact Polynomial.le_natDegree_of_ne_zero hPcoeff

theorem henselFactorization_residual_right_natDegree_le
    {k : Type*} [Field k] {fbar gbar hbar : k[X]} {m d : ℕ}
    (hfbar : fbar = gbar * hbar)
    (hf : fbar.natDegree ≤ d)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0) :
    hbar.natDegree ≤ d - m := by
  by_cases hh : hbar = 0
  · simp [hh]
  · have hg : gbar ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hglead
    have hprod : (gbar * hbar).natDegree ≤ d := by
      simpa [hfbar] using hf
    have hsum : m + hbar.natDegree ≤ d := by
      simpa [hgbar_nat, Polynomial.natDegree_mul hg hh] using hprod
    exact Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hsum)

theorem henselFactorization_error_natDegree_le
    {R : Type*} [CommRing R] {f g h : R[X]} {d m : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ m)
    (hh : h.natDegree ≤ d - m) (hmd : m ≤ d) :
    (f - g * h).natDegree ≤ d := by
  have hmul : (g * h).natDegree ≤ d := by
    have hmul' : (g * h).natDegree ≤ m + (d - m) :=
      Polynomial.natDegree_mul_le_of_le hg hh
    have hsum : m + (d - m) = d := by
      rw [Nat.add_comm, Nat.sub_add_cancel hmd]
    simpa [hsum] using hmul'
  have hsub := Polynomial.natDegree_sub_le_of_le hf hmul
  simpa using hsub

theorem henselFactorization_factor_natDegree_le_of_constant_mul_eq
    {R : Type*} [CommRing R] [NoZeroDivisors R] {a : R} (ha : a ≠ 0)
    {P Q : R[X]} {d : ℕ}
    (hP : P.natDegree ≤ d) (hfactor : P = Polynomial.C a * Q) :
    Q.natDegree ≤ d := by
  have hCQ : (Polynomial.C a * Q).natDegree ≤ d := by
    simpa [hfactor] using hP
  simpa [Polynomial.natDegree_C_mul (p := Q) (a0 := ha)] using hCQ

theorem henselFactorization_error_factor_natDegree_le
    {R : Type*} [CommRing R] [NoZeroDivisors R] {π : R} {n : ℕ}
    (hπn : π ^ n ≠ 0)
    {f g h fn : R[X]} {d m : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ m)
    (hh : h.natDegree ≤ d - m) (hmd : m ≤ d)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn) :
    fn.natDegree ≤ d :=
  henselFactorization_factor_natDegree_le_of_constant_mul_eq
    (a := π ^ n) hπn
    (P := f - g * h) (Q := fn)
    (henselFactorization_error_natDegree_le hf hg hh hmd)
    hfactor

theorem henselFactorization_error_factor_residue_natDegree_le
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hπn : π ^ n ≠ 0)
    {f g h fn : R[X]} {d m : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ m)
    (hh : h.natDegree ≤ d - m) (hmd : m ≤ d)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn) :
    (fn.map (IsLocalRing.residue R)).natDegree ≤ d :=
  henselFactorization_map_natDegree_le_of_natDegree_le
    (IsLocalRing.residue R)
    (henselFactorization_error_factor_natDegree_le
      (π := π) hπn hf hg hh hmd hfactor)

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort063

section Src_DotTwoTatePowerImageRankDraft

open scoped TensorProduct

namespace DotTwoMerel.TatePowerImageRankDraft
noncomputable section

theorem tate_finrank_eq_of_full_specialization_power_factor
    {ℓ : ℕ} [Fact ℓ.Prime] {A H P : Type*}
    [AddCommGroup A] [AddCommGroup H] [AddCommGroup P]
    (e : TateModule ℓ A ≃ₗ[ℤ_[ℓ]] TateModule ℓ H)
    (i : P →+ H) (a : H →+ P) (hi : Function.Injective i)
    (n : ℕ) (hn : ¬ ℓ ∣ n) (hf : ∀ x : H, i (a x) = n • x) :
    Module.finrank ℤ_[ℓ] (TateModule ℓ A) = Module.finrank ℤ_[ℓ] (TateModule ℓ P) :=
  (e.trans (tateEquiv_of_mul_factor i a hi n hn hf).symm).finrank_eq

theorem rational_tate_finrank_eq_of_full_specialization_power_factor
    {ℓ : ℕ} [Fact ℓ.Prime] {A H P : Type*}
    [AddCommGroup A] [AddCommGroup H] [AddCommGroup P]
    (e : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ A) ≃ₗ[ℚ_[ℓ]]
      (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ H))
    (i : P →+ H) (a : H →+ P) (hi : Function.Injective i)
    (n : ℕ) (hn : ¬ ℓ ∣ n) (hf : ∀ x : H, i (a x) = n • x) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ A) =
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ P) := by
  let j := (tateEquiv_of_mul_factor i a hi n hn hf).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  exact (e.trans j.symm).finrank_eq

theorem no_smaller_proper_power_image_of_full_specialization
    {ℓ : ℕ} [Fact ℓ.Prime] {A H P : Type*}
    [AddCommGroup A] [AddCommGroup H] [AddCommGroup P]
    (e : TateModule ℓ A ≃ₗ[ℤ_[ℓ]] TateModule ℓ H)
    (i : P →+ H) (a : H →+ P) (hi : Function.Injective i)
    (n : ℕ) (hn : ¬ ℓ ∣ n) (hf : ∀ x : H, i (a x) = n • x)
    {g d : ℕ} (bA : Module.Basis (Fin (2 * g)) ℤ_[ℓ] (TateModule ℓ A))
    (bP : Module.Basis (Fin (2 * d)) ℤ_[ℓ] (TateModule ℓ P)) (hd : d < g) : False := by
  have h := tate_finrank_eq_of_full_specialization_power_factor e i a hi n hn hf
  rw [Module.finrank_eq_card_basis bA, Module.finrank_eq_card_basis bP] at h
  simp only [Fintype.card_fin] at h
  omega

theorem no_smaller_proper_p_power_image_of_full_specialization
    {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hpℓ : p ≠ ℓ)
    {A H P : Type*} [AddCommGroup A] [AddCommGroup H] [AddCommGroup P]
    (e : TateModule ℓ A ≃ₗ[ℤ_[ℓ]] TateModule ℓ H)
    (i : P →+ H) (a : H →+ P) (hi : Function.Injective i)
    (m : ℕ) (hf : ∀ x : H, i (a x) = p ^ m • x)
    {g d : ℕ} (bA : Module.Basis (Fin (2 * g)) ℤ_[ℓ] (TateModule ℓ A))
    (bP : Module.Basis (Fin (2 * d)) ℤ_[ℓ] (TateModule ℓ P)) (hd : d < g) : False := by
  have hcop : ℓ.Coprime p := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr
    (fun h => hpℓ (((Fact.out : p.Prime).eq_one_or_self_of_dvd ℓ h).resolve_left
      (Fact.out : ℓ.Prime).ne_one).symm)
  have hn : ¬ ℓ ∣ p ^ m := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp (hcop.pow_right m)
  exact no_smaller_proper_power_image_of_full_specialization e i a hi (p ^ m) hn hf bA bP hd

end
end DotTwoMerel.TatePowerImageRankDraft

end Src_DotTwoTatePowerImageRankDraft

section Src_DotTwoTorusNYLL04

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace GroupSchemes

def baseChangeCompIso {S S' S'' : Scheme.{u}} (f : S'' ⟶ S') (g : S' ⟶ S) :
    baseChange (f ≫ g) ≅ baseChange g ⋙ baseChange f :=
  Functor.mapCommGrpNatIso (Over.pullbackComp f g) ≪≫ Functor.mapCommGrpCompIso

end GroupSchemes

variable {K : Type u} [Field K]

class IsSplitTorus (G : CommGrp (Over (Spec (CommRingCat.of K)))) : Prop where

  exists_split : ∃ r : ℕ, Nonempty (G ≅ GroupSchemes.splitTorus K r)

class IsTorus (G : CommGrp (Over (Spec (CommRingCat.of K)))) : Prop where

  exists_geometric_split : ∃ r : ℕ, ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (f : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K)),
    Nonempty ((GroupSchemes.baseChange f).obj G ≅ GroupSchemes.splitTorus Ω r)

namespace IsSplitTorus

variable {G H : CommGrp (Over (Spec (CommRingCat.of K)))}

instance splitTorus (r : ℕ) : IsSplitTorus (GroupSchemes.splitTorus K r) :=
  ⟨r, ⟨Iso.refl _⟩⟩

theorem of_iso (e : G ≅ H) [IsSplitTorus G] : IsSplitTorus H := by
  obtain ⟨r, ⟨a⟩⟩ := exists_split (G := G)
  exact ⟨r, ⟨e.symm ≪≫ a⟩⟩

theorem iso_iff (e : G ≅ H) : IsSplitTorus G ↔ IsSplitTorus H :=
  ⟨fun _ => of_iso e, fun _ => of_iso e.symm⟩

end IsSplitTorus

namespace IsTorus

variable {G H : CommGrp (Over (Spec (CommRingCat.of K)))}

theorem of_iso (e : G ≅ H) [IsTorus G] : IsTorus H := by
  obtain ⟨r, hr⟩ := exists_geometric_split (G := G)
  refine ⟨r, fun Ω _ _ f => ?_⟩
  obtain ⟨a⟩ := hr Ω f
  exact ⟨((GroupSchemes.baseChange f).mapIso e).symm ≪≫ a⟩

theorem iso_iff (e : G ≅ H) : IsTorus G ↔ IsTorus H :=
  ⟨fun _ => of_iso e, fun _ => of_iso e.symm⟩

theorem geometric_split (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (f : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of K)) [IsTorus G] :
    IsSplitTorus ((GroupSchemes.baseChange f).obj G) := by
  obtain ⟨r, hr⟩ := exists_geometric_split (G := G)
  exact ⟨r, hr Ω f⟩

instance baseChange {L : Type u} [Field L]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) [IsTorus G] :
    IsTorus ((GroupSchemes.baseChange f).obj G) := by
  obtain ⟨r, hr⟩ := exists_geometric_split (G := G)
  refine ⟨r, fun Ω _ _ g => ?_⟩
  obtain ⟨a⟩ := hr Ω (g ≫ f)
  exact ⟨((GroupSchemes.baseChangeCompIso g f).app G).symm ≪≫ a⟩

end IsTorus

end AlgebraicGeometry

end

end Src_DotTwoTorusNYLL04

section Src_DotTwoTorusNYLL11

noncomputable section

universe u

open CategoryTheory
open scoped Polynomial LaurentPolynomial

namespace AlgebraicGeometry.GroupSchemes

variable (R : Type u) [CommRing R]

def splitTorusAlgebraSucc (r : ℕ) :
    splitTorusAlgebra R (r + 1) ≃ₐ[R] (splitTorusAlgebra R r)[T;T⁻¹] :=
  (AddMonoidAlgebra.domCongr R R
    (Fin.consLinearEquiv ℤ (fun _ : Fin (r + 1) => ℤ)).toAddEquiv.symm).trans
      (AddMonoidAlgebra.curryAlgEquiv R)

private theorem laurent_smooth (A : Type u) [CommRing A] :
    Algebra.Smooth A A[T;T⁻¹] := by
  have : IsScalarTower A A[X] A[T;T⁻¹] :=
    IsScalarTower.of_algebraMap_eq fun a => by
      exact (Polynomial.toLaurentAlg (R := A)).commutes a |>.symm
  have : Algebra.Smooth A A[X] := {}
  have : Algebra.Smooth A[X] A[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : A[X])
  exact Algebra.Smooth.comp A A[X] A[T;T⁻¹]

theorem splitTorusAlgebra_smooth (r : ℕ) : Algebra.Smooth R (splitTorusAlgebra R r) := by
  induction r with
  | zero =>
    have : Algebra.Smooth R R := {}
    exact Algebra.Smooth.of_equiv
      (AddMonoidAlgebra.bialgEquivOfSubsingleton (R := R) (Fin 0 → ℤ)).toAlgEquiv.symm
  | succ r ih =>
    have : Algebra.Smooth R (splitTorusAlgebra R r) := ih
    have : Algebra.Smooth (splitTorusAlgebra R r) (splitTorusAlgebra R r)[T;T⁻¹] :=
      laurent_smooth (splitTorusAlgebra R r)
    have : Algebra.Smooth R (splitTorusAlgebra R r)[T;T⁻¹] :=
      Algebra.Smooth.comp R (splitTorusAlgebra R r) (splitTorusAlgebra R r)[T;T⁻¹]
    exact Algebra.Smooth.of_equiv (splitTorusAlgebraSucc R r).symm

instance splitTorus_smooth (r : ℕ) : Smooth (splitTorus R r).X.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (splitTorusAlgebra R r))))
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (splitTorusAlgebra_smooth R r)

end AlgebraicGeometry.GroupSchemes

end

end Src_DotTwoTorusNYLL11
