import Mathlib
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Ring.Subring.Pointwise
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Monoidal.Limits.HasLimits
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs
import Conjectures.Erdos.MerelMaximalWeil.M003
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014

section Src_DotTwoChevalleyPort030

noncomputable section

open IsDedekindDomain WithZero IsLocalRing

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

abbrev Divisor : Type _ := Place K F →₀ ℤ

namespace Divisor

variable {K F}

def degree : Divisor K F →+ ℤ :=
  Finsupp.liftAddHom fun v => AddMonoidHom.mulRight (v.deg : ℤ)
@[simp]
theorem degree_single (v : Place K F) (n : ℤ) :
    degree (Finsupp.single v n) = n * v.deg := by
  exact Finsupp.liftAddHom_apply_single (fun w => AddMonoidHom.mulRight (w.deg : ℤ)) v n

def degZero : AddSubgroup (Divisor K F) := degree.ker

theorem mem_degZero {D : Divisor K F} : D ∈ degZero (K := K) (F := F) ↔ degree D = 0 :=
  Iff.rfl

def IsPrincipal (D : Divisor K F) : Prop := ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F, D v = v.ord f

def principal : AddSubgroup (Divisor K F) where
  carrier := {D | IsPrincipal D}
  zero_mem' := ⟨1, one_ne_zero, fun v => v.ord_one.symm⟩; add_mem' := by
    rintro D E ⟨f, hf, hD⟩ ⟨g, hg, hE⟩
    exact ⟨f * g, mul_ne_zero hf hg, fun v => by
      rw [Finsupp.add_apply, hD v, hE v, v.ord_mul hf hg]⟩
  neg_mem' := by
    rintro D ⟨f, hf, hD⟩
    exact ⟨f⁻¹, inv_ne_zero hf, fun v => by
      rw [Finsupp.neg_apply, hD v, v.ord_inv]⟩

theorem mem_principal {D : Divisor K F} :
    D ∈ principal (K := K) (F := F) ↔ IsPrincipal D := Iff.rfl

end Divisor

class HasPrincipalDivisors : Prop where

  exists_divisor : ∀ f : F, f ≠ 0 → ∃ D : Divisor K F,
    (∀ v : Place K F, D v = v.ord f) ∧ Divisor.degree D = 0

abbrev Pic : Type _ := Divisor K F ⧸ Divisor.principal (K := K) (F := F)

abbrev Pic0 : Type _ :=
  Divisor.degZero (K := K) (F := F) ⧸
    (Divisor.principal (K := K) (F := F)).addSubgroupOf (Divisor.degZero (K := K) (F := F))

namespace Pic0

variable {K F}

def mk (D : Divisor.degZero (K := K) (F := F)) : Pic0 K F := QuotientAddGroup.mk D

theorem mk_surjective : Function.Surjective (mk (K := K) (F := F)) :=
  QuotientAddGroup.mk_surjective
@[simp]
theorem mk_add (D E : Divisor.degZero (K := K) (F := F)) : mk (D + E) = mk D + mk E := rfl
@[simp]
theorem mk_zero : mk (0 : Divisor.degZero (K := K) (F := F)) = 0 := rfl

variable (K F) in

def torsion (n : ℕ) : AddSubgroup (Pic0 K F) :=
  (Submodule.torsionBy ℤ (Pic0 K F) (n : ℤ)).toAddSubgroup

theorem mem_torsion {n : ℕ} {x : Pic0 K F} : x ∈ torsion K F n ↔ (n : ℤ) • x = 0 :=
  Submodule.mem_torsionBy_iff _ _

end Pic0

def AbelJacobiCard (p : ℕ) (g : ℕ) : Prop :=
  ∀ n : ℕ, Nat.card (Pic0.torsion K F (p ^ n)) = p ^ (2 * g * n)

namespace Divisor

open scoped Pointwise

variable {K F}

instance : DistribMulAction (F ≃ₐ[K] F) (Divisor K F) := Finsupp.comapDistribMulAction

theorem smul_def (σ : F ≃ₐ[K] F) (D : Divisor K F) :
    σ • D = Finsupp.mapDomain (σ • ·) D := rfl
@[simp]
theorem smul_single (σ : F ≃ₐ[K] F) (v : Place K F) (n : ℤ) :
    σ • Finsupp.single v n = Finsupp.single (σ • v) n := by
  rw [smul_def, Finsupp.mapDomain_single]

theorem smul_apply_smul (σ : F ≃ₐ[K] F) (D : Divisor K F) (v : Place K F) :
    (σ • D) (σ • v) = D v := by
  rw [smul_def]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective σ) D v

theorem smul_apply (σ : F ≃ₐ[K] F) (D : Divisor K F) (w : Place K F) :
    (σ • D) w = D (σ⁻¹ • w) := by
  have : (σ • D) (σ • (σ⁻¹ • w)) = D (σ⁻¹ • w) := smul_apply_smul σ D (σ⁻¹ • w)
  rwa [smul_inv_smul] at this
@[simp]
theorem degree_smul (σ : F ≃ₐ[K] F) (D : Divisor K F) : degree (σ • D) = degree D := by
  induction D using Finsupp.induction with
  | zero => rw [smul_zero]
  | single_add v n D _ _ ih =>
      rw [smul_add, map_add, map_add, ih, smul_single, degree_single, degree_single,
        Place.deg_smul]

theorem smul_mem_degZero (σ : F ≃ₐ[K] F) {D : Divisor K F}
    (hD : D ∈ degZero (K := K) (F := F)) : σ • D ∈ degZero (K := K) (F := F) := by
  rwa [mem_degZero, degree_smul]

theorem smul_mem_principal (σ : F ≃ₐ[K] F) {D : Divisor K F}
    (hD : D ∈ principal (K := K) (F := F)) : σ • D ∈ principal (K := K) (F := F) := by
  obtain ⟨f, hf, hD⟩ := hD
  refine ⟨σ f, (map_ne_zero σ).mpr hf, fun w => ?_⟩
  rw [smul_apply, hD (σ⁻¹ • w)]
  have h := Place.ord_smul σ (σ⁻¹ • w) f
  rw [smul_inv_smul] at h
  exact h.symm

end Divisor

namespace Pic0

open scoped Pointwise

variable {K F}

def degZeroSMulHom (σ : F ≃ₐ[K] F) :
    Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K) (F := F) :=
  ((DistribSMul.toAddMonoidHom (Divisor K F) σ).domRestrict
    (Divisor.degZero (K := K) (F := F))).codRestrict _
    (fun D => Divisor.smul_mem_degZero σ D.2)
@[simp]
theorem coe_degZeroSMulHom (σ : F ≃ₐ[K] F) (D : Divisor.degZero (K := K) (F := F)) :
    (degZeroSMulHom σ D : Divisor K F) = σ • (D : Divisor K F) := rfl

instance : SMul (F ≃ₐ[K] F) (Pic0 K F) where
  smul σ := QuotientAddGroup.map _ _ (degZeroSMulHom σ) (by
    rintro ⟨D, hD0⟩ hD
    simp only [AddSubgroup.mem_addSubgroupOf] at hD ⊢
    exact Divisor.smul_mem_principal σ hD)

theorem smul_mk (σ : F ≃ₐ[K] F) (D : Divisor.degZero (K := K) (F := F)) :
    σ • (mk D) = mk (degZeroSMulHom σ D) := rfl

instance : DistribMulAction (F ≃ₐ[K] F) (Pic0 K F) where
  one_smul x := by
    obtain ⟨D, rfl⟩ := mk_surjective x
    rw [smul_mk]
    exact congrArg mk (Subtype.ext (by rw [coe_degZeroSMulHom, one_smul]))
  mul_smul σ τ x := by
    obtain ⟨D, rfl⟩ := mk_surjective x
    rw [smul_mk, smul_mk, smul_mk]
    exact congrArg mk (Subtype.ext (by simp only [coe_degZeroSMulHom]; rw [mul_smul]))
  smul_zero σ := by
    change σ • mk 0 = mk 0
    rw [smul_mk]
    exact congrArg mk (map_zero _)
  smul_add σ x y := by
    obtain ⟨D, rfl⟩ := mk_surjective x
    obtain ⟨E, rfl⟩ := mk_surjective y
    change σ • mk (D + E) = mk (degZeroSMulHom σ D) + mk (degZeroSMulHom σ E)
    rw [smul_mk]
    exact congrArg mk (map_add _ _ _)

end Pic0

end AlgebraicCurve

end

end Src_DotTwoChevalleyPort030

section Src_DotTwoChevalleyPort035

noncomputable section

open WithZero IsLocalRing

namespace AlgebraicCurve

namespace Place

section Congr

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (e : F ≃+* F')

def comapSymmRingEquiv (V : ValuationSubring F) :
    V ≃+* (V.comap (e.symm : F' →+* F)) where
  toFun x := ⟨e x, by
    rw [ValuationSubring.mem_comap]
    change e.symm (e x) ∈ V
    rw [e.symm_apply_apply]
    exact x.2⟩
  invFun y := ⟨e.symm y, y.2⟩
  left_inv x := by
    ext
    exact e.symm_apply_apply x
  right_inv y := by
    ext
    exact e.apply_symm_apply y
  map_mul' x y := by
    ext
    exact e.map_mul x y
  map_add' x y := by
    ext
    exact e.map_add x y
@[simp]
theorem coe_comapSymmRingEquiv_apply (V : ValuationSubring F) (x : V) :
    ((comapSymmRingEquiv e V x : (V.comap (e.symm : F' →+* F))) : F') = e x := rfl

variable (he : ∀ a : K, e (algebraMap K F a) = algebraMap K F' a)
include he

theorem symm_algebraMap_comm (a : K) : e.symm (algebraMap K F' a) = algebraMap K F a := by
  rw [← he a, e.symm_apply_apply]

def congrRingEquiv (v : Place K F) : Place K F' where
  toValuationSubring := v.toValuationSubring.comap (e.symm : F' →+* F)
  algebraMap_mem' a := by
    rw [ValuationSubring.mem_comap]
    change e.symm (algebraMap K F' a) ∈ v.toValuationSubring
    rw [symm_algebraMap_comm e he a]
    exact v.algebraMap_mem' a
  ne_top' := fun h =>
    v.ne_top' (SetLike.ext fun x =>
      ⟨fun _ => ValuationSubring.mem_top x, fun _ => by
        have hx : e x ∈ v.toValuationSubring.comap (e.symm : F' →+* F) := by
          rw [h]
          exact ValuationSubring.mem_top _
        rw [ValuationSubring.mem_comap] at hx
        have : e.symm (e x) ∈ v.toValuationSubring := hx
        rwa [e.symm_apply_apply] at this⟩)
  isPrincipalIdealRing' :=
    IsPrincipalIdealRing.of_surjective
      (comapSymmRingEquiv e v.toValuationSubring : _ ≃+* _)
      (comapSymmRingEquiv e v.toValuationSubring).surjective
@[simp]
theorem congrRingEquiv_toValuationSubring (v : Place K F) :
    (congrRingEquiv e he v).toValuationSubring
      = v.toValuationSubring.comap (e.symm : F' →+* F) := rfl

def congrValuationSubringEquiv (v : Place K F) :
    v.toValuationSubring ≃+* (congrRingEquiv e he v).toValuationSubring :=
  comapSymmRingEquiv e v.toValuationSubring
@[simp]
theorem coe_congrValuationSubringEquiv_apply (v : Place K F) (x : v.toValuationSubring) :
    ((congrValuationSubringEquiv e he v x :
      (congrRingEquiv e he v).toValuationSubring) : F') = e x := rfl

theorem ord_congrRingEquiv (v : Place K F) (f : F) :
    (congrRingEquiv e he v).ord (e f) = v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [map_zero, Place.ord_zero]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ
  have hπ' : Irreducible (comapSymmRingEquiv e v.toValuationSubring π) :=
    (MulEquiv.irreducible_iff (comapSymmRingEquiv e v.toValuationSubring)).mpr hπ
  have hu' : IsUnit (comapSymmRingEquiv e v.toValuationSubring (u : v.toValuationSubring)) :=
    u.isUnit.map (comapSymmRingEquiv e v.toValuationSubring)
  have key : e f
      = ((hu'.unit : (v.toValuationSubring.comap (e.symm : F' →+* F))) : F')
        * (((comapSymmRingEquiv e v.toValuationSubring π :
            (v.toValuationSubring.comap (e.symm : F' →+* F))) : F') ^ (v.ord f)) := by
    rw [IsUnit.unit_spec, coe_comapSymmRingEquiv_apply, coe_comapSymmRingEquiv_apply,
      ← map_zpow₀, ← map_mul, ← hu]
  rw [key]
  exact (congrRingEquiv e he v).ord_unit_smul_zpow hu'.unit hπ' (v.ord f)

def congrResidueAlgEquiv (v : Place K F) :
    v.ResidueField ≃ₐ[K] (congrRingEquiv e he v).ResidueField :=
  AlgEquiv.ofRingEquiv
    (f := IsLocalRing.ResidueField.mapEquiv (congrValuationSubringEquiv e he v))
    (fun a => by
      have h3 : (congrValuationSubringEquiv e he v)
            (algebraMap K v.toValuationSubring a)
          = algebraMap K (congrRingEquiv e he v).toValuationSubring a := by
        ext
        rw [coe_congrValuationSubringEquiv_apply, coe_algebraMap, coe_algebraMap]
        exact he a
      change IsLocalRing.ResidueField.mapEquiv _ (IsLocalRing.residue _ _)
        = IsLocalRing.residue _ _
      rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
      exact congrArg _ h3)

theorem deg_congrRingEquiv (v : Place K F) : (congrRingEquiv e he v).deg = v.deg :=
  ((congrResidueAlgEquiv e he v).toLinearEquiv.finrank_eq).symm

def congrEquiv : Place K F ≃ Place K F' where
  toFun := congrRingEquiv e he
  invFun := congrRingEquiv e.symm (symm_algebraMap_comm e he)
  left_inv v := by
    apply Place.ext
    refine SetLike.ext fun x => ?_
    change e.symm (e.symm.symm x) ∈ v.toValuationSubring ↔ x ∈ v.toValuationSubring
    rw [RingEquiv.symm_symm, e.symm_apply_apply]
  right_inv v := by
    apply Place.ext
    refine SetLike.ext fun x => ?_
    change e.symm.symm (e.symm x) ∈ v.toValuationSubring ↔ x ∈ v.toValuationSubring
    rw [RingEquiv.symm_symm, e.apply_symm_apply]
@[simp]
theorem congrEquiv_apply (v : Place K F) : congrEquiv e he v = congrRingEquiv e he v := rfl
@[simp]
theorem congrEquiv_symm_apply (v : Place K F') :
    (congrEquiv e he).symm v = congrRingEquiv e.symm (symm_algebraMap_comm e he) v := rfl

end Congr

end Place

end AlgebraicCurve

end

end Src_DotTwoChevalleyPort035

section Src_DotTwoChevalleyPort044

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.exists_isAffineOpen_forall_mem_of_isImmersion_proj
open AlgebraicGeometry

universe u v

open CategoryTheory

namespace AlgebraicGeometry

section ProjOpen

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

namespace Proj
open Proj
end Proj
open scoped Proj in
theorem Proj.exists_basicOpen_le_forall_mem_of_finset (U : (Proj 𝒜).Opens) (S : Finset (Proj 𝒜))
    (hS : ∀ x ∈ S, x ∈ U) :
    ∃ (n : ℕ) (f : A), 0 < n ∧ f ∈ 𝒜 n ∧ Proj.basicOpen 𝒜 f ≤ U ∧ ∀ x ∈ S, x ∈ Proj.basicOpen 𝒜 f
      := by
  classical
  set Z : Set (Proj 𝒜) := (U : Set (Proj 𝒜))ᶜ with hZdef
  have hZ : IsClosed Z := U.isOpen.isClosed_compl
  set J : HomogeneousIdeal 𝒜 := ProjectiveSpectrum.vanishingIdeal Z with hJdef
  have hZJ : ProjectiveSpectrum.zeroLocus 𝒜 (J : Set A) = Z := by
    exact (ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure 𝒜
      (Z : Set (ProjectiveSpectrum 𝒜))).trans hZ.closure_eq
  have havoid : ∀ p ∈ S.image (fun x : Proj 𝒜 => x.asHomogeneousIdeal),
      ¬ (J ⊓ HomogeneousIdeal.irrelevant 𝒜 ≤ p) := by
    intro p hp hle
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hp
    change (J ⊓ HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ x.asHomogeneousIdeal.toIdeal at hle
    rw [HomogeneousIdeal.toIdeal_inf, x.isPrime.inf_le] at hle
    rcases hle with hle | hle
    · have hxZ : x ∈ Z := by
        rw [← hZJ]
        exact (ProjectiveSpectrum.mem_zeroLocus 𝒜 x _).mpr hle
      exact hxZ (hS x hxS)
    · exact x.not_irrelevant_le hle
  obtain ⟨n, f, hn, hfn, hfI, hf⟩ :=
    (J ⊓ HomogeneousIdeal.irrelevant 𝒜).exists_homogeneous_pos_mem_forall_notMem inf_le_right
      (S.image fun x : Proj 𝒜 => x.asHomogeneousIdeal)
      (fun p hp => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
        exact x.isPrime)
      havoid
  refine ⟨n, f, hn, hfn, ?_, ?_⟩
  · intro y hy
    by_contra hyU
    have hyZ : y ∈ Z := hyU
    rw [← hZJ] at hyZ
    have hfJ : f ∈ J := (inf_le_left : J ⊓ HomogeneousIdeal.irrelevant 𝒜 ≤ J) hfI
    exact (Proj.mem_basicOpen 𝒜 f y).mp hy ((ProjectiveSpectrum.mem_zeroLocus 𝒜 y _).mp hyZ hfJ)
  · intro x hx
    rw [Proj.mem_basicOpen]
    exact hf _ (Finset.mem_image_of_mem _ hx)

open scoped Proj in
theorem Proj.exists_isAffineOpen_le_forall_mem_of_finset (U : (Proj 𝒜).Opens) (S : Finset (Proj 𝒜))
    (hS : ∀ x ∈ S, x ∈ U) :
    ∃ V : (Proj 𝒜).Opens, IsAffineOpen V ∧ V ≤ U ∧ ∀ x ∈ S, x ∈ V := by
  obtain ⟨n, f, hn, hfn, hle, hmem⟩ := Proj.exists_basicOpen_le_forall_mem_of_finset 𝒜 U S hS
  exact ⟨_, Proj.isAffineOpen_basicOpen 𝒜 f hfn hn, hle, hmem⟩

end ProjOpen

namespace IsAffineOpen
open IsAffineOpen
end IsAffineOpen
namespace IsAffineOpen
end IsAffineOpen
end AlgebraicGeometry
end exists_isAffineOpen_forall_mem_of_isImmersion_proj
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.exists_isAffineOpen_forall_mem_of_isImmersion_proj AlgebraicCurves.Geometry.Schemes.Proofs.exists_isAffineOpen_forall_mem_of_isImmersion_proj.AlgebraicGeometry AlgebraicCurves.Geometry.Schemes.Proofs.exists_isAffineOpen_forall_mem_of_isImmersion_proj.AlgebraicGeometry.IsAffineOpen
universe u v
open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry
private theorem AlgebraicGeometry.IsAffineOpen.ι_preimage_of_le {Y : Scheme.{u}} {U V :
  Y.Opens} (hV : IsAffineOpen V) (h : V ≤ U) :
    IsAffineOpen (U.ι ⁻¹ᵁ V) := by
  have himg : IsAffineOpen (U.ι ''ᵁ (U.ι ⁻¹ᵁ V)) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
    exact hV
  have : IsAffine (U.ι ''ᵁ U.ι ⁻¹ᵁ V) := himg
  exact IsAffine.of_isIso (U.ι.isoImage (U.ι ⁻¹ᵁ V)).hom
end
namespace AlgebraicCurves
open AlgebraicGeometry
namespace Geometry
namespace Schemes
namespace Proofs
namespace exists_isAffineOpen_forall_mem_of_isImmersion_proj
universe u v
open CategoryTheory
namespace AlgebraicGeometry

theorem exists_isAffineOpen_forall_mem_of_isImmersion {X Y : Scheme.{u}} (ι : X ⟶ Y) [IsImmersion ι]
    (hY : ∀ (U : Y.Opens) (T : Finset Y), (∀ y ∈ T, y ∈ U) →
      ∃ V : Y.Opens, IsAffineOpen V ∧ V ≤ U ∧ ∀ y ∈ T, y ∈ V)
    (S : Finset X) : ∃ W : X.Opens, IsAffineOpen W ∧ ∀ x ∈ S, x ∈ W := by
  classical
  set U := ι.coborderRange
  set g := ι.liftCoborder
  have hg : g ≫ U.ι = ι := ι.liftCoborder_ι
  obtain ⟨V, hV, hVU, hmem⟩ := hY U (S.image ι.base) (by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    rw [← hg]
    exact (g.base x).2)
  refine ⟨g ⁻¹ᵁ (U.ι ⁻¹ᵁ V), (hV.ι_preimage_of_le hVU).preimage g, fun x hx => ?_⟩
  change x ∈ (g ≫ U.ι) ⁻¹ᵁ V
  rw [hg]
  exact hmem _ (Finset.mem_image_of_mem _ hx)

end AlgebraicGeometry

end exists_isAffineOpen_forall_mem_of_isImmersion_proj
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.exists_isAffineOpen_forall_mem_of_isImmersion_proj
universe u v
open CategoryTheory
theorem AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_isImmersion_proj
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
      [GradedRing 𝒜]
    {X : AlgebraicGeometry.Scheme.{u}} (ι : X ⟶ AlgebraicGeometry.Proj 𝒜)
      [AlgebraicGeometry.IsImmersion ι]
    (S : Finset X) :
    ∃ W : X.Opens, AlgebraicGeometry.IsAffineOpen W ∧ ∀ x ∈ S, x ∈ W :=
  AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_isImmersion ι
    (fun U T hT => AlgebraicGeometry.Proj.exists_isAffineOpen_le_forall_mem_of_finset 𝒜 U T hT) S
end
end ProofImplementation

end Src_DotTwoChevalleyPort044

section Src_DotTwoConvolutionGridDraft

open scoped BigOperators

namespace DotTwoConvolutionGrid

def progression {σ : Type*} (q : ℕ) (x : σ → ℕ) : σ → ℚ :=
  fun i => 1 + (q : ℚ) * (x i : ℚ)

theorem aeval_eq_mul_of_substitution_grid
    {σ τ υ : Type*} (q : ℕ) (hq : 0 < q)
    (A : MvPolynomial σ ℚ) (B : MvPolynomial τ ℚ) (D : MvPolynomial υ ℚ)
    (μ : υ → MvPolynomial (σ ⊕ τ) ℚ)
    (h : ∀ (x : σ → ℕ) (y : τ → ℕ),
      MvPolynomial.eval
          (fun k => MvPolynomial.eval (Sum.elim (progression q x) (progression q y)) (μ k)) D =
        MvPolynomial.eval (progression q x) A * MvPolynomial.eval (progression q y) B)
    {K : Type*} [CommSemiring K] [Algebra ℚ K] (a : σ → K) (b : τ → K) :
    MvPolynomial.aeval (fun k => MvPolynomial.aeval (Sum.elim a b) (μ k)) D =
      MvPolynomial.aeval a A * MvPolynomial.aeval b B := by
  have hId : MvPolynomial.bind₁ μ D =
      MvPolynomial.rename Sum.inl A * MvPolynomial.rename Sum.inr B := by
    apply DotTwoSeparatePolynomialGrid.eq_of_eval_eq_on_progression q hq
    intro z
    have hz : progression q z =
        Sum.elim (progression q (z ∘ Sum.inl)) (progression q (z ∘ Sum.inr)) := by
      funext i
      cases i <;> rfl
    change MvPolynomial.eval (progression q z) (MvPolynomial.bind₁ μ D) =
      MvPolynomial.eval (progression q z)
        (MvPolynomial.rename Sum.inl A * MvPolynomial.rename Sum.inr B)
    rw [hz, map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    simp only [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
    exact h (z ∘ Sum.inl) (z ∘ Sum.inr)
  calc
    _ = MvPolynomial.aeval (Sum.elim a b) (MvPolynomial.bind₁ μ D) :=
      (MvPolynomial.aeval_bind₁ (Sum.elim a b) μ D).symm
    _ = _ := by
      have ha : Sum.elim a b ∘ (Sum.inl : σ → σ ⊕ τ) = a := funext (fun _ => rfl)
      have hb : Sum.elim a b ∘ (Sum.inr : τ → σ ⊕ τ) = b := funext (fun _ => rfl)
      rw [hId, map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, ha, hb]

noncomputable def fromCoefficients {K : Type*} [Semiring K] {n : ℕ} (a : Fin (n + 1) → K) :
    Polynomial K :=
  ∑ i : Fin (n + 1), Polynomial.monomial i.val (a i)

def coefficientsMul {K : Type*} [Semiring K] {m n : ℕ}
    (a : Fin (m + 1) → K) (b : Fin (n + 1) → K) (k : Fin (m + n + 1)) : K :=
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
    if i.val + j.val = k.val then a i * b j else 0

theorem coeff_fromCoefficients_mul {K : Type*} [Semiring K] {m n : ℕ}
    (a : Fin (m + 1) → K) (b : Fin (n + 1) → K) (k : Fin (m + n + 1)) :
    ((fromCoefficients a) * (fromCoefficients b)).coeff k.val = coefficientsMul a b k := by
  classical
  unfold fromCoefficients coefficientsMul
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,
    Polynomial.finsetSum_coeff, Polynomial.monomial_mul_monomial,
    Polynomial.coeff_monomial_apply]

private theorem aeval_symbolic_coefficientsMul
    {K : Type*} [CommSemiring K] [Algebra ℚ K] {m n : ℕ}
    (a : Fin (m + 1) → K) (b : Fin (n + 1) → K) (k : Fin (m + n + 1)) :
    MvPolynomial.aeval (Sum.elim a b)
      (coefficientsMul ((fun i => MvPolynomial.X (Sum.inl i)) :
          Fin (m + 1) → MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℚ)
        (fun j => MvPolynomial.X (Sum.inr j)) k) = coefficientsMul a b k := by
  classical
  simp only [coefficientsMul, map_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : i.val + j.val = k.val <;> simp [hij]

theorem aeval_coefficientsMul_eq_mul_of_grid
    {m n : ℕ} (q : ℕ) (hq : 0 < q)
    (A : MvPolynomial (Fin (m + 1)) ℚ) (B : MvPolynomial (Fin (n + 1)) ℚ)
    (D : MvPolynomial (Fin (m + n + 1)) ℚ)
    (h : ∀ (x : Fin (m + 1) → ℕ) (y : Fin (n + 1) → ℕ),
      MvPolynomial.eval (coefficientsMul (progression q x) (progression q y)) D =
        MvPolynomial.eval (progression q x) A * MvPolynomial.eval (progression q y) B)
    {K : Type*} [CommSemiring K] [Algebra ℚ K]
    (a : Fin (m + 1) → K) (b : Fin (n + 1) → K) :
    MvPolynomial.aeval (coefficientsMul a b) D =
      MvPolynomial.aeval a A * MvPolynomial.aeval b B := by
  let μ := coefficientsMul ((fun i => MvPolynomial.X (Sum.inl i)) :
    Fin (m + 1) → MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℚ)
    (fun j => MvPolynomial.X (Sum.inr j))
  have hμ (x : Fin (m + 1) → ℕ) (y : Fin (n + 1) → ℕ) :
      (fun k => MvPolynomial.eval (Sum.elim (progression q x) (progression q y)) (μ k)) =
        coefficientsMul (progression q x) (progression q y) := by
    funext k
    exact aeval_symbolic_coefficientsMul (progression q x) (progression q y) k
  have H := aeval_eq_mul_of_substitution_grid q hq A B D μ
    (fun x y => by rw [hμ x y]; exact h x y) a b
  have ha :
      (fun k => MvPolynomial.aeval (Sum.elim a b) (μ k)) = coefficientsMul a b := by
    funext k
    exact aeval_symbolic_coefficientsMul a b k
  rw [ha] at H
  exact H

theorem measure_eq_resultant_of_splits
    {K : Type*} [Field K] (D : Polynomial K →* K) (P h : Polynomial K)
    (heven : Even P.natDegree) (hs : h.Splits)
    (hc : ∀ c : K, D (Polynomial.C c) = c ^ P.natDegree)
    (hl : ∀ b : K, D (Polynomial.X - Polynomial.C b) = P.eval b) :
    D h = P.resultant h := by
  calc
    D h = D (Polynomial.C h.leadingCoeff *
        (h.roots.map (fun b => Polynomial.X - Polynomial.C b)).prod) :=
      congrArg D hs.eq_prod_roots
    _ = h.leadingCoeff ^ P.natDegree * (h.roots.map P.eval).prod := by
      simp only [map_mul, hc, map_multiset_prod, Multiset.map_map, Function.comp_def, hl]
    _ = h.resultant P := (Polynomial.resultant_eq_prod_eval h P P.natDegree le_rfl hs).symm
    _ = P.resultant h := by
      rw [Polynomial.resultant_comm h P h.natDegree P.natDegree,
        (heven.mul_left h.natDegree).neg_one_pow, one_mul]

end DotTwoConvolutionGrid

end Src_DotTwoConvolutionGridDraft

section Src_DotTwoIdentityNYLL03

section ProofImplementation

namespace AlgebraicCurves.Geometry.Curves.Proofs.geometricallyIntegral_of_isAlgClosed

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

namespace GeomIntegralOfIsAlgClosed

variable {K : Type u} [Field K]

theorem algebraMap_quotient_bijective_of_isAlgClosed [IsAlgClosed K] {A : Type*} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    Function.Bijective (algebraMap K (A ⧸ m)) := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  have : Algebra.IsIntegral K (A ⧸ m) := inferInstance
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

variable (K) in

noncomputable def pointOfMaximal [IsAlgClosed K] {A : Type*} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] : A →ₐ[K] K :=
  let e := RingEquiv.ofBijective (algebraMap K (A ⧸ m))
    (algebraMap_quotient_bijective_of_isAlgClosed m)
  { toRingHom := e.symm.toRingHom.comp (Ideal.Quotient.mk m)
    commutes' := fun k => by
      change e.symm (Ideal.Quotient.mk m (algebraMap K A k)) = k
      rw [Ideal.Quotient.mk_algebraMap]
      exact e.symm_apply_apply k }

theorem pointOfMaximal_eq_zero_iff [IsAlgClosed K] {A : Type*} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] (a : A) :
    pointOfMaximal K m a = 0 ↔ a ∈ m := by
  change (RingEquiv.ofBijective (algebraMap K (A ⧸ m))
    (algebraMap_quotient_bijective_of_isAlgClosed m)).symm (Ideal.Quotient.mk m a) = 0 ↔ a ∈ m
  rw [map_eq_zero_iff _ (RingEquiv.injective _), Ideal.Quotient.eq_zero_iff_mem]

open AlgebraicCurves.Geometry.Curves.Proofs in
open GeometricallyIrreducible_of_irreducibleSpace_of_isAlgClosed.IsAlgClosed in
theorem isDomain_tensorProduct_of_isAlgClosed [IsAlgClosed K] (A B : Type u) [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A] [CommRing B] [Algebra K B] [IsDomain B] :
    IsDomain (A ⊗[K] B) :=
  BaseChangeIrreducible.isDomain_tensorProduct_of_finiteType (K := K) A B

theorem isIntegral_pullback_SpecMap_of_isAlgClosed [IsAlgClosed K] {A : CommRingCat.{u}}
    (φ : CommRingCat.of K ⟶ A) [IsIntegral (Spec A)] [LocallyOfFiniteType (Spec.map φ)]
    (K' : Type u) [Field K'] [Algebra K K'] :
    IsIntegral ↑(pullback (Spec.map φ) (Spec.map (CommRingCat.ofHom (algebraMap K K')))) := by
  algebraize [φ.hom]
  have hft : Algebra.FiniteType K A := by
    have := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ‹_›
    exact RingHom.finiteType_algebraMap.mp this
  have : IsDomain A := (affine_isIntegral_iff A).mp ‹_›
  have : IsDomain (A ⊗[K] K') := isDomain_tensorProduct_of_isAlgClosed A K'
  let e : pullback (Spec.map φ) (Spec.map (CommRingCat.ofHom (algebraMap K K'))) ≅
      Spec (.of (A ⊗[K] K')) :=
    pullbackSpecIso K A K'
  exact IsIntegral.of_isIso e.inv

end GeomIntegralOfIsAlgClosed

end geometricallyIntegral_of_isAlgClosed
end Proofs
end Curves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Curves AlgebraicCurves.Geometry.Curves.Proofs AlgebraicCurves.Geometry.Curves.Proofs.geometricallyIntegral_of_isAlgClosed
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open scoped TensorProduct
open GeomIntegralOfIsAlgClosed in
theorem AlgebraicGeometry.geometricallyIntegral_of_isAlgClosed
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [IsIntegral X] [LocallyOfFiniteType f] :
    GeometricallyIntegral f := by
  refine ⟨(geometrically_iff_of_commRing (P := fun Y : Scheme.{u} => IsIntegral Y)).mpr ?_⟩
  intro K' _ _ Y fst snd h
  let i : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  suffices hP : IsIntegral ↑(pullback f i) by
    have := hP
    exact IsIntegral.of_isIso h.isoPullback.inv
  let 𝒰 := X.affineCover
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰 f i
  have hint : ∀ j, Nonempty (𝒰.X j) → IsIntegral (𝒱.X j) := by
    intro j hj
    have hI : IsIntegral (𝒰.X j) := isIntegral_of_isOpenImmersion (𝒰.f j)
    change IsIntegral (Spec _) at hI
    have hlft : LocallyOfFiniteType (𝒰.f j ≫ f) := inferInstance
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (𝒰.f j ≫ f)
    have : LocallyOfFiniteType (Spec.map φ) := hφ ▸ hlft
    have : IsIntegral (pullback (Spec.map φ) i) :=
      isIntegral_pullback_SpecMap_of_isAlgClosed φ K'
    let e : pullback (Spec.map φ) i ≅ pullback (𝒰.f j ≫ f) i := pullback.congrHom hφ rfl
    exact IsIntegral.of_isIso (Y := pullback (𝒰.f j ≫ f) i) e.hom
  have hred : ∀ j, IsReduced (𝒱.X j) := by
    intro j
    rcases isEmpty_or_nonempty (𝒰.X j) with hj | hj
    · have : IsEmpty ↑(pullback (𝒰.f j ≫ f) i) := Function.isEmpty (pullback.fst (𝒰.f j ≫ f) i)
      exact @isReduced_of_isReduced_stalk (pullback (𝒰.f j ≫ f) i) fun x => isEmptyElim x
    · have := hint j hj
      infer_instance
  have : IsReduced ↑(pullback f i) := IsReduced.of_openCover _ 𝒱
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hj₀ : Nonempty (𝒰.X (𝒰.idx x₀)) := let ⟨y, _⟩ := 𝒰.covers x₀; ⟨y⟩
  have := hint _ hj₀
  have hrange : Set.range (𝒱.f (𝒰.idx x₀)) =
      pullback.fst f i ⁻¹' Set.range (𝒰.f (𝒰.idx x₀)) := by
    have hid : Set.range (𝟙 (Spec (.of K')) : Spec (.of K') ⟶ _) = Set.univ :=
      Set.range_eq_univ.mpr fun y => ⟨y, rfl⟩
    have := Scheme.Pullback.range_map (𝒰.f (𝒰.idx x₀) ≫ f) i f i (𝒰.f (𝒰.idx x₀)) (𝟙 _)
      (𝟙 _) (Category.comp_id _)
      (by rw [Category.comp_id, Category.id_comp])
    rw [hid, Set.preimage_univ, Set.inter_univ] at this
    exact this
  have hopen : IsOpenMap (pullback.fst f i) := (pullback.fst f i).isOpenMap
  have hdense : Dense (Set.range (𝒱.f (𝒰.idx x₀))) := by
    rw [hrange, dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := nonempty_preirreducible_inter (hopen W hW)
      (𝒰.f (𝒰.idx x₀)).isOpenEmbedding.isOpen_range (hWne.image _) (Set.range_nonempty _)
    exact ⟨w, hw, hw'⟩
  have hirr : IsIrreducible (Set.range (𝒱.f (𝒰.idx x₀))) := by
    have := (IrreducibleSpace.isIrreducible_univ (X := 𝒱.X (𝒰.idx x₀))).image _
      (𝒱.f (𝒰.idx x₀)).continuous.continuousOn
    rwa [Set.image_univ] at this
  have : IrreducibleSpace ↑(pullback f i) := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_eq]
    exact hirr.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end
end ProofImplementation

end Src_DotTwoIdentityNYLL03

section Src_DotTwoImageNYLL01

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

variable {B C X Y Z : Scheme.{u}}

def fibreRestrictAlong (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f) :
    SchemeHomOver (pullback.snd g c) (pullback.snd f c) :=
  ⟨pullback.lift (pullback.fst g c ≫ φ.1) (pullback.snd g c)
      (by rw [Category.assoc, φ.2, pullback.condition]),
    pullback.lift_snd _ _ _⟩
@[simp]
theorem fibreRestrictAlong_coe_comp_fst (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f) :
    (fibreRestrictAlong c f g φ).1 ≫ pullback.fst f c = pullback.fst g c ≫ φ.1 :=
  pullback.lift_fst _ _ _
@[simp]
theorem fibreRestrictAlong_coe_comp_fst_assoc (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f) {W : Scheme.{u}} (h : X ⟶ W) :
    (fibreRestrictAlong c f g φ).1 ≫ pullback.fst f c ≫ h = pullback.fst g c ≫ φ.1 ≫ h := by
  simpa only [Category.assoc] using eq_whisker (fibreRestrictAlong_coe_comp_fst c f g φ) h
@[simp]
theorem fibreRestrictAlong_coe_comp_snd (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f) :
    (fibreRestrictAlong c f g φ).1 ≫ pullback.snd f c = pullback.snd g c :=
  pullback.lift_snd _ _ _
@[simp]
theorem fibreRestrictAlong_coe_comp_snd_assoc (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f) {W : Scheme.{u}} (h : C ⟶ W) :
    (fibreRestrictAlong c f g φ).1 ≫ pullback.snd f c ≫ h = pullback.snd g c ≫ h := by
  simpa only [Category.assoc] using eq_whisker (fibreRestrictAlong_coe_comp_snd c f g φ) h

theorem fibreRestrictAlong_coe_eq_pullbackMap (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f)
    (eq₁ : g ≫ 𝟙 B = φ.1 ≫ f) (eq₂ : c ≫ 𝟙 B = 𝟙 C ≫ c) :
    (fibreRestrictAlong c f g φ).1 =
      pullback.map g c f c φ.1 (𝟙 C) (𝟙 B) eq₁ eq₂ := by
  apply pullback.hom_ext
  · simp only [fibreRestrictAlong, limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app,
    pullback.map, Category.comp_id]
  · simp only [fibreRestrictAlong, limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app,
    pullback.map, Category.comp_id]

theorem fibreRestrictAlong_schemeHomOverId (c : C ⟶ B) (f : X ⟶ B) :
    fibreRestrictAlong c f f (schemeHomOverId f) = schemeHomOverId (pullback.snd f c) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · simp only [fibreRestrictAlong, schemeHomOverId, Category.comp_id, pullback.lift_fst_snd,
    Category.id_comp]
  · simp only [fibreRestrictAlong, schemeHomOverId, Category.comp_id, pullback.lift_fst_snd,
    Category.id_comp]

theorem fibreRestrictAlong_schemeHomOverComp (c : C ⟶ B) (f : X ⟶ B)
    (g : Y ⟶ B) (e : Z ⟶ B) (ψ : SchemeHomOver e g) (φ : SchemeHomOver g f) :
    fibreRestrictAlong c f e (schemeHomOverComp ψ φ) =
      schemeHomOverComp (fibreRestrictAlong c g e ψ) (fibreRestrictAlong c f g φ) := by
  apply Subtype.ext
  apply pullback.hom_ext <;> simp only [fibreRestrictAlong, schemeHomOverComp,
    Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]

def specGenericFibreInclusion : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))
@[simp]
theorem specGenericFibreInclusion_eq :
    specGenericFibreInclusion R K = Spec.map (CommRingCat.ofHom (algebraMap R K)) :=
  rfl

variable {X Y Z : Scheme.{u}}

def genericFibreRestrict (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver g f) :
    SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)) :=
  ⟨pullback.lift (pullback.fst g (specGenericFibreInclusion R K) ≫ φ.1)
      (pullback.snd g (specGenericFibreInclusion R K))
      (by rw [Category.assoc, φ.2, pullback.condition]),
    pullback.lift_snd _ _ _⟩

theorem fibreRestrictAlong_specGenericFibreInclusion
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (φ : SchemeHomOver g f) :
    fibreRestrictAlong (specGenericFibreInclusion R K) f g φ =
      genericFibreRestrict R K f g φ :=
  rfl
@[simp]
theorem genericFibreRestrict_coe_comp_snd (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver g f) :
    (genericFibreRestrict R K f g φ).1 ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd g (specGenericFibreInclusion R K) :=
  (genericFibreRestrict R K f g φ).2
@[simp]
theorem genericFibreRestrict_coe_comp_fst (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver g f) :
    (genericFibreRestrict R K f g φ).1 ≫ pullback.fst f (specGenericFibreInclusion R K) =
      pullback.fst g (specGenericFibreInclusion R K) ≫ φ.1 :=
  pullback.lift_fst _ _ _

theorem genericFibreRestrict_schemeHomOverId (f : X ⟶ Spec (CommRingCat.of R)) :
    genericFibreRestrict R K f f (schemeHomOverId f) =
      schemeHomOverId (pullback.snd f (specGenericFibreInclusion R K)) :=
  fibreRestrictAlong_schemeHomOverId (specGenericFibreInclusion R K) f

theorem genericFibreRestrict_schemeHomOverComp
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (e : Z ⟶ Spec (CommRingCat.of R)) (ψ : SchemeHomOver e g) (φ : SchemeHomOver g f) :
    genericFibreRestrict R K f e (schemeHomOverComp ψ φ) =
      schemeHomOverComp (genericFibreRestrict R K g e ψ)
        (genericFibreRestrict R K f g φ) :=
  fibreRestrictAlong_schemeHomOverComp (specGenericFibreInclusion R K) f g e ψ φ

end NeronModelInfra

end

end Src_DotTwoImageNYLL01

section Src_DotTwoNYLL06

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.SmoothOfRelativeDimension_le_topologicalKrullDim

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace P2mSmoothDimGe

theorem height_eq_of_isMaximal_mvPolynomial (L : Type u) [Field L] (n : ℕ)
    (𝔭 : Ideal (MvPolynomial (Fin n) L)) [h𝔭 : 𝔭.IsMaximal] : 𝔭.height = n := by
  have hform := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType L 𝔭
  have hquot : ringKrullDim (MvPolynomial (Fin n) L ⧸ 𝔭) = 0 :=
    ringKrullDim_eq_zero_of_isField (Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔭 |>.mp h𝔭)
  have hP : ringKrullDim (MvPolynomial (Fin n) L) = n := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card,
      Fintype.card_fin, zero_add]
  rw [hquot, hP, add_zero] at hform
  exact_mod_cast hform

theorem le_ringKrullDim_of_isStandardSmoothOfRelativeDimension {L R : Type u} [CommRing L] (hL :
  IsField L)
    [CommRing R] [Nontrivial R] (φ : L →+* R) (n : ℕ) (hφ : φ.IsStandardSmoothOfRelativeDimension
      n) :
    (n : WithBot ℕ∞) ≤ ringKrullDim R := by
  let : Field L := hL.toField
  obtain ⟨g, -, hg⟩ := hφ.exists_etale_mvPolynomial
  algebraize [g]
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let 𝔭 : Ideal (MvPolynomial (Fin n) L) := 𝔪.comap g
  have : 𝔭.IsMaximal := by
    let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have : Algebra.FiniteType (MvPolynomial (Fin n) L) (R ⧸ 𝔪) :=
      Algebra.FiniteType.trans (S := R) inferInstance inferInstance
    have : Module.Finite (MvPolynomial (Fin n) L) (R ⧸ 𝔪) :=
      finite_of_finite_type_of_isJacobsonRing (MvPolynomial (Fin n) L) (R ⧸ 𝔪)
    have : Algebra.IsIntegral (MvPolynomial (Fin n) L) (R ⧸ 𝔪) := inferInstance
    have hbot : (⊥ : Ideal (R ⧸ 𝔪)).IsMaximal := Ideal.bot_isMaximal
    have hcomap : ((⊥ : Ideal (R ⧸ 𝔪)).comap (algebraMap (MvPolynomial (Fin n) L) (R ⧸
      𝔪))).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
        (algebraMap (MvPolynomial (Fin n) L) (R ⧸ 𝔪))
        Algebra.IsIntegral.isIntegral ⊥
    have heq : (⊥ : Ideal (R ⧸ 𝔪)).comap (algebraMap (MvPolynomial (Fin n) L) (R ⧸ 𝔪)) = 𝔭 := by
      rw [show algebraMap (MvPolynomial (Fin n) L) (R ⧸ 𝔪) = (Ideal.Quotient.mk 𝔪).comp g from rfl,
        ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    rwa [heq] at hcomap
  have hht : 𝔭.height = n := height_eq_of_isMaximal_mvPolynomial L n 𝔭
  have hle : (n : ℕ∞) ≤ Order.height (⟨𝔭, inferInstance⟩ : PrimeSpectrum (MvPolynomial (Fin n) L))
    := by
    rw [← PrimeSpectrum.height_eq_orderHeight, hht]
  obtain ⟨l, hlast, hlen⟩ := Order.exists_series_of_le_height _ hle
  have : 𝔪.LiesOver l.last.asIdeal := ⟨by rw [hlast]; rfl⟩
  obtain ⟨l', hl'len, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l 𝔪
  calc (n : WithBot ℕ∞) = (l'.length : WithBot ℕ∞) := by rw [hl'len, hlen]
    _ ≤ ringKrullDim R := Order.LTSeries.length_le_krullDim l'

theorem le_topologicalKrullDim {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) [SmoothOfRelativeDimension n f] [Nonempty X] :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  have hU' : U = ⊤ := by
    have : Subsingleton (Spec (CommRingCat.of K)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    ext y
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    have hx : f.base x ∈ U := e hxV
    rwa [Subsingleton.elim y (f.base x)]
  subst hU'
  have hK : IsField Γ(Spec (CommRingCat.of K), ⊤) :=
    MulEquiv.isField (Field.toIsField K)
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv
  have hne : Nonempty (PrimeSpectrum Γ(X, V)) := ⟨(hV.isoSpec.hom.base ⟨x, hxV⟩ : PrimeSpectrum
    Γ(X, V))⟩
  have : Nontrivial Γ(X, V) := PrimeSpectrum.nonempty_iff_nontrivial.mp hne
  have hring : (n : WithBot ℕ∞) ≤ ringKrullDim Γ(X, V) :=
    le_ringKrullDim_of_isStandardSmoothOfRelativeDimension hK _ n hf
  have hSpec : (n : WithBot ℕ∞) ≤ topologicalKrullDim (Spec Γ(X, V)) := by
    change (n : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum Γ(X, V))
    rwa [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph] at hSpec
  exact hSpec.trans (topologicalKrullDim_subspace_le X (V : Set X))

end P2mSmoothDimGe

end SmoothOfRelativeDimension_le_topologicalKrullDim
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.SmoothOfRelativeDimension_le_topologicalKrullDim
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
theorem AlgebraicGeometry.SmoothOfRelativeDimension.le_topologicalKrullDim
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [SmoothOfRelativeDimension n f] [Nonempty X] :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim X :=
  P2mSmoothDimGe.le_topologicalKrullDim f n
end
end ProofImplementation

end Src_DotTwoNYLL06

section Src_DotTwoNYLLUFD05

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_depth_le_ringKrullDim
open Module

open IsLocalRing RingTheory

namespace Module

variable (R M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

open scoped Pointwise in
private lemma depth_le_krullDim_support' [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ Order.krullDim (Module.support R M) := by
  have : Nonempty (Module.support R M) := by
    rwa [Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty,
      ne_eq, support_eq_empty_iff, not_subsingleton_iff_nontrivial]
  cases h : Order.krullDim (Module.support R M) with
  | bot => simpa using Order.krullDim_nonneg.trans_eq h
  | coe n =>
  cases n with
  | top => exact WithBot.coe_le_coe.mpr le_top
  | coe n =>
  clear this
  simp only [WithBot.coe_le_coe, ge_iff_le]
  induction n using Nat.strong_induction_on generalizing M with
  | ind n IH =>
    rw [Module.depth, sSup_le_iff]
    rintro _ ⟨l, hl, hl', rfl⟩
    apply WithTop.coe_le_coe.mpr ?_
    cases l with
    | nil => exact Nat.zero_le n
    | cons x l =>
    simp only [Sequence.isWeaklyRegular_cons_iff] at hl
    have : Nontrivial (QuotSMulTop x M) := by
      apply Submodule.Quotient.nontrivial_iff.2
      rw [← Submodule.ideal_span_singleton_smul, ne_comm]
      apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      refine le_trans ?_ (maximalIdeal_le_jacobson _)
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hl' _ List.mem_cons_self
    rw [Module.support_eq_zeroLocus, ← ringKrullDim_quotient] at h
    let f : (R ⧸ annihilator R M) ⧸ Ideal.span {(Ideal.Quotient.mk (annihilator R M)) x} →+*
        R ⧸ annihilator R (QuotSMulTop x M) :=
      Ideal.Quotient.lift _ (Ideal.quotientMap _ (.id R)
        (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)))
        (show Ideal.span _ ≤ RingHom.ker _ by
          rw [Ideal.span_le, Set.singleton_subset_iff]
          simp only [SetLike.mem_coe, RingHom.mem_ker]
          refine (Ideal.quotientMap_mk
            (J := annihilator R M) (I := annihilator R (QuotSMulTop x M))
            (f := RingHom.id R)
            (H := LinearMap.annihilator_le_of_surjective
              (Submodule.mkQ (x • (⊤ : Submodule R M)))
              (Submodule.mkQ_surjective _)) (x := x)).trans ?_
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          rw [Module.mem_annihilator]
          intro m
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact ⟨m, trivial, rfl⟩)
    have hf : Function.Surjective f := by
      apply Ideal.Quotient.lift_surjective_of_surjective
      apply Ideal.Quotient.lift_surjective_of_surjective
      exact Ideal.Quotient.mk_surjective
    have := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (R := R ⧸ annihilator R M)
        (r := Ideal.Quotient.mk _ x) (by
      rw [← nonZeroDivisorsLeft_eq_nonZeroDivisors]
      intro z hz
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [← map_mul, Ideal.Quotient.eq_zero_iff_mem,
        Module.mem_annihilator] at hz ⊢
      intro m
      apply hl.1
      simpa [smul_comm x, mul_smul] using hz m)
    rw [h] at this
    replace this := (add_le_add (ringKrullDim_le_of_surjective f hf) le_rfl).trans this
    cases h2 : ringKrullDim (R ⧸ annihilator R (QuotSMulTop x M)) with
    | bot =>
      have : Nontrivial (R ⧸ annihilator R (QuotSMulTop x M)) := by
        rw [Ideal.Quotient.nontrivial_iff, ← Submodule.annihilator_top, ne_eq,
          Submodule.annihilator_eq_top_iff]
        exact top_ne_bot
      have := ringKrullDim_nonneg_of_nontrivial.trans_eq h2
      exact (WithBot.not_coe_le_bot (0 : ℕ∞) this).elim
    | coe m =>
    cases m with
    | top =>
      have : (⊤ : ℕ∞) ≤ (n : ℕ) := by
        apply WithBot.coe_le_coe.mp
        simp only [h2] at this
        exact this
      cases (ENat.natCast_lt_top n).not_ge this
    | coe m =>
    rw [h2] at this
    replace this : m + 1 ≤ n := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp this)
    replace IH := IH m (Nat.lt_of_succ_le this) (QuotSMulTop x M)
      (by rwa [Module.support_eq_zeroLocus, ← ringKrullDim_quotient])
    have hlen : (l.length : ℕ∞) ≤ (m : ℕ∞) := by
      have hld : l.length ≤ Module.depth R (QuotSMulTop x M) :=
        le_sSup ⟨l, hl.2, fun r hr => hl' r (List.mem_cons_of_mem _ hr), rfl⟩
      exact hld.trans IH
    replace hlen := WithTop.coe_le_coe.mp hlen
    simp only [List.length_cons, ge_iff_le]
    omega

private lemma depth_le_dim_annihilator' [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ ringKrullDim (R ⧸ Module.annihilator R M) := by
  rw [ringKrullDim_quotient, ← Module.support_eq_zeroLocus]
  exact depth_le_krullDim_support' R M

end Module

end Module_depth_le_ringKrullDim
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Module_depth_le_ringKrullDim
open IsLocalRing RingTheory
theorem Module.depth_le_ringKrullDim {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ ringKrullDim R :=
  (Module.depth_le_dim_annihilator' R M).trans (ringKrullDim_quotient_le _)
end
end ProofImplementation

end Src_DotTwoNYLLUFD05

section Src_DotTwoNeronPort027

universe u

theorem kmf2_fiber_isLocalization_primeCompl_congr {A : Type*} [CommRing A]
    {I J : Ideal A} [I.IsPrime] [J.IsPrime] (h : I = J)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization I.primeCompl S] :
    IsLocalization J.primeCompl S := by
  subst h
  exact ‹IsLocalization I.primeCompl S›

theorem kmf2_fiber_input_of_standardSmooth_case
    (hss : ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B],
        Algebra.IsStandardSmooth k B → ∀ (q : Ideal B) [q.IsPrime],
          IsRegularLocalRing (Localization.AtPrime q)) :
    SmoothFieldFiberRegularStalksInput.{u} := by
  intro k A _ _ _ hsm p hp
  have : Algebra.Smooth k A := hsm
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k p
  have hdisj : Disjoint (Submonoid.powers f : Set A) (p : Set A) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  have hq : (p.map (algebraMap A (Localization.Away f))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f)
      (Localization.Away f) p hp hdisj
  have hcomap : (p.map (algebraMap A (Localization.Away f))).comap
      (algebraMap A (Localization.Away f)) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f)
      (Localization.Away f) hp hdisj
  have : IsRegularLocalRing
      (Localization.AtPrime (p.map (algebraMap A (Localization.Away f)))) :=
    hss k (Localization.Away f) hstd (p.map (algebraMap A (Localization.Away f)))
  have : IsLocalization p.primeCompl
      (Localization.AtPrime (p.map (algebraMap A (Localization.Away f)))) :=
    kmf2_fiber_isLocalization_primeCompl_congr hcomap _
  exact IsRegularLocalRing.of_ringEquiv
    ((IsLocalization.algEquiv p.primeCompl
      (Localization.AtPrime p)
      (Localization.AtPrime (p.map (algebraMap A (Localization.Away f))))).symm.toRingEquiv)

theorem kmf2_fiber_standardSmooth_case_of_input
    (hinput : SmoothFieldFiberRegularStalksInput.{u})
    (k B : Type u) [Field k] [CommRing B] [Algebra k B]
    (hstd : Algebra.IsStandardSmooth k B) (q : Ideal B) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have := hstd
  exact hinput k B inferInstance q

theorem kmf2_fiber_input_iff_standardSmooth_case :
    SmoothFieldFiberRegularStalksInput.{u} ↔
      ∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B],
        Algebra.IsStandardSmooth k B → ∀ (q : Ideal B) [q.IsPrime],
          IsRegularLocalRing (Localization.AtPrime q) :=
  ⟨fun h k B _ _ _ hstd q _ => kmf2_fiber_standardSmooth_case_of_input h k B hstd q,
   kmf2_fiber_input_of_standardSmooth_case⟩

theorem kmf2_fiber_isRegularLocalRing_localization_atPrime_of_isPrincipalIdealRing
    (A : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsDedekindDomain A := inferInstance
  have : IsRegularRing A := inferInstance
  exact IsRegularRing.isRegularLocalRing_localization p

theorem kmf2_fiber_isRegularRing_polynomial (k : Type*) [Field k] :
    IsRegularRing (Polynomial k) := by
  have : IsDedekindDomain (Polynomial k) := inferInstance
  infer_instance

theorem kmf2_fiber_isRegularLocalRing_localization_atPrime_polynomial
    (k : Type*) [Field k] (p : Ideal (Polynomial k)) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) :=
  kmf2_fiber_isRegularLocalRing_localization_atPrime_of_isPrincipalIdealRing
    (Polynomial k) p

theorem kmf2_fiber_sat_smooth_polynomial (k : Type*) [Field k] :
    Algebra.Smooth k (Polynomial k) :=
  { formallySmooth := inferInstance, finitePresentation := inferInstance }

theorem kmf2_fiber_gate_input_clause_polynomial (k : Type*) [Field k] :
    Algebra.Smooth k (Polynomial k) ∧
      ∀ (p : Ideal (Polynomial k)) [p.IsPrime],
        IsRegularLocalRing (Localization.AtPrime p) := by
  refine ⟨kmf2_fiber_sat_smooth_polynomial k, ?_⟩
  intro p hp
  exact kmf2_fiber_isRegularLocalRing_localization_atPrime_polynomial k p

theorem kmf2_fiber_isRegularLocalRing_localization_atPrime_of_isReduced_of_mem_minimalPrimes
    (A : Type*) [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsNoetherianRing (Localization.AtPrime p) := inferInstance
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) :=
    Ring.KrullDimLE.of_isLocalization p hp (Localization.AtPrime p)
  have : IsArtinianRing (Localization.AtPrime p) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have : IsReduced (Localization.AtPrime p) := inferInstance
  exact SmoothFieldFiberRegularStalks.isRegularLocalRing_of_isField _
    (IsArtinianRing.isField_of_isReduced_of_isLocalRing (Localization.AtPrime p))

theorem kmf2_fiber_falsif_not_standardSmooth_case_dropping_standardSmooth :
    ¬ (∀ (k B : Type) [Field k] [CommRing B] [Algebra k B] (q : Ideal B) [q.IsPrime],
        IsRegularLocalRing (Localization.AtPrime q)) :=
  SmoothFieldFiberRegularStalks.not_forall_regular_stalks_without_smooth

theorem kmf2_fiber_not_isStandardSmooth_dualNumber_of_standardSmooth_case
    (hss : ∀ (k B : Type) [Field k] [CommRing B] [Algebra k B],
        Algebra.IsStandardSmooth k B → ∀ (q : Ideal B) [q.IsPrime],
          IsRegularLocalRing (Localization.AtPrime q)) :
    ¬ Algebra.IsStandardSmooth ℚ (DualNumber ℚ) := fun h =>
  SmoothFieldFiberRegularStalks.not_isRegularLocalRing_localization_atPrime_dualNumber ℚ
    (hss ℚ (DualNumber ℚ) h (IsLocalRing.maximalIdeal (DualNumber ℚ)))

end Src_DotTwoNeronPort027

section Src_DotTwoNeronPort058

universe u v' u'

open CategoryTheory Limits Opposite

noncomputable section

namespace PresheafOfModules

namespace InternalHom

namespace IsSheafAux

variable {C : Type u'} [Category.{v'} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (F N : PresheafOfModules.{u} (R ⋙ forget₂ _ _))

noncomputable def toPresheafHom (X : Cᵒᵖ) (φ : naturalFamilies F N X) :
    (presheafHom F.presheaf N.presheaf).obj X where
  app Y := AddCommGrpCat.ofHom (φ.1 Y.unop.hom.op).toAddMonoidHom
  naturality {Y Y'} k := by
    ext x
    change φ.1 Y'.unop.hom.op (F.map k.unop.left.op x) = N.map k.unop.left.op (φ.1 Y.unop.hom.op x)
    rw [φ.2 Y.unop.hom.op k.unop.left.op x]
    exact congr_app φ (by rw [← op_comp, Over.w]) _

variable {F N} in

abbrev appAt {X : Cᵒᵖ} (s : (presheafHom F.presheaf N.presheaf).obj X) (Y : (Over X.unop)ᵒᵖ)
    (x : F.obj (Opposite.op Y.unop.left)) : N.obj (Opposite.op Y.unop.left) :=
  s.app Y x

lemma appAt_toPresheafHom (X : Cᵒᵖ) (φ : naturalFamilies F N X) (Y : (Over X.unop)ᵒᵖ)
    (x : F.obj (Opposite.op Y.unop.left)) :
    appAt (toPresheafHom F N X φ) Y x = φ.1 Y.unop.hom.op x := rfl

noncomputable def linearSub : Subfunctor (presheafHom F.presheaf N.presheaf) where
  obj X := { s | ∀ (Y : (Over X.unop)ᵒᵖ) (r : R.obj (Opposite.op Y.unop.left))
    (x : F.obj (Opposite.op Y.unop.left)), appAt s Y (r • x) = r • appAt s Y x }
  map h _ hs Y r x := hs (Opposite.op ((Over.map h.unop).obj Y.unop)) r x

noncomputable def ofPresheafHom (X : Cᵒᵖ) (s : (linearSub F N).obj X) : naturalFamilies F N X :=
  ⟨fun Y f =>
    { toFun := fun x => appAt s.1 (Opposite.op (Over.mk f.unop)) x
      map_add' := fun x x' => (s.1.app _).hom.map_add _ _
      map_smul' := fun r x => s.2 (Opposite.op (Over.mk f.unop)) r x }, by
    intro Y Z f g x
    change N.map g (appAt s.1 (Opposite.op (Over.mk f.unop)) x) =
      appAt s.1 (Opposite.op (Over.mk (g.unop ≫ f.unop))) (F.map g x)
    have := s.1.naturality (Over.homMk g.unop rfl : Over.mk (g.unop ≫ f.unop) ⟶ Over.mk f.unop).op
    exact (ConcreteCategory.congr_hom this x).symm⟩

lemma ofPresheafHom_app (X : Cᵒᵖ) (s : (linearSub F N).obj X) {Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : F.obj Y) :
    (ofPresheafHom F N X s).1 f x = appAt s.1 (Opposite.op (Over.mk f.unop)) x := rfl

noncomputable def equivLinearSub (X : Cᵒᵖ) : naturalFamilies F N X ≃ (linearSub F N).obj X where
  toFun φ := ⟨toPresheafHom F N X φ, fun Y r x => (φ.1 Y.unop.hom.op).map_smul r x⟩
  invFun s := ofPresheafHom F N X s
  left_inv φ := by
    apply naturalFamilies_ext; intro Y f x; rfl
  right_inv s := by rfl

noncomputable def isoLinearSub :
    InternalHom.presheaf F N ⋙ forget AddCommGrpCat ≅ (linearSub F N).toFunctor :=
  NatIso.ofComponents (fun X => (equivLinearSub F N X).toIso) (by intros; rfl)

variable {F N}

lemma linearSub_local {J : GrothendieckTopology C}
    (hNsep : Presieve.IsSeparated J (N.presheaf ⋙ forget AddCommGrpCat))
    (X : Cᵒᵖ) (s : (presheafHom F.presheaf N.presheaf).obj X)
    (hs : (linearSub F N).sieveOfSection s ∈ J X.unop) : s ∈ (linearSub F N).obj X := by
  intro Y r x
  obtain ⟨Y⟩ := Y
  apply (hNsep _ (J.pullback_stable Y.hom hs)).ext
  intro W k hk
  have nat : ∀ x' : F.obj (Opposite.op Y.left),
      appAt s (Opposite.op (Over.mk (k ≫ Y.hom))) (F.map k.op x') =
        N.map k.op (appAt s (Opposite.op Y) x') := fun x' =>
    ConcreteCategory.congr_hom (s.naturality (Over.homMk k rfl : Over.mk (k ≫ Y.hom) ⟶ Y).op) x'
  have hlin : ∀ (ρ : R.obj (Opposite.op W)) (z : F.obj (Opposite.op W)),
      appAt s (Opposite.op (Over.mk (k ≫ Y.hom))) (ρ • z) =
        ρ • appAt s (Opposite.op (Over.mk (k ≫ Y.hom))) z := fun ρ z => by
    have h := hk (Opposite.op (Over.mk (𝟙 W))) ρ z
    have e := presheafHom_map_app_op_mk_id (F := F.presheaf) (G := N.presheaf) (k ≫ Y.hom) s
    dsimp only [appAt] at h ⊢
    erw [e] at h
    exact h
  change N.map k.op (appAt s (Opposite.op Y) (r • x)) = N.map k.op (r • appAt s (Opposite.op Y) x)
  rw [← nat, N.map_smul, ← nat, F.map_smul]
  exact hlin _ _

end IsSheafAux

end InternalHom

end PresheafOfModules

end

theorem PresheafOfModules.isSheaf_ihomObj {C : Type u} [Category.{u} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (F N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    {J : GrothendieckTopology C} (hN : Presheaf.IsSheaf J N.presheaf) :
    Presheaf.IsSheaf J (PresheafOfModules.ihomObj F N).presheaf := by
  change Presheaf.IsSheaf J (PresheafOfModules.InternalHom.presheaf F N)
  rw [Presheaf.isSheaf_iff_isSheaf_comp J _ (forget AddCommGrpCat), isSheaf_iff_isSheaf_of_type]
  refine Presieve.isSheaf_iso J (PresheafOfModules.InternalHom.IsSheafAux.isoLinearSub F N).symm ?_
  have hH : Presieve.IsSheaf J (presheafHom F.presheaf N.presheaf) :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (hN.hom F.presheaf)
  have hNsep : Presieve.IsSeparated J (N.presheaf ⋙ forget AddCommGrpCat) :=
    ((isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_comp J N.presheaf (forget AddCommGrpCat)).1 hN)).isSeparated
  rw [(PresheafOfModules.InternalHom.IsSheafAux.linearSub F N).isSheaf_iff hH]
  intro X s hs
  exact PresheafOfModules.InternalHom.IsSheafAux.linearSub_local hNsep X s hs

end Src_DotTwoNeronPort058

section Src_DotTwoNeronPort111

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace HenselianLocalRing_exists_algHom_lift_of_isSmoothAt

universe u v

open IsLocalRing TensorProduct

namespace HenselSmoothLift

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

theorem exists_lift_of_isStandardEtale_mvPolynomial
    {n : ℕ} (A : Type v) [CommRing A] [Algebra R A]
    [Algebra (MvPolynomial (Fin n) R) A] [IsScalarTower R (MvPolynomial (Fin n) R) A]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) R) A]
    (φ : A →ₐ[R] ResidueField R) :
    ∃ ψ : A →ₐ[R] R, ∀ a, algebraMap R (ResidueField R) (ψ a) = φ a := by
  let θ : MvPolynomial (Fin n) R →ₐ[R] ResidueField R :=
    φ.comp (IsScalarTower.toAlgHom R (MvPolynomial (Fin n) R) A)
  choose c hc using fun i : Fin n => residue_surjective (R := R) (θ (MvPolynomial.X i))
  let θ' : MvPolynomial (Fin n) R →ₐ[R] R := MvPolynomial.aeval c
  have hθ : ∀ r, algebraMap R (ResidueField R) (θ' r) = θ r := by
    intro r
    have h : (Algebra.ofId R (ResidueField R)).comp θ' = θ := by
      apply MvPolynomial.algHom_ext
      intro i
      change algebraMap R (ResidueField R) (MvPolynomial.aeval c (MvPolynomial.X i)) =
        θ (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X]
      exact hc i
    simpa using congrArg (fun g => g r) h
  let iR : Algebra (MvPolynomial (Fin n) R) R := θ'.toRingHom.toAlgebra
  let iK : Algebra (MvPolynomial (Fin n) R) (ResidueField R) :=
    ((algebraMap R (ResidueField R)).comp θ'.toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) R) R (ResidueField R) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φ' : A →ₐ[MvPolynomial (Fin n) R] ResidueField R :=
    { φ.toRingHom with
      commutes' := fun r => by
        change φ (algebraMap (MvPolynomial (Fin n) R) A r) =
          algebraMap R (ResidueField R) (θ' r)
        exact (hθ r).symm }
  let T := R ⊗[MvPolynomial (Fin n) R] A
  let φT : T →ₐ[R] ResidueField R :=
    Algebra.TensorProduct.lift (Algebra.ofId R (ResidueField R)) φ' (fun _ _ => Commute.all _ _)
  have : Algebra.Etale R T := inferInstance
  obtain ⟨ψT, hψT⟩ := HenselianLocalRing.exists_algHom_lift_of_etale T φT
  let χ : A →+* R :=
    ψT.toRingHom.comp
      (Algebra.TensorProduct.includeRight :
        A →ₐ[MvPolynomial (Fin n) R] T).toRingHom
  have hχ : ∀ a, χ a = ψT ((1 : R) ⊗ₜ[MvPolynomial (Fin n) R] a) := fun a => rfl
  have h1 : ∀ r : R, ((1 : R) ⊗ₜ[MvPolynomial (Fin n) R] algebraMap R A r : T) =
      algebraMap R T r := by
    intro r
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R) A r,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    congr 1
    change θ' (algebraMap R (MvPolynomial (Fin n) R) r) • (1 : R) = r
    rw [θ'.commutes, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, mul_one]
  let ψ : A →ₐ[R] R :=
    { χ with
      commutes' := fun r => by
        change χ (algebraMap R A r) = r
        rw [hχ, h1, ψT.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
  refine ⟨ψ, fun a => ?_⟩
  change algebraMap R (ResidueField R) (χ a) = φ a
  rw [hχ, hψT]
  change Algebra.TensorProduct.lift _ _ _ ((1 : R) ⊗ₜ[MvPolynomial (Fin n) R] a) = φ a
  rw [Algebra.TensorProduct.lift_tmul]
  change algebraMap R (ResidueField R) 1 * φ a = φ a
  rw [map_one, one_mul]

theorem exists_lift_of_isSmoothAt
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (φ : S →ₐ[R] ResidueField R)
    [(RingHom.ker φ).IsPrime] [Algebra.IsSmoothAt R (RingHom.ker φ)] :
    ∃ ψ : S →ₐ[R] R, ∀ s, algebraMap R (ResidueField R) (ψ s) = φ s := by
  obtain ⟨f, hf, n, iA, iT, iE⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := RingHom.ker φ)
  have hu : ∀ y : Submonoid.powers f, IsUnit (φ y) := by
    rintro ⟨y, k, rfl⟩
    rw [map_pow]
    refine IsUnit.pow _ (Ne.isUnit ?_)
    simpa [RingHom.mem_ker] using hf
  let φf : Localization.Away f →ₐ[R] ResidueField R :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) hu
  have hφf : ∀ s, φf (algebraMap S (Localization.Away f) s) = φ s := fun s => by
    exact IsLocalization.lift_eq hu s
  obtain ⟨ψf, hψf⟩ :=
    @exists_lift_of_isStandardEtale_mvPolynomial R _ _ n (Localization.Away f) _ _ iA iT iE φf
  refine ⟨ψf.comp (IsScalarTower.toAlgHom R S (Localization.Away f)), fun s => ?_⟩
  rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hψf, hφf]

theorem exists_lift_of_smooth
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (φ : S →ₐ[R] ResidueField R) :
    ∃ ψ : S →ₐ[R] R, ∀ s, algebraMap R (ResidueField R) (ψ s) = φ s := by
  have := RingHom.ker_isPrime φ
  exact exists_lift_of_isSmoothAt S φ

end HenselSmoothLift

end HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
universe u v
open IsLocalRing TensorProduct
theorem HenselianLocalRing.exists_algHom_lift_of_isSmoothAt
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (φ : S →ₐ[R] IsLocalRing.ResidueField R)
    [(RingHom.ker φ).IsPrime] [Algebra.IsSmoothAt R (RingHom.ker φ)] :
    ∃ ψ : S →ₐ[R] R, ∀ s : S, algebraMap R (IsLocalRing.ResidueField R) (ψ s) = φ s :=
  HenselSmoothLift.exists_lift_of_isSmoothAt S φ
end
end ProofImplementation

end Src_DotTwoNeronPort111

section Src_DotTwoNeronPort142

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace Descent
namespace Proofs
namespace DescentAction_effective_of_isPullback_of_flat_surjective

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end DescentAction_effective_of_isPullback_of_flat_surjective
end Proofs
end Descent
end Geometry
end AlgebraicCurves
end ProofImplementation

section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Descent
open AlgebraicCurves.Geometry.Descent.Proofs
open AlgebraicCurves.Geometry.Descent.Proofs.DescentAction_effective_of_isPullback_of_flat_surjective
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
theorem AlgebraicGeometry.DescentAction.effective_of_isPullback_of_flat_surjective
    {S S' : Scheme.{u}} (s : S' ⟶ S) {X' : Scheme.{u}} {x' : X' ⟶ S'} (A : DescentAction s x')
    {Y : Scheme.{u}} (p : X' ⟶ Y) [Flat p] [Surjective p] [QuasiCompact p]
    (w : pullback.fst (x' ≫ s) s ≫ p = A.act ≫ p)
    (hR : IsPullback (pullback.fst (x' ≫ s) s) A.act p p)
    (f : Y ⟶ S) (hpf : p ≫ f = x' ≫ s) :
    ∃ (e : pullback f s ≅ X') (he : e.hom ≫ x' = pullback.snd f s),
      e.inv = pullback.lift p x' hpf ∧
      pullback.map (pullback.snd f s ≫ s) s (x' ≫ s) s e.hom (𝟙 S') (𝟙 S)
          (by rw [Category.comp_id, ← Category.assoc, he])
          (by rw [Category.comp_id, Category.id_comp]) ≫ A.act =
        (DescentAction.canonical s f).act ≫ e.hom := by
  set u : X' ⟶ pullback f s := pullback.lift p x' hpf
  have hu₁ : u ≫ pullback.fst f s = p := pullback.lift_fst _ _ _
  have hu₂ : u ≫ pullback.snd f s = x' := pullback.lift_snd _ _ _
  let c : pullback (x' ≫ s) s ⟶ pullback f s :=
    pullback.lift (pullback.fst (x' ≫ s) s ≫ p) (pullback.snd (x' ≫ s) s)
      (by rw [Category.assoc, hpf]; exact pullback.condition)
  have hc₁ : c ≫ pullback.fst f s = pullback.fst (x' ≫ s) s ≫ p := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd f s = pullback.snd (x' ≫ s) s := pullback.lift_snd _ _ _
  have big : IsPullback (pullback.fst (x' ≫ s) s) (c ≫ pullback.snd f s) (p ≫ f) s := by
    rw [hc₂, hpf]
    exact IsPullback.of_hasPullback (x' ≫ s) s
  have sq₁ : IsPullback (pullback.fst (x' ≫ s) s) c p (pullback.fst f s) :=
    big.of_bot hc₁.symm (IsPullback.of_hasPullback f s)
  have hQc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) c :=
    ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) sq₁ inferInstance,
      MorphismProperty.of_isPullback (P := @Flat) sq₁ inferInstance⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) sq₁ inferInstance⟩
  have key : ∀ {T : Scheme.{u}} (a : T ⟶ pullback (x' ≫ s) s) (b : T ⟶ X'),
      a ≫ c = b ≫ u → a ≫ A.act = b := by
    intro T a b h
    have h₁ : (a ≫ pullback.fst (x' ≫ s) s) ≫ p = b ≫ p := by
      rw [Category.assoc, ← hc₁, ← Category.assoc, h, Category.assoc, hu₁]
    have h₂ : a ≫ pullback.snd (x' ≫ s) s = b ≫ x' := by
      rw [← hc₂, ← Category.assoc, h, Category.assoc, hu₂]
    have hφ : hR.lift (a ≫ pullback.fst (x' ≫ s) s) b h₁ = a := by
      apply pullback.hom_ext
      · rw [hR.lift_fst]
      · rw [h₂, ← A.act_comp, ← Category.assoc, hR.lift_snd]
    rw [← hφ, hR.lift_snd]
  have comm : 𝟙 (pullback (x' ≫ s) s) ≫ c = A.act ≫ u := by
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [hc₁, Category.assoc, hu₁, w]
    · rw [hc₂, Category.assoc, hu₂, A.act_comp]
  have sq₂ : IsPullback (𝟙 (pullback (x' ≫ s) s)) A.act c u :=
    IsPullback.of_iso_pullback ⟨comm⟩
      { hom := pullback.lift (𝟙 _) A.act comm
        inv := pullback.fst c u
        hom_inv_id := pullback.lift_fst _ _ _
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
            exact key _ _ pullback.condition }
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hiso : (MorphismProperty.isomorphisms Scheme.{u}) u :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq₂ hQc
      ((MorphismProperty.isomorphisms.iff _).mpr inferInstance)
  have : IsIso u := (MorphismProperty.isomorphisms.iff _).mp hiso
  have hinv₁ : inv u ≫ p = pullback.fst f s := by rw [IsIso.inv_comp_eq, hu₁]
  have hinv₂ : inv u ≫ x' = pullback.snd f s := by rw [IsIso.inv_comp_eq, hu₂]
  have compat : ∀ m : pullback (pullback.snd f s ≫ s) s ⟶ pullback (x' ≫ s) s,
      m ≫ pullback.fst (x' ≫ s) s = pullback.fst _ _ ≫ inv u → m ≫ pullback.snd (x' ≫ s) s =
        pullback.snd _ _ →
      m ≫ A.act = DescentAction.flipMap s f ≫ inv u := by
    intro m hm₁ hm₂
    rw [IsIso.eq_comp_inv, Category.assoc]
    apply pullback.hom_ext
    · simp only [Category.assoc, hu₁]
      have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hm₁; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [← w, hra1, hinv₁, DescentAction.flipMap_fst]
    · simp only [Category.assoc, hu₂]
      rw [A.act_comp, hm₂, DescentAction.flipMap_snd]
  have he : (asIso u).symm.hom ≫ x' = pullback.snd f s := hinv₂
  refine ⟨(asIso u).symm, he, rfl, ?_⟩
  exact compat _ (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

end

end Src_DotTwoNeronPort142

section Src_DotTwoNeronPort177

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_Hom_isAffineOpen_preimage_and_isPushout_of_isPullback

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry

universe u v

export AlgebraicGeometry (isPushout_appTop_of_isPullback Scheme.Hom IsAffine
  isPullback_morphismRestrict Spec Spec.map Scheme Scheme.Hom.appTop Scheme.Opens.topIso_hom
  Scheme.Hom.comp_appTop IsAffineOpen Scheme.Opens Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE
  Scheme.Hom.resLE_eq_morphismRestrict Scheme.Hom.resLE_app_top Scheme.ΓSpecIso_naturality
  IsAffineHom Scheme.Opens.ι_appTop Scheme.ΓSpecIso)
namespace AlgebraicGeometry



namespace Scheme
export Scheme (Hom Γ topIso_hom topIso Hom.appTop Opens.topIso_hom
  Hom.comp_appTop Opens Hom.appLE_map Hom.app_eq_appLE Hom.resLE_eq_morphismRestrict
  Hom.resLE_app_top ΓSpecIso_naturality Opens.ι_appTop ΓSpecIso)
namespace Hom
export Scheme.Hom (appLE sectionsAlgebra)
end Scheme.Hom

open scoped Scheme in
open scoped Scheme.Hom in
theorem Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback_aux
    {A : Type u} [CommRing A] {Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (U : Y.Opens) :
    (U.ι ≫ gY).appTop ≫ U.topIso.hom = gY.appLE ⊤ U le_top := by
  have hmap : U.ι.appTop ≫ U.topIso.hom =
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    change Y.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op ≫
      Y.presheaf.map (eqToHom U.ι_image_top.symm).op =
        Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    rw [← Functor.map_comp]
    congr 1
  exact (congrArg
    (fun m : Γ(Spec (CommRingCat.of A), ⊤) ⟶ Γ(↑U, ⊤) => m ≫ U.topIso.hom)
    (Scheme.Hom.comp_appTop U.ι gY)).trans
      ((Category.assoc gY.appTop U.ι.appTop U.topIso.hom).trans
        (congrArg (fun m : Γ(Y, ⊤) ⟶ Γ(Y, U) => gY.appTop ≫ m) hmap))

end AlgebraicGeometry

end Scheme_Hom_isAffineOpen_preimage_and_isPushout_of_isPullback
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_Hom_isAffineOpen_preimage_and_isPushout_of_isPullback
open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
universe u v
theorem AlgebraicGeometry.Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A)) (gX : X ⟶ Spec (CommRingCat.of B))
    (φ : X ⟶ Y) (hφ : IsPullback φ gX gY (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (U : Y.Opens) (hU : IsAffineOpen U) :
    IsAffineOpen (φ ⁻¹ᵁ U) ∧
      let := gY.sectionsAlgebra U; let := gX.sectionsAlgebra (φ ⁻¹ᵁ U)
      let : Algebra Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := (φ.appLE U (φ ⁻¹ᵁ U) le_rfl).hom.toAlgebra
      ∀ [Algebra A Γ(X, φ ⁻¹ᵁ U)] [IsScalarTower A B Γ(X, φ ⁻¹ᵁ U)]
        [IsScalarTower A Γ(Y, U) Γ(X, φ ⁻¹ᵁ U)],
        Algebra.IsPushout A B Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := by
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (fun {X Y : Scheme.{u}} (h : X ⟶ Y) => IsAffineHom h) :=
    isAffineHom_isStableUnderBaseChange
  have : IsAffineHom φ := hbc.of_isPullback hφ.flip inferInstance
  have hV : IsAffineOpen (φ ⁻¹ᵁ U) := hU.preimage φ
  refine ⟨hV, ?_⟩
  intro sourceAlgebra targetAlgebra pullbackAlgebra algA ist₁ ist₂
  have sq : IsPullback (φ ∣_ U) ((φ ⁻¹ᵁ U).ι ≫ gX) (U.ι ≫ gY)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    (isPullback_morphismRestrict φ U).paste_vert hφ
  let _ : IsAffine U := hU
  let _ : IsAffine (φ ⁻¹ᵁ U) := hV
  have H := isPushout_appTop_of_isPullback sq.flip
  refine (CommRingCat.isPushout_iff_isPushout (R := A) (R' := B) (S := Γ(Y, U))
    (S' := Γ(X, φ ⁻¹ᵁ U))).mp ?_
  have e₁ : CommRingCat.ofHom (algebraMap A Γ(Y, U)) =
      (Scheme.ΓSpecIso (.of A)).inv ≫ gY.appLE ⊤ U le_top := rfl
  have e₂ : CommRingCat.ofHom (algebraMap B Γ(X, φ ⁻¹ᵁ U)) =
      (Scheme.ΓSpecIso (.of B)).inv ≫ gX.appLE ⊤ (φ ⁻¹ᵁ U) le_top := rfl
  have e₃ : CommRingCat.ofHom (algebraMap Γ(Y, U) Γ(X, φ ⁻¹ᵁ U)) =
      φ.appLE U (φ ⁻¹ᵁ U) le_rfl := rfl
  refine H.of_iso (Scheme.ΓSpecIso (.of A)) (Scheme.ΓSpecIso (.of B)) U.topIso (φ ⁻¹ᵁ U).topIso
    ?_ ?_ ?_ ?_
  · exact Scheme.ΓSpecIso_naturality _
  · rw [e₁, Iso.hom_inv_id_assoc]
    exact AlgebraicGeometry.Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback_aux gY U
  · rw [e₂, Iso.hom_inv_id_assoc]
    exact AlgebraicGeometry.Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback_aux gX (φ
      ⁻¹ᵁ U)
  · rw [e₃, ← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
end
end ProofImplementation

end Src_DotTwoNeronPort177

section Src_DotTwoNeronPort242

noncomputable section

universe u

open Finset Function

namespace ProjSpaceCech

section Setup

variable (n : ℕ)

abbrev Twist.MonExp := Fin (n + 1) → ℤ

def Twist.negSupp (a : Twist.MonExp n) : Finset (Fin (n + 1)) :=
  univ.filter (fun j => a j < 0)

theorem Twist.mem_negSupp {a : Twist.MonExp n} {j : Fin (n + 1)} :
    j ∈ Twist.negSupp n a ↔ a j < 0 := by
  simp [Twist.negSupp]

def Twist.Mon (d : ℤ) (I : Finset (Fin (n + 1))) : Type :=
  {a : Twist.MonExp n // ∑ j, a j = d ∧ Twist.negSupp n a ⊆ I}

instance Twist.Mon.instDecidableEq (d : ℤ) (I : Finset (Fin (n + 1))) :
    DecidableEq (Twist.Mon n d I) := Classical.decEq _

def Twist.Mon.incl (d : ℤ) {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    Twist.Mon n d I → Twist.Mon n d J :=
  fun a => ⟨a.1, a.2.1, a.2.2.trans hIJ⟩

theorem Twist.Mon.incl_injective (d : ℤ) {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) : Function.Injective (Twist.Mon.incl n d hIJ) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  exact Subtype.ext (Subtype.mk.inj h)

theorem Twist.Mon.incl_val (d : ℤ) {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J)
    (a : Twist.Mon n d I) :
    (Twist.Mon.incl n d hIJ a).1 = a.1 := rfl

abbrev Twist.Sec (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (I : Finset (Fin (n + 1))) : Type u :=
  Twist.Mon n d I →₀ R

end Setup

section AltCech

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

def Idx (i : ℕ) : Type := {s : Fin (i + 1) → Fin (n + 1) // StrictMono s}

instance Idx.instFintype (i : ℕ) : Fintype (Idx n i) := Subtype.fintype _

instance Idx.instDecidableEq (i : ℕ) : DecidableEq (Idx n i) := Classical.decEq _

def Idx.img {i : ℕ} (s : Idx n i) : Finset (Fin (n + 1)) :=
  Finset.univ.image s.1

theorem Idx.card_img {i : ℕ} (s : Idx n i) :
    (Idx.img n s).card = i + 1 := by
  rw [Idx.img, Finset.card_image_of_injective _ s.2.injective,
    Finset.card_univ, Fintype.card_fin]

def Idx.face {i : ℕ} (s : Idx n (i + 1)) (j : Fin (i + 2)) :
    Idx n i :=
  ⟨s.1 ∘ Fin.succAbove j, s.2.comp (Fin.strictMono_succAbove j)⟩

theorem Idx.img_face_subset {i : ℕ} (s : Idx n (i + 1))
    (j : Fin (i + 2)) :
    Idx.img n (Idx.face n s j) ⊆ Idx.img n s := by
  intro x hx
  simp only [Idx.img, Idx.face, mem_image, mem_univ, true_and] at *
  obtain ⟨k, hk⟩ := hx
  exact ⟨Fin.succAbove j k, hk⟩

def Twist.faceRes {i : ℕ} (s : Idx n (i + 1)) (j : Fin (i + 2)) :
    Twist.Sec R n d (Idx.img n (Idx.face n s j))
      →ₗ[R] Twist.Sec R n d (Idx.img n s) :=
  Finsupp.lmapDomain R R (Twist.Mon.incl n d (Idx.img_face_subset n s j))

abbrev Twist.cochain (i : ℕ) : Type u :=
  ∀ s : Idx n i, Twist.Sec R n d (Idx.img n s)

instance Twist.cochain.instAddCommGroup (i : ℕ) : AddCommGroup (Twist.cochain R n d i) :=
  inferInstanceAs (AddCommGroup (∀ _, _ →₀ R))

instance Twist.cochain.instModule (i : ℕ) : Module R (Twist.cochain R n d i) :=
  inferInstanceAs (Module R (∀ _, _ →₀ R))

end AltCech

def Twist.d (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (i : ℕ) :
    Twist.cochain R n d i →ₗ[R] Twist.cochain R n d (i + 1) :=
  LinearMap.pi fun s => ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((Twist.faceRes R n d s j).comp (LinearMap.proj (Idx.face n s j)))

section AltCech

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

theorem Twist.d_apply (i : ℕ) (f : Twist.cochain R n d i)
    (s : Idx n (i + 1)) :
    Twist.d R n d i f s =
      ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        Twist.faceRes R n d s j (f (Idx.face n s j)) := by
  simp only [Twist.d, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem Idx.isEmpty_of_lt {i : ℕ} (hi : n < i) :
    IsEmpty (Idx n i) := by
  rw [Idx, isEmpty_subtype]
  intro s hs
  have := Fintype.card_le_of_injective s hs.injective
  simp only [Fintype.card_fin] at this; omega

theorem Twist.cochain_subsingleton_of_lt {i : ℕ} (hi : n < i) :
    Subsingleton (Twist.cochain R n d i) := by
  have := Idx.isEmpty_of_lt n hi
  exact ⟨fun f g => funext fun s => (this.false s).elim⟩

end AltCech

section Cohomology

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)

def Twist.H : ℕ → Type u
  | 0 => LinearMap.ker (Twist.d R n d 0)
  | (i + 1) =>
      LinearMap.ker (Twist.d R n d (i + 1)) ⧸
        (LinearMap.range (Twist.d R n d i)).comap
          (LinearMap.ker (Twist.d R n d (i + 1))).subtype

instance Twist.H.addCommGroup (i : ℕ) : AddCommGroup (Twist.H R n d i) :=
  match i with
  | 0 => inferInstanceAs (AddCommGroup
      ↥(LinearMap.ker (Twist.d R n d 0)))
  | (j + 1) => inferInstanceAs (AddCommGroup
      (↥(LinearMap.ker (Twist.d R n d (j + 1))) ⧸ _))

instance Twist.H.module (i : ℕ) : Module R (Twist.H R n d i) :=
  match i with
  | 0 => inferInstanceAs (Module R
      ↥(LinearMap.ker (Twist.d R n d 0)))
  | (j + 1) => inferInstanceAs (Module R
      (↥(LinearMap.ker (Twist.d R n d (j + 1))) ⧸ _))

end Cohomology

end ProjSpaceCech

end

end Src_DotTwoNeronPort242

section Src_DotTwoNeronPort282

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace AdicCompletion_isNoetherianRing_of_isNoetherianRing

universe u

namespace AdicCompletionNoetherian

open MvPolynomial MvPowerSeries

variable {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ} (f : Fin n → R)

noncomputable abbrev XI : Ideal (MvPolynomial (Fin n) R) := MvPolynomial.idealOfVars (Fin n) R

noncomputable abbrev ev : MvPolynomial (Fin n) R →+* R := (MvPolynomial.aeval f).toRingHom

lemma ev_C (r : R) : ev f (C r) = r := by exact MvPolynomial.aeval_C f r

lemma ev_surjective : Function.Surjective (ev f) := fun r => ⟨C r, ev_C f r⟩

lemma map_XI_eq : Ideal.map (ev f) (XI) = Ideal.span (Set.range f) := by
  rw [Ideal.map_span, ← Set.range_comp]
  exact congrArg (fun g : Fin n → R => Ideal.span (Set.range g))
    (funext fun i => MvPolynomial.aeval_X f i)

variable (hf : Ideal.span (Set.range f) = I)
include hf

lemma XI_le_comap : (XI : Ideal (MvPolynomial (Fin n) R)) ≤ I.comap (ev f) := by
  rw [← Ideal.map_le_iff_le_comap, map_XI_eq, hf]

lemma XI_pow_le_comap (k : ℕ) :
    (XI : Ideal (MvPolynomial (Fin n) R)) ^ k ≤ (I ^ k).comap (ev f) :=
  (Ideal.pow_right_mono (XI_le_comap I f hf) k).trans (Ideal.le_comap_pow _ k)

lemma map_XI_pow_eq (k : ℕ) : Ideal.map (ev f) (XI ^ k) = I ^ k := by
  rw [Ideal.map_pow, map_XI_eq, hf]

noncomputable def phi (k : ℕ) : MvPowerSeries (Fin n) R →+* R ⧸ I ^ k :=
  (Ideal.quotientMap (I ^ k) (ev f) (XI_pow_le_comap I f hf k)).comp
    (MvPowerSeries.truncTotalAlgHom (Fin n) R k).toRingHom

lemma phi_apply (k : ℕ) (p : MvPowerSeries (Fin n) R) :
    phi I f hf k p = Ideal.Quotient.mk (I ^ k) (ev f (truncTotal k p)) := by
  exact Ideal.quotientMap_mk (J := (XI : Ideal (MvPolynomial (Fin n) R)) ^ k)
    (I := I ^ k) (f := ev f) (H := XI_pow_le_comap I f hf k) (x := truncTotal k p)

lemma phi_eq_of_sub_mem (k : ℕ) (p : MvPowerSeries (Fin n) R) (P : MvPolynomial (Fin n) R)
    (h : truncTotal k p - P ∈ (XI : Ideal (MvPolynomial (Fin n) R)) ^ k) :
    phi I f hf k p = Ideal.Quotient.mk (I ^ k) (ev f P) := by
  rw [phi_apply, Ideal.Quotient.eq, ← map_sub]
  exact XI_pow_le_comap I f hf k h

lemma phi_compat {k l : ℕ} (hkl : k ≤ l) :
    (Ideal.Quotient.factorPow I hkl).comp (phi I f hf l) = phi I f hf k := by
  ext p
  simp only [RingHom.coe_comp, Function.comp_apply, phi_apply, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq, ← map_sub]
  exact XI_pow_le_comap I f hf k
    (truncTotal_sub_truncTotal_mem_pow_idealOfVars hkl le_rfl _)

noncomputable def Phi : MvPowerSeries (Fin n) R →+* AdicCompletion I R :=
  AdicCompletion.liftRingHom I (fun k => phi I f hf k) (fun hkl => phi_compat I f hf hkl)

lemma evalₐ_Phi (k : ℕ) (p : MvPowerSeries (Fin n) R) :
    AdicCompletion.evalₐ I k (Phi I f hf p) = phi I f hf k p :=
  AdicCompletion.evalₐ_liftRingHom I _ _ k p

lemma Phi_surjective : Function.Surjective (Phi I f hf) := by
  intro y
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R y
  have hd : ∀ j : ℕ, a.val (j + 1) - a.val j ∈ I ^ j := by
    intro j
    have h := a.property (Nat.le_succ j)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
    rw [← neg_sub]; exact neg_mem h
  have hP : ∀ j : ℕ, ∃ P : MvPolynomial (Fin n) R,
      P ∈ (XI : Ideal (MvPolynomial (Fin n) R)) ^ j ∧ ev f P = a.val (j + 1) - a.val j := by
    intro j
    have hmem : a.val (j + 1) - a.val j ∈ Ideal.map (ev f) (XI ^ j) := by
      rw [map_XI_pow_eq I f hf]; exact hd j
    exact (Ideal.mem_map_iff_of_surjective _ (ev_surjective f)).mp hmem
  choose P hPmem hPev using hP
  let g : MvPowerSeries (Fin n) R :=
    fun x => ∑ j ∈ Finset.range (Finsupp.degree x + 1), (P j).coeff x
  refine ⟨g + MvPowerSeries.C (a.val 0), ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro k
  rw [map_add, map_add, evalₐ_Phi, evalₐ_Phi, AdicCompletion.evalₐ_mk]
  have hg : truncTotal k g - ∑ j ∈ Finset.range k, P j ∈
      (XI : Ideal (MvPolynomial (Fin n) R)) ^ k := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro x hx
    rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hx, MvPolynomial.coeff_sum, sub_eq_zero]
    change (∑ j ∈ Finset.range (Finsupp.degree x + 1), (P j).coeff x) = _
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro j hj hj'
    simp only [Finset.mem_range, not_lt] at hj hj'
    exact (MvPolynomial.mem_pow_idealOfVars_iff' j (P j)).mp (hPmem j) x (by omega)
  rw [phi_eq_of_sub_mem I f hf k g _ hg, map_sum]
  simp_rw [hPev]
  rw [Finset.sum_range_sub (fun j => a.val j) k]
  have hC : phi I f hf k (MvPowerSeries.C (a.val 0)) = Ideal.Quotient.mk (I ^ k) (a.val 0) := by
    rw [phi_eq_of_sub_mem I f hf k _ (MvPolynomial.C (a.val 0)) ?_, ev_C]
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro x hx
    rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hx, MvPowerSeries.coeff_C,
      MvPolynomial.coeff_C, sub_eq_zero]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [hC, ← map_add, sub_add_cancel]

end AdicCompletionNoetherian

end AdicCompletion_isNoetherianRing_of_isNoetherianRing
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.AdicCompletion_isNoetherianRing_of_isNoetherianRing
universe u
theorem AdicCompletion.isNoetherianRing_of_isNoetherianRing {R : Type u} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨n, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  have : IsNoetherianRing (MvPowerSeries (Fin n) R) := MvPowerSeries.isNoetherianRing_of_finite
  exact isNoetherianRing_of_surjective _ _ (AdicCompletionNoetherian.Phi I f hf)
    (AdicCompletionNoetherian.Phi_surjective I f hf)
end
end ProofImplementation

end Src_DotTwoNeronPort282

section Src_DotTwoOddLevelMatrixUnipotentDraft

namespace DotTwoMerel
open Module Polynomial

private theorem oddLevel_eigenvalue_integral
    {R F ι : Type*} [CommRing R] [Field F] [Algebra R F]
    [Fintype ι] [DecidableEq ι] (N : Matrix ι ι R) {z : F}
    (hz : Module.End.HasEigenvalue (N.map (algebraMap R F)).toLin' z) : IsIntegral R z := by
  refine ⟨N.charpoly, N.charpoly_monic, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map,
    ← Matrix.charpoly_toLin']
  exact ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hz).eq_zero

private theorem oddLevel_shifted_eigenvalue
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f g : End F V} {c z : F} (hc : c ≠ 0) (hfg : f = 1 + c • g)
    (hz : f.HasEigenvalue z) : g.HasEigenvalue ((z - 1) / c) := by
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw' := hw.apply_eq_smul
  rw [hfg, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply] at hw'
  have he : c • g w = (z - 1) • w := by
    rw [sub_smul, one_smul, ← hw']
    abel
  have hc' : c * ((z - 1) / c) = z - 1 := by field_simp [hc]
  have hs : g w = ((z - 1) / c) • w := by
    apply smul_right_injective V hc
    change c • g w = c • (((z - 1) / c) • w)
    rw [smul_smul, hc']
    exact he
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hs, hw.2⟩)

private theorem oddLevel_nilpotent_of_eigenvalues_zero
    {F V : Type*} [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (d : End F V) (hz : ∀ z, d.HasEigenvalue z → z = 0) :
    IsNilpotent d := by
  classical
  have hs := IsAlgClosed.splits d.charpoly
  have hconst : d.charpoly.roots.map (fun z => X - C z) =
      d.charpoly.roots.map (fun _ => (X : F[X])) := by
    apply Multiset.map_congr rfl
    intro z hmem
    have h0 := hz z ((Module.End.hasEigenvalue_iff_isRoot_charpoly d z).mpr
      (Polynomial.isRoot_of_mem_roots hmem))
    simp [h0]
  apply (LinearMap.isNilpotent_iff_charpoly d).mpr
  calc
    d.charpoly = (d.charpoly.roots.map (fun z => X - C z)).prod :=
      hs.eq_prod_roots_of_monic d.charpoly_monic
    _ = X ^ Module.finrank F V := by
      rw [hconst, Multiset.map_const', Multiset.prod_replicate,
        ← hs.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

theorem oddLevelMatrixUnipotent_of_charpoly_pow
    {R F ι : Type*} [CommRing R] [IsDomain R] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype ι] [DecidableEq ι] (a : R →+* F) (ha : Function.Injective a)
    (l : ℕ) (hl : l.Prime) (hl3 : 3 ≤ l) (hunit : ¬ IsUnit (l:R))
    (M N : Matrix ι ι R) (hMN : M = 1 + (l:R) • N)
    (q : ℕ) (hq : 1 < q)
    (hchar : ((M.map a)^q).charpoly = (M.map a).charpoly) :
    IsNilpotent (M - 1) := by
  letI : Algebra R F := a.toAlgebra
  let C := ↥(integralClosure R F)
  let inc : C →+* F := (integralClosure R F).val.toRingHom
  have hinc : Function.Injective inc := Subtype.val_injective
  letI : CharZero C := inc.charZero
  letI : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr (by
    intro x y hxy
    exact ha (congrArg inc hxy))
  have hunitC : ¬ IsUnit (l:C) := by
    intro hu
    exact hunit (IsUnit.of_map (algebraMap R C) (l:R) (by simpa only [map_natCast] using hu))
  let E : Matrix ι ι F ≃ₐ[F] End F (ι → F) := Matrix.toLinAlgEquiv'
  let A : Matrix ι ι R →+* Matrix ι ι F := a.mapMatrix
  let f : End F (ι → F) := (M.map a).toLin'
  let g : End F (ι → F) := (N.map a).toLin'
  have hsmul : A ((l:R) • N) = (l:F) • A N := by
    change ((l:R) • N).map a = (l:F) • N.map a
    rw [Matrix.map_smul' a _ _ a.map_mul, map_natCast]
  have hmapped : M.map a = 1 + (l:F) • N.map a := by
    change A M = 1 + (l:F) • A N
    rw [hMN, map_add, map_one, hsmul]
  have hfg : f = 1 + (l:F) • g := by
    change E (M.map a) = 1 + (l:F) • E (N.map a)
    rw [hmapped, map_add, map_one, map_smul]
  have hchar' : (f^q).charpoly = f.charpoly := by
    simpa only [f, ← Matrix.toLin'_pow, Matrix.charpoly_toLin'] using hchar
  have hl0 : (l:F) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have onlyOne (z : F) (hz : Module.End.HasEigenvalue f z) : z = 1 := by
    let nu := (z - 1) / (l:F)
    have hnu : Module.End.HasEigenvalue g nu := oddLevel_shifted_eigenvalue hl0 hfg hz
    have hint : IsIntegral R nu := oddLevel_eigenvalue_integral N hnu
    let u : C := ⟨nu, hint⟩
    let w : C := 1 + (l:C) * u
    have hw : inc w = z := by
      change inc (1 + (l:C)*u) = z
      rw [map_add, map_one, map_mul, map_natCast]
      change 1 + (l:F) * nu = z
      dsimp [nu]
      field_simp [hl0] <;> ring
    have hz0 : z ≠ 0 := by
      intro hz0
      have hw0 : w = 0 := hinc (hw.trans (hz0.trans inc.map_zero.symm))
      change 1 + (l:C)*u = 0 at hw0
      apply hunitC
      refine IsUnit.of_mul_eq_one (-u) ?_
      linear_combination -hw0
    obtain ⟨n, hn, hzpow⟩ := eigenvalue_pow_eq_one_of_charpoly_pow f q hq hchar' hz hz0
    have hwpow : (1+(l:C)*u)^n = 1 := by
      apply hinc
      change inc (w^n) = inc 1
      rw [map_pow, hw, hzpow, map_one]
    exact hw.symm.trans ((congrArg inc (nearOneTorsionFree hl hl3 hunitC u n hn hwpow)).trans inc.map_one)
  have hzero (z : F) (hz : Module.End.HasEigenvalue (f-1) z) : z = 0 := by
    obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
    have hv' := hv.apply_eq_smul
    rw [LinearMap.sub_apply, Module.End.one_apply] at hv'
    have hfz : Module.End.HasEigenvalue f (z+1) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector
      refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv.2⟩
      rw [add_smul, one_smul, ← hv']
      abel
    apply add_right_cancel (b := (1:F))
    simpa only [zero_add] using onlyOne (z+1) hfz
  obtain ⟨n, hn⟩ := oddLevel_nilpotent_of_eigenvalues_zero (f-1) hzero
  let T : Matrix ι ι R →+* End F (ι → F) := E.toAlgHom.toRingHom.comp A
  have hT : Function.Injective T := E.injective.comp (Matrix.map_injective ha)
  have hTM : T M = f := rfl
  refine ⟨n, hT ?_⟩
  rw [map_pow, map_sub, hTM, map_one, hn, map_zero]

theorem padicOddLevelMatrixUnipotent_of_charpoly_pow
    {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ℕ) [Fact l.Prime] (hl3 : 3 ≤ l)
    (M N : Matrix ι ι ℤ_[l]) (hMN : M = 1 + (l : ℤ_[l]) • N)
    (q : ℕ) (hq : 1 < q)
    (hchar : ((M.map (algebraMap ℤ_[l] ℚ_[l])) ^ q).charpoly =
      (M.map (algebraMap ℤ_[l] ℚ_[l])).charpoly) : IsNilpotent (M - 1) := by
  let F := AlgebraicClosure ℚ_[l]
  let a : ℤ_[l] →+* ℚ_[l] := algebraMap ℤ_[l] ℚ_[l]
  let b : ℚ_[l] →+* F := algebraMap ℚ_[l] F
  have ha : Function.Injective a := IsFractionRing.injective ℤ_[l] ℚ_[l]
  refine oddLevelMatrixUnipotent_of_charpoly_pow (b.comp a) (b.injective.comp ha)
    l (Fact.out : l.Prime) hl3 (PadicInt.irreducible_p (p := l)).not_isUnit M N hMN q hq ?_
  have h := congrArg (Polynomial.map b) hchar
  simpa only [a, RingHom.coe_comp, ← Matrix.charpoly_map, Matrix.map_pow, Matrix.map_map] using h

end DotTwoMerel

end Src_DotTwoOddLevelMatrixUnipotentDraft

section Src_DotTwoPrimeSumFinite

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain Ideal.IsDedekindDomain
open scoped ENNReal
namespace DotTwoFrobeniusDensity.IdealSumFinite
open DotTwoFrobeniusDensity
section
variable (K : Type*) [Field K] [NumberField K]

lemma zetaTerm_nonneg (s : ℝ) (n : ℕ) : 0 ≤ zetaTerm K s n := by
  unfold zetaTerm
  split
  · exact le_refl 0
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma tendsto_sum_idealCount_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  simp only [idealCount]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOf_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private lemma isBigO_sum_of_tendsto_div :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ))
      =O[atTop] (fun n => (n : ℝ) ^ (1:ℝ)) := by
  simp only [Real.rpow_one]
  rw [isBigO_iff]

  have hbdd : BddAbove (Set.range (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n)) :=
    (tendsto_sum_idealCount_div K).bddAbove_range
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg hn'.le,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  calc ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)
      = ((∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) * n := by field_simp
    _ ≤ C * n := mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) hn'.le
    _ ≤ max C 0 * n := mul_le_mul_of_nonneg_right (le_max_left _ _) hn'.le

private lemma LSeriesSummable_idealCount {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
    ?_ (fun n => Nat.cast_nonneg _) zero_le_one (by simpa using hs)
  exact isBigO_sum_of_tendsto_div K

private lemma term_eq_ofReal_zetaTerm (s : ℝ) (n : ℕ) :
    LSeries.term (fun n => (idealCount K n : ℂ)) s n = (zetaTerm K s n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zetaTerm, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, zetaTerm, if_neg hn]
    have hpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le,
      Complex.ofReal_neg, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv]

private lemma summable_zetaTerm {s : ℝ} (hs : 1 < s) : Summable (zetaTerm K s) := by
  have h : Summable fun n => ((zetaTerm K s n : ℝ) : ℂ) := by
    refine (LSeriesSummable_idealCount K hs).congr fun n => ?_
    exact term_eq_ofReal_zetaTerm K s n
  exact Complex.summable_ofReal.mp h

private def NormFiber (n : ℕ) : Type _ :=
  {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n}

private noncomputable def normFiberEquiv :
    (Σ n : ℕ, NormFiber K n) ≃ {I : Ideal (𝓞 K) // I ≠ ⊥} where
  toFun p := p.2.1
  invFun I := ⟨Ideal.absNorm I.1, I, rfl⟩
  left_inv p := by rcases p with ⟨n, I, rfl⟩; rfl
  right_inv I := rfl

private lemma tsum_normFiber (s : ℝ) (n : ℕ) :
    ∑' I : NormFiber K n, normRpow K s I.1.1 = ENNReal.ofReal (zetaTerm K s n) := by
  have hconst : ∀ I : NormFiber K n, normRpow K s I.1.1 = (n : ℝ≥0∞) ^ (-s) := fun I => by
    rw [normRpow, I.2]
  rw [tsum_congr hconst, ENNReal.tsum_const]
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty (NormFiber K 0) := ⟨fun I => I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
    simp [zetaTerm, ENat.card_eq_coe_natCard]
  · have hpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hequiv : NormFiber K n ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      { toFun := fun I => ⟨I.1.1, I.2⟩
        invFun := fun I => ⟨⟨I.1, fun h => hn (by rw [← I.2, h, Ideal.absNorm_bot])⟩, I.2⟩
        left_inv := fun I => rfl
        right_inv := fun I => rfl }
    have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOf_absNorm_eq n).to_subtype
    have hfin' : Finite (NormFiber K n) := Finite.of_equiv _ hequiv.symm
    rw [zetaTerm, if_neg hn, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hpos, ENat.card_eq_coe_natCard, Nat.card_congr hequiv]
    simp only [ENNReal.ofReal_natCast, idealCount]
    norm_cast

private lemma tsum_equiv' {α β : Type*} (e : α ≃ β) (f : β → ℝ≥0∞) :
    ∑' a, f (e a) = ∑' b, f b := by
  refine le_antisymm (ENNReal.tsum_comp_le_tsum_of_injective e.injective f) ?_
  simpa using ENNReal.tsum_comp_le_tsum_of_injective e.symm.injective fun a => f (e a)

private lemma idealSum_eq_tsum_zetaTerm (s : ℝ) :
    idealSum K s = ∑' n : ℕ, ENNReal.ofReal (zetaTerm K s n) := by
  rw [idealSum, ← tsum_equiv' (normFiberEquiv K) (fun I => normRpow K s I.1),
    ENNReal.tsum_sigma']
  exact tsum_congr fun n => tsum_normFiber K s n
end
end IdealSumFinite
end DotTwoFrobeniusDensity
section
open DotTwoFrobeniusDensity DotTwoFrobeniusDensity.IdealSumFinite
open DotTwoFrobeniusDensity
theorem DotTwoFrobeniusDensity.idealSum_ne_top (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    idealSum K s ≠ ⊤ := by
  rw [idealSum_eq_tsum_zetaTerm,
    ← ENNReal.ofReal_tsum_of_nonneg (zetaTerm_nonneg K s)
      (summable_zetaTerm K hs)]
  exact ENNReal.ofReal_ne_top
end

end Src_DotTwoPrimeSumFinite

section Src_DotTwoTamePort010

namespace RamificationTheory

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

theorem decompositionGroup_mapEquiv_mem_principalUnitGroup
    (A : ValuationSubring L) (τ : decompositionGroup K A)
    {u : Lˣ} (hu : u ∈ A.principalUnitGroup) :
    Units.mapEquiv ((τ : L ≃ₐ[K] L).toMulEquiv) u ∈ A.principalUnitGroup := by
  let uA : A.unitGroup := ⟨u, A.principal_units_le_units hu⟩
  let eA : A ≃+* A := MulSemiringAction.toRingEquiv (decompositionGroup K A) A τ
  let uA' : A.unitGroup :=
    A.unitGroupMulEquiv.symm
      (Units.mapEquiv eA.toMulEquiv (A.unitGroupMulEquiv uA))
  have huKer :
      A.unitGroupMulEquiv uA ∈
        (Units.map (IsLocalRing.residue A).toMonoidHom).ker :=
    (A.coe_mem_principalUnitGroup_iff (x := uA)).mp hu
  have huRes :
      IsLocalRing.residue A (A.unitGroupMulEquiv uA : A) = 1 := by
    have h :=
      congrArg
        (fun z : (IsLocalRing.ResidueField A)ˣ =>
          (z : IsLocalRing.ResidueField A))
        (MonoidHom.mem_ker.mp huKer)
    simpa using h
  have hresMapped :
      Units.map (IsLocalRing.residue A).toMonoidHom
          (Units.mapEquiv eA.toMulEquiv (A.unitGroupMulEquiv uA)) = 1 := by
    ext
    change
      IsLocalRing.residue A
          (MulSemiringAction.toRingEquiv (decompositionGroup K A) A τ
            (A.unitGroupMulEquiv uA : A)) = 1
    calc
      IsLocalRing.residue A
          (MulSemiringAction.toRingEquiv (decompositionGroup K A) A τ
            (A.unitGroupMulEquiv uA : A)) =
          τ • IsLocalRing.residue A (A.unitGroupMulEquiv uA : A) := by
        rw [← IsLocalRing.ResidueField.residue_smul]
        rfl
      _ = τ • (1 : IsLocalRing.ResidueField A) := by
        rw [huRes]
      _ = 1 := smul_one τ
  have huA' :
      (uA' : Lˣ) ∈ A.principalUnitGroup := by
    rw [A.coe_mem_principalUnitGroup_iff (x := uA')]
    rw [MonoidHom.mem_ker]
    simpa [uA'] using hresMapped
  have huA'_coe :
      (uA' : Lˣ) =
        Units.mapEquiv ((τ : L ≃ₐ[K] L).toMulEquiv) u := by
    ext
    rfl
  rw [← huA'_coe]
  exact huA'

instance ramificationGroup_normal (A : ValuationSubring L) :
    (ramificationGroup K A).Normal := by
  refine ⟨?_⟩
  intro σ hσ τ
  rw [mem_ramificationGroup_iff] at hσ ⊢
  intro x
  have hquot :
      automorphismUnitQuotient K A
          (((τ * σ * τ⁻¹ : inertiaGroup K A) : decompositionGroup K A)) x =
        Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv)
          (automorphismUnitQuotient K A (σ : decompositionGroup K A)
            (Units.mapEquiv
              ((((τ⁻¹ : inertiaGroup K A) : decompositionGroup K A) :
                L ≃ₐ[K] L).toMulEquiv) x)) := by
    ext
    simp [automorphismUnitQuotient, div_eq_mul_inv, mul_assoc]
  rw [hquot]
  exact decompositionGroup_mapEquiv_mem_principalUnitGroup (K := K) A
    (τ : decompositionGroup K A)
    (hσ (Units.mapEquiv
      ((((τ⁻¹ : inertiaGroup K A) : decompositionGroup K A) :
        L ≃ₐ[K] L).toMulEquiv) x))

def inertiaGroupEquivInAut
    (A : ValuationSubring L) :
    inertiaGroup K A ≃* inertiaGroupInAut K A :=
  (inertiaGroup K A).equivMapOfInjective
    (decompositionGroup K A).subtype
    Subtype.coe_injective

abbrev ramificationGroupInInertiaAut
    (A : ValuationSubring L) :
    Subgroup (inertiaGroupInAut K A) :=
  Subgroup.map (inertiaGroupEquivInAut (K := K) A).toMonoidHom
    (ramificationGroup K A)

@[simp] theorem mem_ramificationGroupInInertiaAut_iff
    (A : ValuationSubring L) (σ : inertiaGroupInAut K A) :
    σ ∈ ramificationGroupInInertiaAut K A ↔
      ∃ τ : ramificationGroup K A,
        inertiaGroupEquivInAut (K := K) A τ = σ := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨⟨τ, hτ⟩, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : inertiaGroup K A), τ.property, rfl⟩

instance ramificationGroupInInertiaAut_normal
    (A : ValuationSubring L) :
    (ramificationGroupInInertiaAut K A).Normal := by
  let e := inertiaGroupEquivInAut (K := K) A
  simpa [ramificationGroupInInertiaAut, e] using
    (Subgroup.Normal.map (ramificationGroup_normal (K := K) A)
      e.toMonoidHom e.surjective)

def inertiaGroupQuotientRamificationEquivInertiaAutQuotient
    (A : ValuationSubring L) :
    inertiaGroup K A ⧸ ramificationGroup K A ≃*
      inertiaGroupInAut K A ⧸ ramificationGroupInInertiaAut K A :=
  QuotientGroup.congr
    (ramificationGroup K A)
    (ramificationGroupInInertiaAut K A)
    (inertiaGroupEquivInAut (K := K) A)
    rfl

@[simp] theorem inertiaGroupQuotientRamificationEquivInertiaAutQuotient_mk
    (A : ValuationSubring L) (σ : inertiaGroup K A) :
    inertiaGroupQuotientRamificationEquivInertiaAutQuotient
        (K := K) A (QuotientGroup.mk' (ramificationGroup K A) σ) =
      QuotientGroup.mk' (ramificationGroupInInertiaAut K A)
        (inertiaGroupEquivInAut (K := K) A σ) :=
  rfl

end ValuationSubring
end HilbertRamification

end
end RamificationTheory

end Src_DotTwoTamePort010

section Src_DotTwoTamePort049

namespace ValuationTheory

noncomputable section

universe u v w

namespace DiscreteValuationField
namespace Valuation

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable {Γ : Type v} [LinearOrderedCommGroupWithZero Γ]

theorem valueGroup_comap_ringEquiv
    (v : Valuation K Γ) (e : L ≃+* K) :
    MonoidWithZeroHom.valueGroup
        (.ofClass (v.comap (e : L →+* K))) =
      MonoidWithZeroHom.valueGroup (.ofClass v) := by
  ext γ
  constructor
  · intro hγ
    have hval :
        (γ : Γ) ∈ Set.range (v.comap (e : L →+* K)) \ {0} := by
      have himage :
          (γ : Γ) ∈ Units.val '' MonoidWithZeroHom.valueGroup
            (.ofClass (v.comap (e : L →+* K))) :=
        ⟨γ, hγ, rfl⟩
      rw [MonoidWithZeroHom.valueGroup_eq_range] at himage
      simpa only [MonoidWithZeroHom.coe_ofClass] using himage
    rcases hval with ⟨hrange, hne⟩
    rcases hrange with ⟨x, hx⟩
    have hval' : (γ : Γ) ∈ Set.range v \ {0} := by
      exact ⟨⟨e x, by simpa using hx⟩, hne⟩
    have himage :
        (γ : Γ) ∈
          Units.val '' MonoidWithZeroHom.valueGroup (.ofClass v) := by
      rw [MonoidWithZeroHom.valueGroup_eq_range]
      simpa only [MonoidWithZeroHom.coe_ofClass] using hval'
    rcases himage with ⟨δ, hδ, hδγ⟩
    have hδ_eq : δ = γ := Units.ext hδγ
    simpa [hδ_eq] using hδ
  · intro hγ
    have hval : (γ : Γ) ∈ Set.range v \ {0} := by
      have himage :
          (γ : Γ) ∈
            Units.val '' MonoidWithZeroHom.valueGroup (.ofClass v) :=
        ⟨γ, hγ, rfl⟩
      rw [MonoidWithZeroHom.valueGroup_eq_range] at himage
      simpa only [MonoidWithZeroHom.coe_ofClass] using himage
    rcases hval with ⟨hrange, hne⟩
    rcases hrange with ⟨x, hx⟩
    have hval' :
        (γ : Γ) ∈ Set.range (v.comap (e : L →+* K)) \ {0} := by
      exact ⟨⟨e.symm x, by simpa using hx⟩, hne⟩
    have himage :
        (γ : Γ) ∈
          Units.val '' MonoidWithZeroHom.valueGroup
            (.ofClass (v.comap (e : L →+* K))) := by
      rw [MonoidWithZeroHom.valueGroup_eq_range]
      simpa only [MonoidWithZeroHom.coe_ofClass] using hval'
    rcases himage with ⟨δ, hδ, hδγ⟩
    have hδ_eq : δ = γ := Units.ext hδγ
    simpa [hδ_eq] using hδ

instance isRankOneDiscrete_comap_ringEquiv
    (v : Valuation K Γ) [v.IsRankOneDiscrete] (e : L ≃+* K) :
    (v.comap (e : L →+* K)).IsRankOneDiscrete where
  exists_generator_lt_one' := by
    rcases Valuation.IsRankOneDiscrete.exists_generator_lt_one v with
      ⟨γ, hγ, hlt⟩
    refine ⟨γ, ?_, hlt⟩
    change Subgroup.zpowers γ =
      MonoidWithZeroHom.valueGroup (.ofClass (v.comap (e : L →+* K)))
    rw [valueGroup_comap_ringEquiv (v := v) e]
    exact hγ

noncomputable def valuationSubringRingEquivOfComap
    (v : Valuation K Γ) (e : L ≃+* K) :
    (v.comap (e : L →+* K)).valuationSubring ≃+* v.valuationSubring where
  toFun x := ⟨e (x : L), x.2⟩
  invFun y := ⟨e.symm (y : K), by
    change v (e (e.symm (y : K))) ≤ 1
    rw [e.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : L))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : K))
  map_mul' x y := Subtype.ext (map_mul e (x : L) (y : L))
  map_add' x y := Subtype.ext (map_add e (x : L) (y : L))

@[simp] theorem valuationSubringRingEquivOfComap_apply
    (v : Valuation K Γ) (e : L ≃+* K)
    (x : (v.comap (e : L →+* K)).valuationSubring) :
    ((valuationSubringRingEquivOfComap v e x : v.valuationSubring) : K) =
      e (x : L) :=
  rfl

theorem valuationSubringRingEquivOfComap_mem_maximalIdeal_iff
    (v : Valuation K Γ) (e : L ≃+* K)
    (x : (v.comap (e : L →+* K)).valuationSubring) :
    valuationSubringRingEquivOfComap v e x ∈
        IsLocalRing.maximalIdeal v.valuationSubring ↔
      x ∈ IsLocalRing.maximalIdeal
        (v.comap (e : L →+* K)).valuationSubring := by
  rw [Valuation.mem_maximalIdeal_iff,
    Valuation.mem_maximalIdeal_iff]
  rfl

@[simp] theorem maximalIdeal_map_valuationSubringRingEquivOfComap
    (v : Valuation K Γ) (e : L ≃+* K) :
    (IsLocalRing.maximalIdeal
        (v.comap (e : L →+* K)).valuationSubring).map
        (valuationSubringRingEquivOfComap v e :
          (v.comap (e : L →+* K)).valuationSubring →+*
            v.valuationSubring) =
      IsLocalRing.maximalIdeal v.valuationSubring := by
  let r := valuationSubringRingEquivOfComap v e
  ext y
  rw [Ideal.mem_map_iff_of_surjective
    (r : (v.comap (e : L →+* K)).valuationSubring →+*
      v.valuationSubring) r.surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact
      (valuationSubringRingEquivOfComap_mem_maximalIdeal_iff v e x).2 hx
  · intro hy
    refine ⟨r.symm y, ?_, r.apply_symm_apply y⟩
    exact
      (valuationSubringRingEquivOfComap_mem_maximalIdeal_iff v e
        (r.symm y)).1 (by simpa [r] using hy)

@[simp] theorem maximalIdeal_comap_valuationSubringRingEquivOfComap
    (v : Valuation K Γ) (e : L ≃+* K) :
    (IsLocalRing.maximalIdeal v.valuationSubring).comap
        (valuationSubringRingEquivOfComap v e :
          (v.comap (e : L →+* K)).valuationSubring →+*
            v.valuationSubring) =
      IsLocalRing.maximalIdeal
        (v.comap (e : L →+* K)).valuationSubring := by
  ext x
  exact valuationSubringRingEquivOfComap_mem_maximalIdeal_iff v e x

end Valuation
end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort049

section Src_DotTwoTatePrimePowerLift

universe u
namespace TateModule
variable {p : ℕ} {M : Type u} [AddCommGroup M]

theorem compat_pow (x : TateModule p M) (n k : ℕ) :
    ((p ^ k : ℕ) : ℤ) • (x : ℕ → M) (n + k) = (x : ℕ → M) n := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_one, one_smul, Nat.add_zero]
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, mul_smul]
    change ((p ^ k : ℕ) : ℤ) • (((p : ℕ) : ℤ) • (x : ℕ → M) ((n + k) + 1)) = _
    rw [compat, ih]

theorem apply_zero (x : TateModule p M) : (x : ℕ → M) 0 = 0 := by
  have h := torsion x 0
  rwa [pow_zero, Nat.cast_one, one_smul] at h

variable (p M) in

def proj (n : ℕ) : TateModule p M →+ M where
  toFun x := (x : ℕ → M) n
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem proj_apply (n : ℕ) (x : TateModule p M) : proj p M n x = (x : ℕ → M) n := rfl

theorem torsionBy_proj (n : ℕ) (x : TateModule p M) : ((p ^ n : ℕ) : ℤ) • proj p M n x = 0 :=
  torsion x n

theorem proj_mem_torsionBy (n : ℕ) (x : TateModule p M) :
    proj p M n x ∈ Submodule.torsionBy ℤ M ((p ^ n : ℕ) : ℤ) :=
  (Submodule.mem_torsionBy_iff _ _).2 (torsion x n)

open Submodule

theorem mem_torsionBy_add {n : ℕ} {m : M} (hm : m ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) (k : ℕ) :
    m ∈ torsionBy ℤ M ((p ^ (n + k) : ℕ) : ℤ) := by
  rw [mem_torsionBy_iff] at hm ⊢
  rw [pow_add, Nat.cast_mul, mul_comm, mul_smul, hm, smul_zero]

theorem smul_mem_torsionBy_of_mem_succ {n : ℕ} {m : M}
    (hm : m ∈ torsionBy ℤ M ((p ^ (n + 1) : ℕ) : ℤ)) :
    ((p : ℕ) : ℤ) • m ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) := by
  rw [mem_torsionBy_iff] at hm ⊢
  rw [smul_smul, ← Nat.cast_mul, ← pow_succ, hm]

theorem pow_smul_mem_torsionBy {n k : ℕ} {m : M} (hk : k ≤ n)
    (hm : m ∈ torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) :
    ((p ^ (n - k) : ℕ) : ℤ) • m ∈ torsionBy ℤ M ((p ^ k : ℕ) : ℤ) := by
  rw [mem_torsionBy_iff] at hm ⊢
  rw [smul_smul, ← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' hk, hm]

theorem mem_torsionBy_one_of_smul_eq_zero {m : M} (hm : ((p : ℕ) : ℤ) • m = 0) :
    m ∈ torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ) := by
  rw [mem_torsionBy_iff, pow_one]; exact hm

theorem smul_eq_zero_of_mem_torsionBy_one {m : M} (hm : m ∈ torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ)) :
    ((p : ℕ) : ℤ) • m = 0 := by
  rw [mem_torsionBy_iff, pow_one] at hm; exact hm

variable (p M) in

def mulP (n : ℕ) : torsionBy ℤ M ((p ^ (n + 1) : ℕ) : ℤ) →+ torsionBy ℤ M ((p ^ n : ℕ) : ℤ) where
  toFun m := ⟨((p : ℕ) : ℤ) • (m : M), smul_mem_torsionBy_of_mem_succ m.2⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add _ _ _)

@[simp] theorem coe_mulP (n : ℕ) (m : torsionBy ℤ M ((p ^ (n + 1) : ℕ) : ℤ)) :
    (mulP p M n m : M) = ((p : ℕ) : ℤ) • (m : M) := rfl

variable (p M) in

def kerMulPEquiv (n : ℕ) : (mulP p M n).ker ≃ torsionBy ℤ M ((p ^ 1 : ℕ) : ℤ) where
  toFun m := ⟨(m.1 : M), mem_torsionBy_one_of_smul_eq_zero (by
    have h := m.2; rw [AddMonoidHom.mem_ker] at h; exact congrArg Subtype.val h)⟩
  invFun m := ⟨⟨(m : M), by
      rw [mem_torsionBy_iff, pow_succ, Nat.cast_mul, mul_smul,
        smul_eq_zero_of_mem_torsionBy_one m.2, smul_zero]⟩,
    by rw [AddMonoidHom.mem_ker]; exact Subtype.ext (smul_eq_zero_of_mem_torsionBy_one m.2)⟩
  left_inv m := rfl
  right_inv m := rfl

noncomputable def liftAux
    (next : (k : ℕ) → torsionBy ℤ M ((p ^ k : ℕ) : ℤ) → torsionBy ℤ M ((p ^ (k + 1) : ℕ) : ℤ))
    (n : ℕ) (m : torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) : (j : ℕ) → torsionBy ℤ M ((p ^ (n + j) : ℕ) : ℤ)
  | 0 => m
  | j + 1 => next (n + j) (liftAux next n m j)

noncomputable def liftFun
    (next : (k : ℕ) → torsionBy ℤ M ((p ^ k : ℕ) : ℤ) → torsionBy ℤ M ((p ^ (k + 1) : ℕ) : ℤ))
    (n : ℕ) (m : torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) (k : ℕ) : M :=
  if n ≤ k then (liftAux next n m (k - n) : M) else ((p ^ (n - k) : ℕ) : ℤ) • (m : M)

theorem liftFun_of_le {next} {n : ℕ} {m : torsionBy ℤ M ((p ^ n : ℕ) : ℤ)} {k : ℕ} (hk : n ≤ k) :
    liftFun next n m k = (liftAux next n m (k - n) : M) := ite_eq_left hk

theorem liftFun_of_lt {next} {n : ℕ} {m : torsionBy ℤ M ((p ^ n : ℕ) : ℤ)} {k : ℕ} (hk : k < n) :
    liftFun next n m k = ((p ^ (n - k) : ℕ) : ℤ) • (m : M) := ite_eq_right (not_le.mpr hk)

theorem coe_liftAux_congr {next} {n : ℕ} {m : torsionBy ℤ M ((p ^ n : ℕ) : ℤ)}
    {j j' : ℕ} (h : j = j') :
    (liftAux next n m j : M) = (liftAux next n m j' : M) := by subst h; rfl

theorem pow_smul_coe_liftAux {next} {n : ℕ} {m : torsionBy ℤ M ((p ^ n : ℕ) : ℤ)} (j : ℕ) {e : ℕ}
    (he : e = n + j) : ((p ^ e : ℕ) : ℤ) • (liftAux next n m j : M) = 0 := by
  subst he; exact (mem_torsionBy_iff _ _).mp (liftAux next n m j).2

theorem liftFun_mem
    {next : (k : ℕ) → torsionBy ℤ M ((p ^ k : ℕ) : ℤ) → torsionBy ℤ M ((p ^ (k + 1) : ℕ) : ℤ)}
    (hnext : ∀ k (m : torsionBy ℤ M ((p ^ k : ℕ) : ℤ)), ((p : ℕ) : ℤ) • (next k m : M) = m)
    (n : ℕ) (m : torsionBy ℤ M ((p ^ n : ℕ) : ℤ)) : liftFun next n m ∈ TateModule p M := by
  intro k
  constructor
  · by_cases hk : n ≤ k
    · rw [liftFun_of_le hk]
      exact pow_smul_coe_liftAux (k - n) (by omega)
    · rw [liftFun_of_lt (not_le.mp hk)]
      exact (mem_torsionBy_iff _ _).mp (pow_smul_mem_torsionBy (not_le.mp hk).le m.2)
  · by_cases hk : n ≤ k
    · rw [liftFun_of_le hk, liftFun_of_le (by omega : n ≤ k + 1),
        coe_liftAux_congr (by omega : k + 1 - n = (k - n) + 1)]
      exact hnext _ _
    · by_cases hk' : n ≤ k + 1
      · have hn : n = k + 1 := by omega
        subst hn
        rw [liftFun_of_le le_rfl, liftFun_of_lt (by omega : k < k + 1),
          coe_liftAux_congr (Nat.sub_self _),
          Nat.add_sub_cancel_left, pow_one]
        rfl
      · rw [liftFun_of_lt (not_le.mp hk'), liftFun_of_lt (not_le.mp hk), smul_smul, ← Nat.cast_mul,
          ← pow_succ', show n - (k + 1) + 1 = n - k by omega]

end TateModule

end Src_DotTwoTatePrimePowerLift

section Src_DotTwoTorsionLevelActionDraft

namespace DotTwoMerel
abbrev LevelTors (A : Type*) [AddCommGroup A] (m : ℕ) := {x : A // m • x = 0}

def levelTorsPerm (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A]
    (m : ℕ) : G →* Equiv.Perm (LevelTors A m) where
  toFun g :=
    { toFun := fun x => ⟨g • x.1, by
        have h : g • (m • x.1) = m • (g • x.1) :=
          map_nsmul (DistribSMul.toAddMonoidHom A g) m x.1
        rw [← h, x.2, smul_zero]⟩
      invFun := fun x => ⟨g⁻¹ • x.1, by
        have h : g⁻¹ • (m • x.1) = m • (g⁻¹ • x.1) :=
          map_nsmul (DistribSMul.toAddMonoidHom A g⁻¹) m x.1
        rw [← h, x.2, smul_zero]⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul g x.1)
      right_inv := fun x => Subtype.ext (smul_inv_smul g x.1) }
  map_one' := Equiv.ext fun x => Subtype.ext (one_smul G x.1)
  map_mul' g h := Equiv.ext fun x => Subtype.ext (mul_smul g h x.1)

private theorem p_pow_action_fixes_torsion_of_first_level
    {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (l : ℕ) (h1 : ∀ (g : G) (x : A), l • x = 0 → g • x = x)
    (n : ℕ) (g : G) (x : A) (hx : l ^ n • x = 0) :
    g ^ (l ^ n) • x = x := by
  induction n generalizing x with
  | zero =>
      have hx₀ : x = 0 := by simpa only [pow_zero, one_nsmul] using hx
      simp only [hx₀, smul_zero]
  | succ n ih =>
      let h := g ^ (l ^ n)
      let t := h • x - x
      have hnx : l ^ n • (l • x) = 0 := by
        rw [← mul_nsmul', ← pow_succ]
        exact hx
      have hfix : h • (l • x) = l • x := ih (l • x) hnx
      have hlt : l • t = 0 := by
        have hm : h • (l • x) = l • (h • x) :=
          map_nsmul (DistribSMul.toAddMonoidHom A h) l x
        change l • (h • x - x) = 0
        rw [nsmul_sub, ← hm, hfix, sub_self]
      have hgt := h1 h t hlt
      have hpw (j : ℕ) : h ^ j • x = x + j • t := by
        induction j with
        | zero => simp only [pow_zero, one_smul, zero_nsmul, add_zero]
        | succ j hj =>
          have hm : h • (j • t) = j • (h • t) :=
            map_nsmul (DistribSMul.toAddMonoidHom A h) j t
          rw [pow_succ', mul_smul, hj, smul_add, hm, hgt, succ_nsmul]
          dsimp [t]
          abel
      rw [pow_succ, pow_mul]
      change h ^ l • x = x
      rw [hpw, hlt, add_zero]

theorem levelTorsPerm_range_isPGroup
    {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (l : ℕ) (h1 : ∀ (g : G) (x : A), l • x = 0 → g • x = x) (n : ℕ) :
    IsPGroup l (levelTorsPerm G A (l ^ n)).range := by
  intro u
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp u.property
  refine ⟨n, Subtype.ext ?_⟩
  change (u : Equiv.Perm (LevelTors A (l ^ n))) ^ (l ^ n) = 1
  rw [← hg, ← map_pow]
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact p_pow_action_fixes_torsion_of_first_level l h1 n g x.1 x.2

private theorem isCyclic_range_of_ker_le
    {G H J : Type*} [Group G] [Group H] [Group J] [IsCyclic H]
    (f : G →* H) (g : G →* J) (h : f.ker ≤ g.ker) : IsCyclic g.range := by
  have hh : f.ker ≤ g.rangeRestrict.ker := by
    simpa only [MonoidHom.ker_rangeRestrict] using h
  let L := QuotientGroup.lift f.ker g.rangeRestrict hh
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨x, rfl⟩ := g.rangeRestrict_surjective y
    exact ⟨QuotientGroup.mk x, rfl⟩
  letI : IsCyclic (G ⧸ f.ker) :=
    (QuotientGroup.quotientKerEquivRange f).isCyclic.mpr inferInstance
  exact isCyclic_of_surjective L hL

theorem levelTorsPerm_range_isCyclic_of_finite_tame_character
    {G I A k : Type*} [Group G] [Group I] [Finite I] [Field k] [AddCommGroup A]
    [DistribMulAction G A] (r : G →* I) (χ : I →* kˣ)
    (l p : ℕ) [Fact p.Prime] (hl : l.Prime) (hlp : l ≠ p)
    (hW : IsPGroup p χ.ker)
    (h1 : ∀ (g : G) (x : A), l • x = 0 → g • x = x) (n : ℕ)
    (hfix : ∀ (g : G), r g = 1 → ∀ x : A, l ^ n • x = 0 → g • x = x) :
    IsCyclic (levelTorsPerm G A (l ^ n)).range := by
  letI : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
  letI : IsCyclic χ.range := isCyclic_of_injective_ringHom
    ((Units.coeHom k).comp χ.range.subtype) (Units.val_injective.comp Subtype.val_injective)
  let c : G →* χ.range := χ.rangeRestrict.comp r
  apply isCyclic_range_of_ker_le c
  intro g hg
  have hχ : χ (r g) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  obtain ⟨a, ha⟩ := hW ⟨r g, MonoidHom.mem_ker.mpr hχ⟩
  have hr : r (g ^ (p ^ a)) = 1 := by
    rw [map_pow]
    exact congrArg Subtype.val ha
  have hcop : l.Coprime (p ^ a) := by
    simpa only [pow_one] using Nat.coprime_pow_primes 1 a hl (Fact.out : p.Prime) hlp
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact smul_eq_self_of_coprime_power_on_torsion g l (p ^ a) hcop (h1 g)
    n x.1 x.2 (hfix (g ^ (p ^ a)) hr x.1 x.2)

end DotTwoMerel

end Src_DotTwoTorsionLevelActionDraft
