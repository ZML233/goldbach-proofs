import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Set
import Conjectures.Erdos.MerelMaximalWeil.M002
import Conjectures.Erdos.MerelMaximalWeil.M003
import Conjectures.Erdos.MerelMaximalWeil.M005
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M016
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M029
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M033

section Src_DotTwoGroupLikePort08

section

namespace SchemeTheory.HopfSubalgebras.ReducedCase

open scoped TensorProduct

universe u v w

namespace InducedStructure

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]

variable (K : Subalgebra k H) [Module.Flat k H] [Module.Flat k ↥K]

abbrev ι : ↥K →ₗ[k] H := K.val.toLinearMap

abbrev ι₂ : ↥K ⊗[k] ↥K →ₗ[k] H ⊗[k] H := TensorProduct.map (ι K) (ι K)

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem ι_injective : Function.Injective (ι K) := Subtype.val_injective

theorem ι₂_injective : Function.Injective (ι₂ K) :=
  TensorProduct.map_injective_of_flat_flat _ _ (ι_injective K) (ι_injective K)

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem ι₂_tmul (a b : ↥K) : ι₂ K (a ⊗ₜ[k] b) = (a : H) ⊗ₜ[k] (b : H) := rfl

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem span_le_range_ι₂ :
    Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b} ≤ LinearMap.range (ι₂ K) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩, rfl⟩

section comul

variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
include hΔ

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem comul_mem_range (x : ↥K) : Coalgebra.comul (R := k) (x : H) ∈ LinearMap.range (ι₂ K) :=
  span_le_range_ι₂ K (hΔ x x.2)

noncomputable def comulLin : ↥K →ₗ[k] ↥K ⊗[k] ↥K :=
  (LinearEquiv.ofInjective (ι₂ K) (ι₂_injective K)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range (ι₂ K)) (Coalgebra.comul ∘ₗ ι K) (comul_mem_range K hΔ)

@[local simp] theorem ι₂_comulLin (x : ↥K) : ι₂ K (comulLin K hΔ x) = Coalgebra.comul (R := k) (x
    : H) := by
  simp only [comulLin, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [← LinearEquiv.ofInjective_apply (ι₂ K) (h := ι₂_injective K), LinearEquiv.apply_symm_apply]
  rfl

end comul

def counitLin : ↥K →ₗ[k] k := Coalgebra.counit ∘ₗ ι K

omit [Module.Flat k H] [Module.Flat k ↥K] in
@[local simp] theorem counitLin_apply (x : ↥K) : counitLin K x = Coalgebra.counit (R := k) (x :
    H) := rfl

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem map_ι₂_ι_rTensor {f : ↥K →ₗ[k] ↥K ⊗[k] ↥K} {F : H →ₗ[k] H ⊗[k] H}
    (hfF : ∀ x, ι₂ K (f x) = F (x : H)) (z : ↥K ⊗[k] ↥K) :
    TensorProduct.map (ι₂ K) (ι K) (LinearMap.rTensor (↥K) f z) = LinearMap.rTensor H F (ι₂ K z)
      := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, hfF]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem map_ι_ι₂_lTensor {f : ↥K →ₗ[k] ↥K ⊗[k] ↥K} {F : H →ₗ[k] H ⊗[k] H}
    (hfF : ∀ x, ι₂ K (f x) = F (x : H)) (z : ↥K ⊗[k] ↥K) :
    TensorProduct.map (ι K) (ι₂ K) (LinearMap.lTensor (↥K) f z) = LinearMap.lTensor H F (ι₂ K z)
      := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, hfF]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem map_ι_ι₂_assoc (w : (↥K ⊗[k] ↥K) ⊗[k] ↥K) :
    TensorProduct.map (ι K) (ι₂ K) (TensorProduct.assoc k _ _ _ w) =
      TensorProduct.assoc k H H H (TensorProduct.map (ι₂ K) (ι K) w) := by
  induction w using TensorProduct.inductionOn with
  | tmul z c =>
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem ι₃_injective : Function.Injective (TensorProduct.map (ι K) (ι₂ K)) :=
  TensorProduct.map_injective_of_flat_flat _ _ (ι_injective K) (ι₂_injective K)

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem lTensor_ι_rTensor_counit (z : ↥K ⊗[k] ↥K) :
    LinearMap.lTensor k (ι K) (LinearMap.rTensor (↥K) (counitLin K) z) =
      LinearMap.rTensor H Coalgebra.counit (ι₂ K z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.map_tmul, counitLin_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem rTensor_ι_lTensor_counit (z : ↥K ⊗[k] ↥K) :
    LinearMap.rTensor k (ι K) (LinearMap.lTensor (↥K) (counitLin K) z) =
      LinearMap.lTensor H Coalgebra.counit (ι₂ K z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.map_tmul, counitLin_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

section structures

variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})

noncomputable abbrev coalgebraStruct : CoalgebraStruct k ↥K where
  comul := comulLin K hΔ
  counit := counitLin K

noncomputable abbrev coalgebra : Coalgebra k ↥K :=
  { coalgebraStruct K hΔ with
    coassoc := by
      apply LinearMap.ext
      intro x
      apply ι₃_injective K
      change TensorProduct.map (ι K) (ι₂ K) (TensorProduct.assoc k _ _ _
          (LinearMap.rTensor (↥K) (comulLin K hΔ) (comulLin K hΔ x))) =
        TensorProduct.map (ι K) (ι₂ K) (LinearMap.lTensor (↥K) (comulLin K hΔ) (comulLin K hΔ x))
      rw [map_ι_ι₂_assoc, map_ι₂_ι_rTensor K (ι₂_comulLin K hΔ), map_ι_ι₂_lTensor K (ι₂_comulLin K
        hΔ),
        ι₂_comulLin, Coalgebra.coassoc_apply]
    rTensor_counit_comp_comul := by
      apply LinearMap.ext
      intro x
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := k) (ι K) (ι_injective K)
      change LinearMap.lTensor k (ι K) (LinearMap.rTensor (↥K) (counitLin K) (comulLin K hΔ x)) =
        LinearMap.lTensor k (ι K) ((1 : k) ⊗ₜ[k] x)
      rw [lTensor_ι_rTensor_counit, ι₂_comulLin, Coalgebra.rTensor_counit_comul]
      rfl
    lTensor_counit_comp_comul := by
      apply LinearMap.ext
      intro x
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := k) (ι K) (ι_injective K)
      change LinearMap.rTensor k (ι K) (LinearMap.lTensor (↥K) (counitLin K) (comulLin K hΔ x)) =
        LinearMap.rTensor k (ι K) (x ⊗ₜ[k] (1 : k))
      rw [rTensor_ι_lTensor_counit, ι₂_comulLin, Coalgebra.lTensor_counit_comul]
      rfl }

end structures

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem ι₂_eq_toLinearMap :
    ι₂ K = (Algebra.TensorProduct.map K.val K.val).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  rfl

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem ι₂_mul (z w : ↥K ⊗[k] ↥K) : ι₂ K (z * w) = ι₂ K z * ι₂ K w := by
  rw [ι₂_eq_toLinearMap]
  exact map_mul (Algebra.TensorProduct.map K.val K.val) z w

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem ι₂_one : ι₂ K 1 = 1 := by
  rw [ι₂_eq_toLinearMap]
  exact map_one (Algebra.TensorProduct.map K.val K.val)

section structures2

variable (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})

theorem comulLin_mul (a b : ↥K) : comulLin K hΔ (a * b) = comulLin K hΔ a * comulLin K hΔ b := by
  apply ι₂_injective K
  rw [ι₂_mul, ι₂_comulLin, ι₂_comulLin, ι₂_comulLin, Subalgebra.coe_mul, Bialgebra.comul_mul]

theorem comulLin_one : comulLin K hΔ 1 = 1 := by
  apply ι₂_injective K
  rw [ι₂_comulLin, ι₂_one, Subalgebra.coe_one, Bialgebra.comul_one]

noncomputable abbrev bialgebra : Bialgebra k ↥K :=
  { coalgebra K hΔ with
    counit_one := by
      change counitLin K 1 = 1
      rw [counitLin_apply, Subalgebra.coe_one, Bialgebra.counit_one]
    mul_compr₂_counit := by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      change counitLin K (a * b) = counitLin K a * counitLin K b
      rw [counitLin_apply, counitLin_apply, counitLin_apply, Subalgebra.coe_mul,
        Bialgebra.counit_mul]
    comul_one := comulLin_one K hΔ
    mul_compr₂_comul := by
      apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
      exact comulLin_mul K hΔ a b }

variable (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)

def antipodeLin : ↥K →ₗ[k] ↥K :=
  LinearMap.codRestrict K.toSubmodule ((HopfAlgebra.antipode k).comp (ι K)) (fun x => hS x x.2)

omit [Module.Flat k H] [Module.Flat k ↥K] in
@[local simp] theorem coe_antipodeLin (x : ↥K) : (antipodeLin K hS x : H) = HopfAlgebra.antipode
    k (x : H) := rfl

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem ι_mul'_rTensor (z : ↥K ⊗[k] ↥K) :
    ι K (LinearMap.mul' k ↥K (LinearMap.rTensor (↥K) (antipodeLin K hS) z)) =
      LinearMap.mul' k H (LinearMap.rTensor H (HopfAlgebra.antipode k) (ι₂ K z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem ι_mul'_lTensor (z : ↥K ⊗[k] ↥K) :
    ι K (LinearMap.mul' k ↥K (LinearMap.lTensor (↥K) (antipodeLin K hS) z)) =
      LinearMap.mul' k H (LinearMap.lTensor H (HopfAlgebra.antipode k) (ι₂ K z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

noncomputable abbrev hopfAlgebra : HopfAlgebra k ↥K :=
  { bialgebra K hΔ with
    antipode := antipodeLin K hS
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext; intro x
      apply ι_injective K
      change ι K (LinearMap.mul' k ↥K (LinearMap.rTensor (↥K) (antipodeLin K hS) (comulLin K hΔ
        x))) =
        ι K (algebraMap k ↥K (counitLin K x))
      rw [ι_mul'_rTensor, ι₂_comulLin, HopfAlgebra.mul_antipode_rTensor_comul_apply,
        counitLin_apply]
      rfl
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext; intro x
      apply ι_injective K
      change ι K (LinearMap.mul' k ↥K (LinearMap.lTensor (↥K) (antipodeLin K hS) (comulLin K hΔ
        x))) =
        ι K (algebraMap k ↥K (counitLin K x))
      rw [ι_mul'_lTensor, ι₂_comulLin, HopfAlgebra.mul_antipode_lTensor_comul_apply,
        counitLin_apply]
      rfl }

theorem val_comul (x : ↥K) :
    let : HopfAlgebra k ↥K := hopfAlgebra K hΔ hS
    Coalgebra.comul (R := k) (x : H) =
      TensorProduct.map (IsScalarTower.toAlgHom k ↥K H).toLinearMap (IsScalarTower.toAlgHom k ↥K
        H).toLinearMap
        (Coalgebra.comul (R := k) x) := by
  intro sharedOwner1
  change Coalgebra.comul (R := k) (x : H) = TensorProduct.map _ _ (comulLin K hΔ x)
  rw [← ι₂_comulLin K hΔ x]
  rfl

theorem val_counit (x : ↥K) :
    letI : HopfAlgebra k ↥K := hopfAlgebra K hΔ hS
    Coalgebra.counit (R := k) (x : H) = Coalgebra.counit (R := k) x := rfl

theorem val_antipode (x : ↥K) :
    letI : HopfAlgebra k ↥K := hopfAlgebra K hΔ hS
    ((HopfAlgebra.antipode k x : ↥K) : H) = HopfAlgebra.antipode k (x : H) := rfl

omit [Module.Flat k H] [Module.Flat k ↥K] in
theorem algebraMap_injective : Function.Injective (algebraMap ↥K H) := Subtype.val_injective

end structures2

end InducedStructure

namespace Translations

private abbrev localizationModule {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (P : Ideal B) [P.IsPrime] : Module A (Localization.AtPrime P) :=
  inferInstance

theorem flat_transport {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (σ : A ≃+* A) (e : B ≃+* B) (hcompat : ∀ a, e (algebraMap A B a) = algebraMap A B (σ a))
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (hQP : ∀ x, x ∈ Q ↔ e x ∈ P)
    (hP : Module.Flat A (Localization.AtPrime P)) : Module.Flat A (Localization.AtPrime Q) := by
  have hmapS : Submonoid.map e.toMonoidHom Q.primeCompl = P.primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun h => hx ((hQP x).mpr h)
    · intro hy
      refine ⟨e.symm y, fun h => hy ?_, ?_⟩
      · have := (hQP (e.symm y)).mp h
        simpa only [RingEquiv.apply_symm_apply] using this
      · exact e.apply_symm_apply y
  let eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime P :=
    IsLocalization.ringEquivOfRingEquiv (M := Q.primeCompl) (T := P.primeCompl)
      (Localization.AtPrime Q) (Localization.AtPrime P) e hmapS
  have hsq : ∀ x : A, eLoc (algebraMap A (Localization.AtPrime Q) x) =
      algebraMap A (Localization.AtPrime P) (σ x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime Q),
      IsScalarTower.algebraMap_apply A B (Localization.AtPrime P),
      IsLocalization.ringEquivOfRingEquiv_eq, hcompat]
  have hflatP : (algebraMap A (Localization.AtPrime P)).Flat := RingHom.flat_algebraMap_iff.mpr hP
  have hcomp : algebraMap A (Localization.AtPrime Q) =
      (eLoc.symm.toRingHom.comp (algebraMap A (Localization.AtPrime P))).comp (σ : A →+* A) := by
    apply RingHom.ext
    intro x
    change algebraMap A (Localization.AtPrime Q) x = eLoc.symm (algebraMap A (Localization.AtPrime
      P) (σ x))
    rw [← hsq, RingEquiv.symm_apply_apply]
  rw [← RingHom.flat_algebraMap_iff, hcomp]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective σ.bijective)
    (RingHom.Flat.comp hflatP (RingHom.Flat.of_bijective eLoc.symm.bijective))

theorem exists_flat_localization_atPrime_of_isReduced_of_injective
    (K : Type v) [CommRing K] [IsReduced K]
    (H : Type w) [CommRing H] [Nontrivial H] [Algebra K H] (hinj : Function.Injective (algebraMap
      K H)) :
    ∃ Q : PrimeSpectrum H, Module.Flat K (Localization.AtPrime Q.asIdeal) := by
  classical
  have : Nontrivial K := (algebraMap K H).domain_nontrivial
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal K)) bot_ne_top
  have hp' : p ∈ minimalPrimes K := hp
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hinj p hp'
  have : p.IsPrime := hp.1.1
  have : Q.IsPrime := hQ
  refine ⟨⟨Q, hQ⟩, ?_⟩
  let Kp := Localization.AtPrime p
  have : Ring.KrullDimLE 0 Kp := Ring.KrullDimLE.of_isLocalization p hp' Kp
  have : IsReduced Kp := inferInstance
  have hfield : IsField Kp := Ring.KrullDimLE.isField_of_isReduced
  let : Field Kp := hfield.toField
  let φ : Kp →+* Localization.AtPrime Q := Localization.localRingHom p Q (algebraMap K H) hQp.symm
  let : Algebra Kp (Localization.AtPrime Q) := φ.toAlgebra
  have : IsScalarTower K Kp (Localization.AtPrime Q) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap K (Localization.AtPrime Q) x = φ (algebraMap K Kp x)
    rw [Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply K H (Localization.AtPrime
      Q)]
  have : Module.Flat K Kp := IsLocalization.flat Kp p.primeCompl
  have : Module.Flat Kp (Localization.AtPrime Q) := inferInstance
  exact Module.Flat.trans K Kp (Localization.AtPrime Q)

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

theorem exists_algHom_ker_eq [IsAlgClosed k] [Algebra.FiniteType k H]
    (M : Ideal H) [hM : M.IsMaximal] :
    ∃ x : H →ₐ[k] k, RingHom.ker x = M := by
  let : Field (H ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite k (H ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (H ⧸ M)
  have : Algebra.IsIntegral k (H ⧸ M) := inferInstance
  let e : k ≃ₐ[k] (H ⧸ M) :=
    AlgEquiv.ofBijective (Algebra.ofId k (H ⧸ M)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M), ?_⟩
  ext h
  simp only [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [show (e.symm.toAlgHom (Ideal.Quotient.mk M h) = 0) ↔ (Ideal.Quotient.mk M h = 0) from
    ⟨fun h0 => by
      exact e.symm.injective (h0.trans (map_zero e.symm).symm),
      fun h0 => by rw [h0, map_zero]⟩]
  exact Ideal.Quotient.eq_zero_iff_mem

noncomputable def τ (g : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    ((Algebra.TensorProduct.map g (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H))

theorem τ_spec (g : H →ₐ[k] k) (h : H) :
    τ g h = Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map g (AlgHom.id k H)
      (Coalgebra.comul h)) := rfl

end Translations

end SchemeTheory.HopfSubalgebras.ReducedCase

open scoped TensorProduct

universe u v w

open SchemeTheory.HopfSubalgebras.ReducedCase in
open SchemeTheory.HopfSubalgebras.ReducedCase.Translations in
theorem HopfAlgebra.faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [CommRing H] [HopfAlgebra k H]
      [Algebra.FiniteType k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (hfg : K.FG) [IsReduced ↥K] :
    Module.FaithfullyFlat ↥K H := by
  classical
  let hK : HopfAlgebra k ↥K := InducedStructure.hopfAlgebra K hΔ hS
  have : Algebra.FiniteType k ↥K := (Subalgebra.fg_iff_finiteType K).mp hfg
  have : IsNoetherianRing ↥K := Algebra.FiniteType.isNoetherianRing k ↥K
  have : Algebra.FiniteType ↥K H := Algebra.FiniteType.of_restrictScalars_finiteType k ↥K H
  have : IsJacobsonRing H := isJacobsonRing_of_finiteType (A := k) (B := H)
  have hinj : Function.Injective (algebraMap ↥K H) := Subtype.val_injective
  have hH : Nontrivial H := Bialgebra.nontrivial k
  let localizationModules (P : Ideal H) [P.IsPrime] : Module ↥K (Localization.AtPrime P) :=
    localizationModule (A := ↥K) P
  obtain ⟨hτbij, hτmem, hτtrans⟩ :=
    HopfAlgebra.bijective_translate_and_map_mem_and_exists_comp_translate_eq (k := k) (H := H) τ
      τ_spec
  let τK : (↥K →ₐ[k] k) → (↥K →ₐ[k] ↥K) := fun g =>
    (Algebra.TensorProduct.lid k ↥K).toAlgHom.comp
      ((Algebra.TensorProduct.map g (AlgHom.id k ↥K)).comp (Bialgebra.comulAlgHom k ↥K))
  obtain ⟨hτKbij, -, -⟩ :=
    HopfAlgebra.bijective_translate_and_map_mem_and_exists_comp_translate_eq (k := k) (H := ↥K) τK
      (fun g h => rfl)
  have hτK : ∀ (g : H →ₐ[k] k) (x : ↥K), ((τK (g.comp K.val) x : ↥K) : H) = τ g x := by
    intro g x
    change ((Algebra.TensorProduct.lid k ↥K (Algebra.TensorProduct.map (g.comp K.val) (AlgHom.id k
      ↥K)
      (Coalgebra.comul (R := k) x)) : ↥K) : H) =
      Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map g (AlgHom.id k H) (Coalgebra.comul
        (R := k) (x : H)))
    rw [InducedStructure.val_comul K hΔ hS x]
    induction (Coalgebra.comul (R := k) x) using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul,
        TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.coe_id, id_eq,
          IsScalarTower.coe_toAlgHom',
        Subalgebra.coe_smul]
      rfl
    | add a b ha hb =>
      simp only [map_add, Subalgebra.coe_add, ha, hb]
  have hUopen : IsOpen {Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)} :=
    Module.Flat.isOpen_setOf_flat_localization_atPrime (A := ↥K) (B := H)
  have hUne : ({Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)}).Nonempty
    := by
    obtain ⟨Q, hQ⟩ := exists_flat_localization_atPrime_of_isReduced_of_injective ↥K H hinj
    exact ⟨Q, hQ⟩
  have hUtrans : ∀ P Q : PrimeSpectrum H, P.asIdeal.IsMaximal → Q.asIdeal.IsMaximal →
      P ∈ {Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)} → Q ∈ {Q :
        PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)} := by
    intro P Q hP hQ hPU
    have : P.asIdeal.IsMaximal := hP
    have : Q.asIdeal.IsMaximal := hQ
    obtain ⟨xP, hxP⟩ := exists_algHom_ker_eq (k := k) P.asIdeal
    obtain ⟨xQ, hxQ⟩ := exists_algHom_ker_eq (k := k) Q.asIdeal
    obtain ⟨g, hg⟩ := hτtrans xP xQ
    let e : H ≃ₐ[k] H := AlgEquiv.ofBijective (τ g) (hτbij g)
    have he : ∀ h, e h = τ g h := fun _ => rfl
    have hQP : ∀ x : H, x ∈ Q.asIdeal ↔ e x ∈ P.asIdeal := by
      intro x
      rw [← hxQ, ← hxP, hg, RingHom.mem_ker, RingHom.mem_ker, he]
      rfl
    let σ : ↥K ≃ₐ[k] ↥K := AlgEquiv.ofBijective (τK (g.comp K.val)) (hτKbij _)
    have hσ : ∀ x : ↥K, ((σ x : ↥K) : H) = e x := fun x => hτK g x
    have hPU' : Module.Flat ↥K (Localization.AtPrime P.asIdeal) := hPU
    have : P.asIdeal.IsPrime := hP.isPrime
    have : Q.asIdeal.IsPrime := hQ.isPrime
    exact flat_transport (A := ↥K) (B := H) σ.toRingEquiv e.toRingEquiv (fun a => (hσ a).symm)
      P.asIdeal Q.asIdeal hQP hPU'
  have hU : {Q : PrimeSpectrum H | Module.Flat ↥K (Localization.AtPrime Q.asIdeal)} = Set.univ :=
    PrimeSpectrum.eq_univ_of_isOpen_of_nonempty_of_forall_isMaximal _ hUopen hUne hUtrans
  have hflat : Module.Flat ↥K H := by
    apply Module.flat_of_isLocalized_maximal H H (fun P _ => Localization.AtPrime P)
      (fun P _ => Algebra.linearMap H (Localization.AtPrime P))
    intro P hP
    have hmem : (⟨P, hP.isPrime⟩ : PrimeSpectrum H) ∈ {Q : PrimeSpectrum H | Module.Flat ↥K
      (Localization.AtPrime Q.asIdeal)} := by
      rw [hU]; trivial
    exact hmem
  exact HopfAlgebra.faithfullyFlat_of_flat_of_injective_of_isAlgClosed ↥K H hinj
    (fun x => InducedStructure.val_comul K hΔ hS x) (fun x => InducedStructure.val_counit K hΔ hS x)

end

section

namespace SchemeTheory.HopfSubalgebras.FiniteGeneration

open scoped TensorProduct

universe u v

namespace TensorSpans

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

def spanTmul (A B : Submodule k H) : Submodule k (H ⊗[k] H) :=
  Submodule.span k {t : H ⊗[k] H | ∃ a ∈ A, ∃ b ∈ B, t = a ⊗ₜ[k] b}

theorem spanTmul_def (A B : Submodule k H) :
    spanTmul A B = Submodule.span k {t : H ⊗[k] H | ∃ a ∈ A, ∃ b ∈ B, t = a ⊗ₜ[k] b} := rfl

theorem spanTmul_mono {A A' B B' : Submodule k H} (hA : A ≤ A') (hB : B ≤ B') : spanTmul A B ≤
    spanTmul A' B' :=
  Submodule.span_mono fun _ ⟨a, ha, b, hb, hs⟩ => ⟨a, hA ha, b, hB hb, hs⟩

theorem tmul_mem_spanTmul {A B : Submodule k H} {a b : H} (ha : a ∈ A) (hb : b ∈ B) : a ⊗ₜ[k] b ∈
    spanTmul A B :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem map_comm_mem_spanTmul (A B : Submodule k H) (t : H ⊗[k] H) (ht : t ∈ spanTmul A B) :
    TensorProduct.comm k H H (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) t)
      ∈ spanTmul (B.map (HopfAlgebra.antipode k (A := H))) (A.map (HopfAlgebra.antipode k (A :=
        H))) := by
  induction ht using Submodule.span_induction with
  | mem s hs =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hs
      rw [TensorProduct.map_tmul, TensorProduct.comm_tmul]
      exact tmul_mem_spanTmul (Submodule.mem_map_of_mem hb) (Submodule.mem_map_of_mem ha)
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add s t _ _ hs ht => rw [map_add, map_add]; exact Submodule.add_mem _ hs ht
  | smul r s _ hs => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hs

theorem mul_mem_spanTmul (A : Subalgebra k H) {x y : H ⊗[k] H}
    (hx : x ∈ spanTmul A.toSubmodule A.toSubmodule) (hy : y ∈ spanTmul A.toSubmodule
      A.toSubmodule) :
    x * y ∈ spanTmul A.toSubmodule A.toSubmodule := by
  induction hx using Submodule.span_induction generalizing y with
  | mem s hs =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hs
      induction hy using Submodule.span_induction with
      | mem t ht =>
          obtain ⟨a', ha', b', hb', rfl⟩ := ht
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact tmul_mem_spanTmul (A.mul_mem ha ha') (A.mul_mem hb hb')
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add t t' _ _ ht ht' => rw [mul_add]; exact Submodule.add_mem _ ht ht'
      | smul r t _ ht => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ht
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add s s' _ _ hs hs' => rw [add_mul]; exact Submodule.add_mem _ (hs hy) (hs' hy)
  | smul r s _ hs => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (hs hy)

end TensorSpans

end SchemeTheory.HopfSubalgebras.FiniteGeneration

open scoped TensorProduct

universe u v

open SchemeTheory.HopfSubalgebras.FiniteGeneration in
open SchemeTheory.HopfSubalgebras.FiniteGeneration.TensorSpans in
theorem HopfAlgebra.exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)
    (s : Finset H) (hs : (↑s : Set H) ⊆ K) :
    ∃ K₀ : Subalgebra k H, K₀ ≤ K ∧ K₀.FG ∧ (↑s : Set H) ⊆ K₀ ∧
      (∀ x ∈ K₀, Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K₀, ∃ b ∈ K₀, t = a ⊗ₜ[k] b}) ∧
      (∀ x ∈ K₀, HopfAlgebra.antipode k x ∈ K₀) := by
  classical
  have hK' : ∀ x ∈ K.toSubmodule, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K.toSubmodule, ∃ b ∈ K.toSubmodule, t = a ⊗ₜ[k] b} :=
        hΔ
  have hloc : ∀ x : ↥s, ∃ D : Submodule k H, D ≤ K.toSubmodule ∧ FiniteDimensional k ↥D ∧ (x : H)
    ∈ D ∧
      ∀ y ∈ D, Coalgebra.comul (R := k) y ∈ spanTmul D D :=
    fun x => Coalgebra.exists_finiteDimensional_le_comul_mem_span K.toSubmodule hK' x (hs x.2)
  choose Dx hDxK hDxfin hxDx hΔDx using hloc
  let D : Submodule k H := ⨆ x : ↥s, Dx x
  have hDK : D ≤ K.toSubmodule := iSup_le hDxK
  have : FiniteDimensional k ↥D := Submodule.finiteDimensional_iSup _
  have hsD : ∀ x ∈ s, x ∈ D := fun x hx => (le_iSup Dx ⟨x, hx⟩) (hxDx ⟨x, hx⟩)
  have hΔD : ∀ y ∈ D, Coalgebra.comul (R := k) y ∈ spanTmul D D := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem x y hy => exact spanTmul_mono (le_iSup Dx x) (le_iSup Dx x) (hΔDx x y hy)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  let SD : Submodule k H := D.map (HopfAlgebra.antipode k (A := H))
  let D' : Submodule k H := D ⊔ SD
  have hD'K : D' ≤ K.toSubmodule := by
    refine sup_le hDK ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hS z (hDK hz)
  have : FiniteDimensional k ↥D' := Submodule.finiteDimensional_sup D SD
  have hΔSD : ∀ y ∈ SD, Coalgebra.comul (R := k) y ∈ spanTmul SD SD := by
    rintro _ ⟨z, hz, rfl⟩
    rw [HopfAlgebra.comul_antipode]
    exact map_comm_mem_spanTmul D D _ (hΔD z hz)
  have hΔD' : ∀ y ∈ D', Coalgebra.comul (R := k) y ∈ spanTmul D' D' := by
    intro y hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.add_mem _ (spanTmul_mono le_sup_left le_sup_left (hΔD y₁ hy₁))
      (spanTmul_mono le_sup_right le_sup_right (hΔSD y₂ hy₂))
  have hSD' : ∀ y ∈ D', HopfAlgebra.antipode k y ∈ D' := by
    intro y hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hy₁)) ?_
    obtain ⟨z, hz, rfl⟩ := hy₂
    rw [HopfAlgebra.antipode_antipode]
    exact Submodule.mem_sup_left hz
  obtain ⟨tfin, htfin⟩ := (Submodule.fg_iff_finiteDimensional D').mpr inferInstance
  let K₀ : Subalgebra k H := Algebra.adjoin k (D' : Set H)
  have hK₀t : K₀ = Algebra.adjoin k (↑tfin : Set H) := by
    change Algebra.adjoin k (D' : Set H) = _
    rw [← htfin, Algebra.adjoin_span]
  have hD'K₀ : (D' : Set H) ⊆ K₀ := Algebra.subset_adjoin
  have hΔK₀ : ∀ x ∈ K₀, Coalgebra.comul (R := k) x ∈ spanTmul K₀.toSubmodule K₀.toSubmodule := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
        exact spanTmul_mono (fun z hz => hD'K₀ hz) (fun z hz => hD'K₀ hz) (hΔD' y hy)
    | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one]
        exact Submodule.smul_mem _ _ (tmul_mem_spanTmul K₀.one_mem K₀.one_mem)
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | mul y z _ _ hy hz => rw [Bialgebra.comul_mul]; exact mul_mem_spanTmul K₀ hy hz
  have hSK₀ : ∀ x ∈ K₀, HopfAlgebra.antipode k x ∈ K₀ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact hD'K₀ (hSD' y hy)
    | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
        exact K₀.smul_mem K₀.one_mem r
    | add y z _ _ hy hz => rw [map_add]; exact K₀.add_mem hy hz
    | mul y z _ _ hy hz => rw [HopfAlgebra.antipode_mul_antidistrib]; exact K₀.mul_mem hz hy
  refine ⟨K₀, ?_, ⟨tfin, hK₀t.symm⟩, fun x hx => hD'K₀ (Submodule.mem_sup_left (hsD x hx)), hΔK₀,
    hSK₀⟩
  exact Algebra.adjoin_le fun y hy => hD'K hy

end

section

namespace SchemeTheory.HopfSubalgebras.PerfectFieldCase

open scoped TensorProduct

universe u v

namespace ScalarDescent

theorem codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong (fun {R S} [CommRing R] [CommRing S] => RingHom.FaithfullyFlat (R :=
      R) (S := S))
      (fun {R S} [CommRing R] [CommRing S] => RingHom.FaithfullyFlat (R := R) (S := S)) := by
  refine RingHom.CodescendsAlong.mk _ RingHom.FaithfullyFlat.respectsIso ?_
  intro R S T _ _ _ _ _ hRS hST
  rw [RingHom.faithfullyFlat_algebraMap_iff] at hRS hST ⊢
  exact
AbelianVarieties.NOSProofs.BaseChangeFlatDescent.S17Ta.faithfullyFlat_of_faithfullyFlat_baseChange
      R S T

end ScalarDescent

end SchemeTheory.HopfSubalgebras.PerfectFieldCase

open scoped TensorProduct

universe u v

open SchemeTheory.HopfSubalgebras.PerfectFieldCase in
open SchemeTheory.HopfSubalgebras.PerfectFieldCase.ScalarDescent in
set_option synthInstance.maxHeartbeats 120000 in
theorem HopfAlgebra.faithfullyFlat_subalgebra_of_forall_isReduced_of_perfectField
    {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hred : ∀ K' : Subalgebra k H,
      (∀ x ∈ K', Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K', ∃ b ∈ K', t = a ⊗ₜ[k] b}) →
      (∀ x ∈ K', HopfAlgebra.antipode k x ∈ K') → K'.FG → IsReduced ↥K' →
      Module.FaithfullyFlat ↥K' H)
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) (hfg : K.FG) :
    Module.FaithfullyFlat ↥K H := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨r, K', hK'K, hK'fg, hK'red, hK'set, hΔ', hS'⟩ :=
    HopfAlgebra.exists_subalgebra_pow_char_pow_isReduced p K hΔ hS hfg
  have : IsReduced ↥K' := hK'red
  have hffK' : Module.FaithfullyFlat ↥K' H := hred K' hΔ' hS' hK'fg hK'red
  have hpowK' : ∀ x ∈ K, x ^ p ^ r ∈ K' := fun x hx => by
    change x ^ p ^ r ∈ (K' : Set H)
    rw [hK'set]; exact ⟨x, hx, rfl⟩
  let : Algebra ↥K' ↥K := (Subalgebra.inclusion hK'K).toAlgebra
  have : IsScalarTower ↥K' ↥K H := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  obtain ⟨Hb, _, _, πc, hπsurj, hker, hcounit, hanti, hsub⟩ :=
    HopfAlgebra.exists_hopfAlgebra_surjective_ker_eq_span_of_comul_mem_span_of_antipode_mem K' hΔ'
      hS'
  obtain ⟨hΔb, hSb⟩ := hsub K hΔ hS
  let π : H →ₐ[k] Hb := (πc : H →ₐ[k] Hb)
  have hπsurj' : Function.Surjective π := hπsurj
  have hkerπ : RingHom.ker π = Ideal.span {x : H | x ∈ K' ∧ Coalgebra.counit (R := k) x = 0} := hker
  have hnil : IsNilpotent (RingHom.ker ((Bialgebra.counitAlgHom k Hb).comp (K.map π).val)) := by
    have hKfg : (K.map π).FG := hfg.map π
    have hKft : Algebra.FiniteType k ↥(K.map π) := (Subalgebra.fg_iff_finiteType _).mp hKfg
    have : IsNoetherianRing ↥(K.map π) := Algebra.FiniteType.isNoetherianRing k ↥(K.map π)
    refine (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr ?_
    intro y hy
    rw [RingHom.mem_ker] at hy
    have hy' : Coalgebra.counit (R := k) (y : Hb) = 0 := hy
    obtain ⟨x, hxK, hxy⟩ := Subalgebra.mem_map.mp y.2
    have hcx : Coalgebra.counit (R := k) x = 0 := by
      rw [← hcounit x]
      change Coalgebra.counit (R := k) (π x) = 0
      rw [hxy]
      exact hy'
    have hmem : x ^ p ^ r ∈ RingHom.ker π := by
      rw [hkerπ]
      refine Ideal.subset_span ⟨hpowK' x hxK, ?_⟩
      change Bialgebra.counitAlgHom k H (x ^ p ^ r) = 0
      rw [map_pow, show Bialgebra.counitAlgHom k H x = Coalgebra.counit x from rfl, hcx,
        zero_pow (pow_ne_zero _ hp.ne_zero)]
    rw [mem_nilradical]
    refine ⟨p ^ r, Subtype.ext ?_⟩
    rw [Subalgebra.coe_pow, Subalgebra.coe_zero, ← hxy, ← map_pow]
    exact RingHom.mem_ker.mp hmem
  have hfree : Module.Free ↥(K.map π) Hb := HopfAlgebra.free_subalgebra_of_isNilpotent_ker_counit
    (K.map π) hΔb hSb hnil
  have hsq := HopfAlgebra.faithfullyFlat_map_toAlgHom_tensor_of_free_map_of_ker_eq_span K' K hΔ'
    hΔ Hb π hπsurj' hkerπ
  have : Module.FaithfullyFlat ↥K (↥K ⊗[↥K'] H) := inferInstance
  have hQS : (algebraMap ↥K (↥K ⊗[↥K'] H)).FaithfullyFlat :=
    (RingHom.faithfullyFlat_algebraMap_iff).mpr inferInstance
  let e : (↥K ⊗[↥K'] H) ⊗[↥K] H ≃ₐ[↥K] H ⊗[↥K'] H :=
    (Algebra.TensorProduct.comm ↥K (↥K ⊗[↥K'] H) H).trans (Algebra.TensorProduct.cancelBaseChange
      ↥K' ↥K ↥K H H)
  have he : ∀ s : ↥K ⊗[↥K'] H, e (s ⊗ₜ[↥K] (1 : H))
      = Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H) s := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a h =>
        change Algebra.TensorProduct.cancelBaseChange ↥K' ↥K ↥K H H
          (Algebra.TensorProduct.comm ↥K (↥K ⊗[↥K'] H) H ((a ⊗ₜ[↥K'] h) ⊗ₜ[↥K] (1 : H))) = _
        rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.toAlgHom_apply,
            Algebra.smul_def, mul_one]
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  refine (RingHom.faithfullyFlat_algebraMap_iff).mp
    (RingHom.CodescendsAlong.algebraMap_tensorProduct _ ↥K (↥K ⊗[↥K'] H) H
      codescendsAlong_faithfullyFlat hQS ?_)
  have h1 := @(RingHom.FaithfullyFlat.respectsIso).1 (↥K ⊗[↥K'] H) (H ⊗[↥K'] H) ((↥K ⊗[↥K'] H)
    ⊗[↥K] H)
    _ _ _ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H)).toRingHom
    e.symm.toRingEquiv hsq
  have hEq : e.symm.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H)).toRingHom
      = algebraMap (↥K ⊗[↥K'] H) ((↥K ⊗[↥K'] H) ⊗[↥K] H) := by
    apply RingHom.ext
    intro s
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    change e.symm (Algebra.TensorProduct.map (IsScalarTower.toAlgHom ↥K' ↥K H) (AlgHom.id ↥K' H)
      s) = s ⊗ₜ[↥K] 1
    rw [← he, AlgEquiv.symm_apply_apply]
  rw [hEq] at h1
  exact h1

end

section

namespace SchemeTheory.HopfSubalgebras.FaithfulFlatness

open scoped TensorProduct

universe u v w

namespace Descent

abbrev ΔStable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H) : Prop :=
  ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
    Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}

abbrev SStable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H) : Prop :=
  ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K

theorem algClosed_case {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [CommRing H]
    [HopfAlgebra k H]
    [Algebra.FiniteType k H] (K : Subalgebra k H) (hΔ : ΔStable K) (hS : SStable K) :
    Module.FaithfullyFlat ↥K H := by
  classical
  have key : ∀ K₀ : Subalgebra k H,
      ΔStable K₀ → SStable K₀ → K₀.FG → Module.FaithfullyFlat ↥K₀ H := by
    intro K₀ hΔ₀ hS₀ hfg
    obtain ⟨p, hp⟩ := CharP.exists k
    rcases CharP.char_is_prime_or_zero k p with hpr | rfl
    · have : Fact p.Prime := ⟨hpr⟩
      exact HopfAlgebra.faithfullyFlat_subalgebra_of_forall_isReduced_of_perfectField p
        (fun K' hΔ' hS' hfg' _ =>
          HopfAlgebra.faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed K' hΔ' hS' hfg')
        K₀ hΔ₀ hS₀ hfg
    · have : CharZero k := CharP.charP_to_charZero k
      have : IsReduced H := HopfAlgebra.isReduced_of_finiteType_of_charZero k H
      have : IsReduced ↥K₀ := isReduced_of_injective K₀.val Subtype.val_injective
      exact HopfAlgebra.faithfullyFlat_subalgebra_of_isReduced_of_fg_of_isAlgClosed K₀ hΔ₀ hS₀ hfg
  let ι := {K₀ : Subalgebra k H // K₀ ≤ K ∧ K₀.FG ∧ ΔStable K₀ ∧ SStable K₀}
  have hex : ∀ s : Finset H, (↑s : Set H) ⊆ K → ∃ i : ι, (↑s : Set H) ⊆ i.1 := by
    intro s hs
    obtain ⟨K₀, hle, hfg, hsub, hΔ₀, hS₀⟩ :=
      HopfAlgebra.exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset K hΔ hS s hs
    exact ⟨⟨K₀, hle, hfg, hΔ₀, hS₀⟩, hsub⟩
  have : Nonempty ι := by
    obtain ⟨i, -⟩ := hex ∅ (by rw [Finset.coe_empty]; exact Set.empty_subset _)
    exact ⟨i⟩
  refine Subalgebra.faithfullyFlat_of_directed_of_forall_faithfullyFlat K (fun i : ι => i.1) ?_
    (fun i => i.2.1)
    ?_ (fun i => key i.1 i.2.2.2.1 i.2.2.2.2 i.2.2.1)
  · intro i j
    obtain ⟨sᵢ, hsᵢ⟩ := i.2.2.1
    obtain ⟨sⱼ, hsⱼ⟩ := j.2.2.1
    have hsub : (↑(sᵢ ∪ sⱼ) : Set H) ⊆ K := by
      rw [Finset.coe_union]
      refine Set.union_subset ?_ ?_
      · exact (Algebra.subset_adjoin.trans (le_of_eq hsᵢ : Algebra.adjoin k ↑sᵢ ≤ i.1)).trans i.2.1
      · exact (Algebra.subset_adjoin.trans (le_of_eq hsⱼ : Algebra.adjoin k ↑sⱼ ≤ j.1)).trans j.2.1
    obtain ⟨m, hm⟩ := hex (sᵢ ∪ sⱼ) hsub
    refine ⟨m, ?_, ?_⟩
    · change i.1 ≤ m.1
      rw [← hsᵢ]
      exact Algebra.adjoin_le ((Finset.coe_subset.mpr Finset.subset_union_left).trans hm)
    · change j.1 ≤ m.1
      rw [← hsⱼ]
      exact Algebra.adjoin_le ((Finset.coe_subset.mpr Finset.subset_union_right).trans hm)
  · intro x hx
    obtain ⟨i, hi⟩ := hex {x} (by
      intro y hy
      have hyx : y = x := Finset.mem_singleton.mp hy
      subst y
      exact hx)
    exact ⟨i, hi (Finset.mem_singleton_self x)⟩

theorem stable_range {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (K : Subalgebra k H) (hΔ : ΔStable K) (hS : SStable K) (k' : Type w) [Field k'] [Algebra k k'] :
    ΔStable ((Algebra.TensorProduct.map (AlgHom.id k' k') K.val).range) ∧
      SStable ((Algebra.TensorProduct.map (AlgHom.id k' k') K.val).range) := by
  classical
  set φ := Algebra.TensorProduct.map (AlgHom.id k' k') K.val with hφ
  have hφ_tmul : ∀ (c : k') (y : ↥K), φ (c ⊗ₜ[k] y) = c ⊗ₜ[k] (y : H) := fun c y => by
    rw [hφ, Algebra.TensorProduct.map_tmul]; rfl
  have hmem : ∀ (c : k') (y : H), y ∈ K → c ⊗ₜ[k] y ∈ φ.range := fun c y hy =>
    ⟨c ⊗ₜ[k] ⟨y, hy⟩, hφ_tmul c ⟨y, hy⟩⟩
  set P : Submodule k' ((k' ⊗[k] H) ⊗[k'] (k' ⊗[k] H)) :=
    Submodule.span k' {t | ∃ a ∈ φ.range, ∃ b ∈ φ.range, t = a ⊗ₜ[k'] b} with hP
  constructor
  · rintro _ ⟨t, rfl⟩
    change Coalgebra.comul (R := k') (φ t) ∈ P
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact P.add_mem hx hy
    | tmul c y =>
        rw [hφ_tmul, TensorProduct.comul_tmul, CommSemiring.comul_apply]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (hΔ (y : H) y.2)
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
          exact Submodule.subset_span ⟨_, hmem 1 a ha, _, hmem c b hb, rfl⟩
        · rw [TensorProduct.tmul_zero, map_zero]; exact P.zero_mem
        · intro z₁ z₂ _ _ h₁ h₂
          rw [TensorProduct.tmul_add, map_add]; exact P.add_mem h₁ h₂
        · intro r z _ hz
          rw [TensorProduct.tmul_smul, ← algebraMap_smul k' r, LinearEquiv.map_smul]
          exact P.smul_mem _ hz
  · rintro _ ⟨t, rfl⟩
    change HopfAlgebra.antipode k' (φ t) ∈ φ.range
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add]; exact Subalgebra.add_mem _ hx hy
    | tmul c y =>
        rw [hφ_tmul, TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul,
          CommSemiring.antipode_eq_id, LinearMap.id_apply]
        exact hmem c _ (hS (y : H) y.2)

end Descent

end SchemeTheory.HopfSubalgebras.FaithfulFlatness

open scoped TensorProduct

universe u v w

open SchemeTheory.HopfSubalgebras.FaithfulFlatness in
open SchemeTheory.HopfSubalgebras.FaithfulFlatness.Descent in
theorem HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (K : Subalgebra k H)
    (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K) :
    Module.FaithfullyFlat ↥K H := by
  obtain ⟨hΔ', hS'⟩ := stable_range K hΔ hS (AlgebraicClosure k)
  exact Subalgebra.faithfullyFlat_of_faithfullyFlat_range_baseChange K (AlgebraicClosure k)
    (algClosed_case _ hΔ' hS')

end

end Src_DotTwoGroupLikePort08

section Src_DotTwoNeronPort031

section

namespace AbelianVarieties.NOSProofs.SmoothSpecialization

open TensorProduct KaehlerDifferential

universe u

namespace JacobianCriterion

theorem finrank_tensor_kaehler_eq_finrank_range_add
    {R P S : Type u} [CommRing R] [CommRing P] [CommRing S]
    [Algebra R P] [Algebra P S] [Algebra R S] [IsScalarTower R P S]
    (hsurj : Function.Surjective (algebraMap P S)) [Module.Finite P Ω[P⁄R]]
    (k : Type u) [Field k] [Algebra S k] [Algebra P k] [IsScalarTower P S k] :
    Module.finrank k (k ⊗[P] Ω[P⁄R]) =
      Module.finrank k (LinearMap.range (cotangentComplexBaseChange R S P k)) +
        Module.finrank k (k ⊗[S] Ω[S⁄R]) := by
  let P' : Algebra.Extension R S := { Ring := P, σ := _, algebraMap_σ := Function.surjInv_eq hsurj }
  have hex : Function.Exact (P'.cotangentComplex.baseChange k) (P'.toKaehler.baseChange k) := by
    have h := lTensor_exact k P'.exact_cotangentComplex_toKaehler P'.toKaehler_surjective
    intro y
    have h1 : (P'.toKaehler.baseChange k) y = (P'.toKaehler.lTensor k) y :=
      congrFun (LinearMap.baseChange_eq_lTensor _) y
    rw [h1, h y, Set.mem_range, Set.mem_range]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, (congrFun (LinearMap.baseChange_eq_lTensor _) z).symm.trans hz⟩,
      fun ⟨z, hz⟩ => ⟨z, (congrFun (LinearMap.baseChange_eq_lTensor _) z).trans hz⟩⟩
  have hsurj' : Function.Surjective (P'.toKaehler.baseChange k) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective k P'.toKaehler_surjective
  have hrn := (P'.toKaehler.baseChange k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj', finrank_top, LinearMap.exact_iff.mp hex] at hrn
  have e0 : k ⊗[S] P'.CotangentSpace ≃ₗ[k] k ⊗[P] Ω[P⁄R] :=
    AlgebraTensorModule.cancelBaseChange P S k k Ω[P⁄R]
  rw [← e0.finrank_eq, ← hrn, add_comm]
  congr 1
  rw [P'.cotangentComplexBaseChange_eq_lTensor_cotangentComplex k, LinearMap.range_comp,
    LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]

section LocSurj

variable {B A : Type u} [CommRing B] [CommRing A] (g : B →+* A) (hg : Function.Surjective g)
  (p : Ideal A) [p.IsPrime] (I : Ideal B) [I.IsPrime] (hI : I = Ideal.comap g p)

include hg in
theorem ker_localRingHom :
    RingHom.ker (Localization.localRingHom I p g hI) =
      (RingHom.ker g).map (algebraMap B (Localization.AtPrime I)) := by
  subst hI
  exact IsLocalization.ker_map (Localization.AtPrime p) g
    (p.map_primeCompl_comap_of_surjective g hg)

include hg in
private theorem localRingHom_surjective_of_eq :
    Function.Surjective (Localization.localRingHom I p g hI) := by
  subst I
  exact RingHom.surjective_localRingHom_of_surjective g hg p

end LocSurj

section Tower

variable {R B A : Type u} [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra R A]
  (g : B →ₐ[R] A) (p : Ideal A) [p.IsPrime] (I : Ideal B) [I.IsPrime]
  (hI : I = Ideal.comap g.toRingHom p)

theorem localRingHom_algebraMap (r : R) :
    Localization.localRingHom I p g.toRingHom hI (algebraMap R _ r) =
      algebraMap R (Localization.AtPrime p) r := by
  rw [IsScalarTower.algebraMap_apply R B (Localization.AtPrime I),
    Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply R A (Localization.AtPrime p)]
  exact congrArg (algebraMap A (Localization.AtPrime p)) (g.commutes r)

end Tower

theorem linearIndependent_one_tmul_of_map
    {P : Type u} [CommRing P] {k₁ k₂ : Type u} [Field k₁] [Field k₂] [Algebra P k₁] [Algebra P k₂]
    (σ : k₁ →+* k₂) (hσ : σ.comp (algebraMap P k₁) = algebraMap P k₂)
    {M : Type u} [AddCommGroup M] [Module P M] {ι : Type*} (m : ι → M)
    (h : LinearIndependent k₂ (fun i => (1 : k₂) ⊗ₜ[P] m i)) :
    LinearIndependent k₁ (fun i => (1 : k₁) ⊗ₜ[P] m i) := by
  classical
  let σₗ : k₁ →ₗ[P] k₂ :=
    { toFun := σ, map_add' := σ.map_add, map_smul' := fun p c => by
        simp only [Algebra.smul_def, map_mul, RingHom.id_apply]
        rw [← hσ]; rfl }
  let θ : k₁ ⊗[P] M →ₗ[P] k₂ ⊗[P] M := TensorProduct.map σₗ LinearMap.id
  have hθ : ∀ (c : k₁) (x : M), θ (c • ((1 : k₁) ⊗ₜ[P] x)) = σ c • ((1 : k₂) ⊗ₜ[P] x) := by
    intro c x
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_eq_mul,
      mul_one]
    rfl
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc i hi
  have := congrArg θ hc
  rw [map_sum, map_zero] at this
  simp only [hθ] at this
  have := h s (fun j => σ (c j)) this i hi
  exact (map_eq_zero σ).mp this

theorem injective_of_linearIndependent_of_span
    {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (T : V →ₗ[k] W) {ι : Type*} [Fintype ι] (u : ι → V)
    (hu : ∀ v : V, ∃ c : ι → k, ∑ i, c i • u i = v)
    (hT : LinearIndependent k (fun i => T (u i))) : Function.Injective T := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨c, rfl⟩ := hu v
  rw [LinearMap.mem_ker, map_sum] at hv
  simp only [map_smul] at hv
  have hc := Fintype.linearIndependent_iff.mp hT c hv
  simp only [hc, zero_smul, Finset.sum_const_zero]

theorem exists_sum_smul_one_tmul
    {P : Type u} [CommRing P] (k : Type u) [CommRing k] [Algebra P k]
    {ι : Type*} [Fintype ι] (w : ι → P) (K : Ideal P) (hK : K = Ideal.span (Set.range w))
    (v : k ⊗[P] K) :
    ∃ c : ι → k, ∑ i, c i • ((1 : k) ⊗ₜ[P] (⟨w i, hK ▸ Ideal.subset_span ⟨i, rfl⟩⟩ : K)) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul c z =>
    obtain ⟨z, hz⟩ := z
    have hz' : z ∈ Submodule.span P (Set.range w) := by rw [hK] at hz; exact hz
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun P).mp hz'
    refine ⟨fun i => c * algebraMap P k (d i), ?_⟩
    have : (⟨z, hz⟩ : K) = ∑ i, d i • (⟨w i, hK ▸ Ideal.subset_span ⟨i, rfl⟩⟩ : K) := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_mk] using hd.symm
    rw [this, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_one, ← smul_tmul, Algebra.smul_def, mul_comm]
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩

section CotangentRank

variable (R P S κ : Type u) [CommRing R] [CommRing P] [CommRing S] [Field κ]
  [Algebra R P] [Algebra P S] [Algebra P κ] [Algebra S κ] [IsScalarTower P S κ]

private theorem cotangent_one_tmul (w : RingHom.ker (algebraMap P S)) :
    cotangentComplexBaseChange R S P κ ((1 : κ) ⊗ₜ[P] w) =
      (1 : κ) ⊗ₜ[P] D R P w.val := by
  rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply]

private theorem cotangent_range_eq_span
    {ι : Type*} [Finite ι] (w : ι → P)
    (hker : RingHom.ker (algebraMap P S) = Ideal.span (Set.range w)) :
    LinearMap.range (cotangentComplexBaseChange R S P κ) =
      Submodule.span κ (Set.range (fun i => cotangentComplexBaseChange R S P κ
        ((1 : κ) ⊗ₜ[P] ⟨w i, hker ▸ Ideal.subset_span ⟨i, rfl⟩⟩))) := by
  let : Fintype ι := Fintype.ofFinite ι
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := exists_sum_smul_one_tmul κ w _ hker x
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨(1 : κ) ⊗ₜ[P] ⟨w j, hker ▸ Ideal.subset_span ⟨j, rfl⟩⟩, rfl⟩

private theorem cotangent_injective_and_finrank
    {ι : Type*} [Fintype ι] (w : ι → P)
    (hker : RingHom.ker (algebraMap P S) = Ideal.span (Set.range w))
    (hli : LinearIndependent κ (fun i => (1 : κ) ⊗ₜ[P] D R P (w i))) :
    Function.Injective (cotangentComplexBaseChange R S P κ) ∧
      Module.finrank κ (LinearMap.range (cotangentComplexBaseChange R S P κ)) =
        Fintype.card ι := by
  classical
  let u : ι → κ ⊗[P] RingHom.ker (algebraMap P S) :=
    fun i => (1 : κ) ⊗ₜ[P] ⟨w i, hker ▸ Ideal.subset_span ⟨i, rfl⟩⟩
  have hcomp : (fun i => cotangentComplexBaseChange R S P κ (u i)) =
      (fun i => (1 : κ) ⊗ₜ[P] D R P (w i)) := by
    funext i
    exact cotangent_one_tmul R P S κ ⟨w i, hker ▸ Ideal.subset_span ⟨i, rfl⟩⟩
  have hliImage : LinearIndependent κ
      (fun i => cotangentComplexBaseChange R S P κ (u i)) := hcomp.symm ▸ hli
  have hgen : ∀ v, ∃ c : ι → κ, ∑ i, c i • u i = v :=
    exists_sum_smul_one_tmul κ w _ hker
  have hinj : Function.Injective (cotangentComplexBaseChange R S P κ) :=
    injective_of_linearIndependent_of_span _ u hgen hliImage
  have hliSource : LinearIndependent κ u :=
    LinearIndependent.of_comp (cotangentComplexBaseChange R S P κ) hliImage
  have hspan : Submodule.span κ (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨c, rfl⟩ := hgen v
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : Module.Basis ι κ (κ ⊗[P] RingHom.ker (algebraMap P S)) :=
    Module.Basis.mk hliSource hspan.ge
  refine ⟨hinj, ?_⟩
  rw [LinearMap.finrank_range_of_inj hinj]
  exact Module.finrank_eq_card_basis b

end CotangentRank

theorem eq_bot_of_finrank_tensor_eq_zero
    {T : Type u} [CommRing T] [IsLocalRing T] (K : Ideal T) (hK : K.FG)
    (k : Type u) [Field k] [Algebra T k]
    [Algebra (IsLocalRing.ResidueField T) k] [IsScalarTower T (IsLocalRing.ResidueField T) k]
    (h : Module.finrank k (k ⊗[T] K) = 0) : K = ⊥ := by
  have : Module.Finite T K := Module.Finite.iff_fg.mpr hK
  have e : k ⊗[T] K ≃ₗ[k] k ⊗[IsLocalRing.ResidueField T] (IsLocalRing.ResidueField T ⊗[T] K) :=
    (AlgebraTensorModule.cancelBaseChange T (IsLocalRing.ResidueField T) k k K).symm
  have h0 : Module.finrank (IsLocalRing.ResidueField T) (IsLocalRing.ResidueField T ⊗[T] K) = 0 :=
      by
    rw [← Module.finrank_baseChange (R := k), ← e.finrank_eq, h]
  have : Subsingleton (IsLocalRing.ResidueField T ⊗[T] K) := Module.finrank_zero_iff.mp h0
  rw [IsLocalRing.subsingleton_tensorProduct] at this
  exact Submodule.eq_bot_iff _ |>.mpr fun x hx =>
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 0)

theorem finrank_residueField_tensor_kaehler_localization
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (p : Ideal A) [p.IsPrime] :
    Module.finrank p.ResidueField
        (p.ResidueField ⊗[Localization.AtPrime p] Ω[Localization.AtPrime p⁄R]) =
      Module.finrank p.ResidueField (p.ResidueField ⊗[A] Ω[A⁄R]) := by
  have : Algebra.FormallyEtale A (Localization.AtPrime p) :=
    Algebra.FormallyEtale.of_isLocalization (M := p.primeCompl)
  have eΩ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A (Localization.AtPrime p)
  exact ((eΩ.symm.baseChange (Localization.AtPrime p) p.ResidueField _ _) ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime p) p.ResidueField p.ResidueField
      Ω[A⁄R])).finrank_eq

theorem isDomain_localization_of_isSmoothAt
    {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {C : Type u} [CommRing C] [Algebra R C] [Algebra.FinitePresentation R C]
    (P : Ideal C) [P.IsPrime] [Algebra.IsSmoothAt R P] :
    IsDomain (Localization.AtPrime P) := by
  obtain ⟨f, hf, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R P
  have hdisj : Disjoint (↑(Submonoid.powers f) : Set C) ↑P := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hf (‹P.IsPrime›.mem_of_pow_mem n hn)
  have hP' : (P.map (algebraMap C (Localization.Away f))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) _ P ‹_› hdisj
  have hcomap : (P.map (algebraMap C (Localization.Away f))).comap
      (algebraMap C (Localization.Away f)) = P :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) _ ‹_› hdisj
  have : IsDomain (Localization.AtPrime (P.map (algebraMap C (Localization.Away f)))) :=
    (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime R (Localization.Away
        f)
      (P.map (algebraMap C (Localization.Away f))) _).1
  have hloc : IsLocalization.AtPrime (Localization.AtPrime (P.map (algebraMap C (Localization.Away
      f))))
      ((P.map (algebraMap C (Localization.Away f))).comap (algebraMap C (Localization.Away f))) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers f) _ _
  have hS : ((P.map (algebraMap C (Localization.Away f))).comap
      (algebraMap C (Localization.Away f))).primeCompl = P.primeCompl := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  change IsLocalization _ _ at hloc
  rw [hS] at hloc
  exact (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
    (Localization.AtPrime (P.map (algebraMap C (Localization.Away f))))).toMulEquiv.isDomain

section Main

variable {R B A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing B] [Nontrivial B] [Algebra R B] [IsNoetherianRing B] [Algebra.FinitePresentation R B]
  [Algebra.FormallySmooth R B] [Module.Free B Ω[B⁄R]] [Module.Finite B Ω[B⁄R]]
  [CommRing A] [Algebra R A]

theorem isSmoothAt_of_relations (g : B →ₐ[R] A) (hg : Function.Surjective g)
    (p q : Ideal A) [p.IsPrime] [q.IsPrime] (hqp : q ≤ p) [Algebra.IsSmoothAt R q]
    {ι : Type*} [Fintype ι] (z : ι → B) (hz : ∀ i, g (z i) = 0)
    (hli : letI := ((algebraMap (Localization.AtPrime p) p.ResidueField).comp
        (Localization.localRingHom (Ideal.comap g.toRingHom p) p g.toRingHom rfl)).toAlgebra
      LinearIndependent p.ResidueField (fun i => (1 : p.ResidueField)
        ⊗ₜ[Localization.AtPrime (Ideal.comap g.toRingHom p)]
          D R (Localization.AtPrime (Ideal.comap g.toRingHom p))
            (algebraMap B (Localization.AtPrime (Ideal.comap g.toRingHom p)) (z i))))
    (hcount : Module.finrank B Ω[B⁄R] =
      Fintype.card ι + Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R])) :
    Algebra.IsSmoothAt R p := by
  classical
  set J₀ : Ideal B := Ideal.span (Set.range z) with hJ₀
  have hJ₀le : ∀ b ∈ J₀, g b = 0 := by
    intro b hb
    rw [← RingHom.mem_ker]
    revert b hb
    change J₀ ≤ RingHom.ker g
    rw [hJ₀, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hz i
  have : Algebra.FinitePresentation R (B ⧸ J₀) :=
    Algebra.FinitePresentation.quotient ⟨(Set.finite_range z).toFinset, by rw
        [Set.Finite.coe_toFinset, hJ₀]⟩
  set π : B ⧸ J₀ →ₐ[R] A := Ideal.Quotient.liftₐ J₀ g hJ₀le with hπdef
  have hπmk : ∀ b : B, π (Ideal.Quotient.mk J₀ b) = g b := fun b => rfl
  have hπsurj : Function.Surjective π :=
    Ideal.Quotient.lift_surjective_of_surjective J₀ hJ₀le hg
  have hπcomp : π.toRingHom.comp (Ideal.Quotient.mk J₀) = g.toRingHom := RingHom.ext fun b => rfl
  set 𝔓 : Ideal B := Ideal.comap g.toRingHom p with h𝔓
  set 𝔓C : Ideal (B ⧸ J₀) := Ideal.comap π.toRingHom p with h𝔓C
  set 𝔮C : Ideal (B ⧸ J₀) := Ideal.comap π.toRingHom q with h𝔮C
  have h𝔮𝔓 : 𝔮C ≤ 𝔓C := Ideal.comap_mono hqp
  have h𝔓' : 𝔓 = Ideal.comap (Ideal.Quotient.mk J₀) 𝔓C := by
    rw [h𝔓C, Ideal.comap_comap, hπcomp]
  set φ : Localization.AtPrime 𝔓 →+* Localization.AtPrime p :=
    Localization.localRingHom 𝔓 p g.toRingHom rfl with hφ
  set χ : Localization.AtPrime 𝔓 →+* Localization.AtPrime 𝔓C :=
    Localization.localRingHom 𝔓 𝔓C (Ideal.Quotient.mk J₀) h𝔓' with hχ
  set φ' : Localization.AtPrime 𝔓C →+* Localization.AtPrime p :=
    Localization.localRingHom 𝔓C p π.toRingHom rfl with hφ'
  set φq : Localization.AtPrime 𝔮C →+* Localization.AtPrime q :=
    Localization.localRingHom 𝔮C q π.toRingHom rfl with hφq
  have hφsurj : Function.Surjective φ := RingHom.surjective_localRingHom_of_surjective g.toRingHom
      hg p
  have hχsurj : Function.Surjective χ :=
    localRingHom_surjective_of_eq (Ideal.Quotient.mk J₀)
      Ideal.Quotient.mk_surjective 𝔓C 𝔓 h𝔓'
  have hφ'surj : Function.Surjective φ' := RingHom.surjective_localRingHom_of_surjective
      π.toRingHom hπsurj p
  have hφqsurj : Function.Surjective φq := RingHom.surjective_localRingHom_of_surjective
      π.toRingHom hπsurj q
  have hχker : RingHom.ker χ = J₀.map (algebraMap B (Localization.AtPrime 𝔓)) := by
    rw [hχ, ker_localRingHom (Ideal.Quotient.mk J₀) Ideal.Quotient.mk_surjective 𝔓C 𝔓 h𝔓',
      Ideal.mk_ker]
  have hφ'ker : RingHom.ker φ' = (RingHom.ker π).map (algebraMap (B ⧸ J₀) (Localization.AtPrime
      𝔓C)) :=
    ker_localRingHom π.toRingHom hπsurj p 𝔓C rfl
  have hφqker : RingHom.ker φq = (RingHom.ker π).map (algebraMap (B ⧸ J₀) (Localization.AtPrime
      𝔮C)) :=
    ker_localRingHom π.toRingHom hπsurj q 𝔮C rfl
  have hφ'χ : φ'.comp χ = φ := by
    refine IsLocalization.ringHom_ext 𝔓.primeCompl (RingHom.ext fun b => ?_)
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hχ, Localization.localRingHom_to_map, hφ', Localization.localRingHom_to_map, hφ,
      Localization.localRingHom_to_map]
    rfl
  let iPS : Algebra (Localization.AtPrime 𝔓) (Localization.AtPrime p) := φ.toAlgebra
  let iPS' : Algebra (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C) := χ.toAlgebra
  let iS'S : Algebra (Localization.AtPrime 𝔓C) (Localization.AtPrime p) := φ'.toAlgebra
  let iTU : Algebra (Localization.AtPrime 𝔮C) (Localization.AtPrime q) := φq.toAlgebra
  have : IsScalarTower R (Localization.AtPrime 𝔓) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun r => (localRingHom_algebraMap g p 𝔓 rfl r).symm
  have : IsScalarTower R (Localization.AtPrime 𝔓C) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun r => (localRingHom_algebraMap π p 𝔓C rfl r).symm
  have : IsScalarTower R (Localization.AtPrime 𝔮C) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun r => (localRingHom_algebraMap π q 𝔮C rfl r).symm
  have : IsScalarTower R (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change _ = χ _
      rw [hχ, IsScalarTower.algebraMap_apply R B (Localization.AtPrime 𝔓),
        Localization.localRingHom_to_map,
        IsScalarTower.algebraMap_apply R (B ⧸ J₀) (Localization.AtPrime 𝔓C)]
      rfl
  have : IsScalarTower (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C) (Localization.AtPrime p)
      :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hφ'χ x).symm
  let iPκ : Algebra (Localization.AtPrime 𝔓) p.ResidueField :=
    ((algebraMap (Localization.AtPrime p) p.ResidueField).comp φ).toAlgebra
  have : IsScalarTower (Localization.AtPrime 𝔓) (Localization.AtPrime p) p.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let iPκ' : Algebra (Localization.AtPrime 𝔓) 𝔓C.ResidueField :=
    ((algebraMap (Localization.AtPrime 𝔓C) 𝔓C.ResidueField).comp χ).toAlgebra
  have : IsScalarTower (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C) 𝔓C.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let iTκU : Algebra (Localization.AtPrime 𝔮C) q.ResidueField :=
    ((algebraMap (Localization.AtPrime q) q.ResidueField).comp φq).toAlgebra
  have : IsScalarTower (Localization.AtPrime 𝔮C) (Localization.AtPrime q) q.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : SMulCommClass (Localization.AtPrime 𝔓) p.ResidueField p.ResidueField :=
    @Algebra.to_smulCommClass _ _ _ _ iPκ
  have hcommPκ : SMulCommClass (Localization.AtPrime 𝔓) 𝔓C.ResidueField 𝔓C.ResidueField :=
    @Algebra.to_smulCommClass _ _ _ _ iPκ'
  have hcommTκ : SMulCommClass (Localization.AtPrime 𝔮C) q.ResidueField q.ResidueField :=
    @Algebra.to_smulCommClass _ _ _ _ iTκU
  let tensorDifferentials : Module 𝔓C.ResidueField
      (𝔓C.ResidueField ⊗[Localization.AtPrime 𝔓] Ω[Localization.AtPrime 𝔓⁄R]) :=
    @TensorProduct.leftModule (Localization.AtPrime 𝔓) 𝔓C.ResidueField _ _
      𝔓C.ResidueField Ω[Localization.AtPrime 𝔓⁄R] _ _ _
      (@Algebra.toModule _ _ _ _ iPκ') _ hcommPκ
  let tensorKernelQ : Module q.ResidueField
      (q.ResidueField ⊗[Localization.AtPrime 𝔮C]
        RingHom.ker (algebraMap (Localization.AtPrime 𝔮C) (Localization.AtPrime q))) :=
    @TensorProduct.leftModule (Localization.AtPrime 𝔮C) q.ResidueField _ _
      q.ResidueField (RingHom.ker (algebraMap (Localization.AtPrime 𝔮C)
        (Localization.AtPrime q))) _ _ _ (@Algebra.toModule _ _ _ _ iTκU) _ hcommTκ
  have : Algebra.FormallyEtale B (Localization.AtPrime 𝔓) :=
    Algebra.FormallyEtale.of_isLocalization (M := 𝔓.primeCompl)
  have : Algebra.FormallySmooth R (Localization.AtPrime 𝔓) :=
    Algebra.FormallySmooth.comp R B (Localization.AtPrime 𝔓)
  have eΩP : Localization.AtPrime 𝔓 ⊗[B] Ω[B⁄R] ≃ₗ[Localization.AtPrime 𝔓]
      Ω[Localization.AtPrime 𝔓⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B (Localization.AtPrime 𝔓)
  have : Module.Free (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] := Module.Free.of_equiv
      eΩP
  have : Module.Finite (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] :=
    Module.Finite.equiv eΩP
  have hrankP : Module.finrank (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] =
      Module.finrank B Ω[B⁄R] := by
    rw [← eΩP.finrank_eq, Module.finrank_baseChange]
  have hzker : ∀ i, algebraMap B (Localization.AtPrime 𝔓) (z i) ∈ RingHom.ker χ := fun i => by
    rw [hχker]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
  have hkerspan : RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C)) =
      Ideal.span (Set.range (fun i => algebraMap B (Localization.AtPrime 𝔓) (z i))) := by
    change RingHom.ker χ = _
    rw [hχker, hJ₀, Ideal.map_span, ← Set.range_comp]
    rfl
  have hli' : LinearIndependent 𝔓C.ResidueField (fun i => (1 : 𝔓C.ResidueField)
      ⊗ₜ[Localization.AtPrime 𝔓] D R (Localization.AtPrime 𝔓)
        (algebraMap B (Localization.AtPrime 𝔓) (z i))) := by
    have : IsLocalHom φ' := Localization.isLocalHom_localRingHom 𝔓C p π.toRingHom rfl
    refine linearIndependent_one_tmul_of_map (IsLocalRing.ResidueField.map φ') ?_ _ hli
    refine RingHom.ext fun x => ?_
    change IsLocalRing.ResidueField.map φ' (IsLocalRing.residue _ (χ x)) =
      IsLocalRing.residue _ (φ x)
    rw [IsLocalRing.ResidueField.map_residue, ← hφ'χ]
    rfl
  obtain ⟨hinj', hrange'⟩ := cotangent_injective_and_finrank R
    (Localization.AtPrime 𝔓) (Localization.AtPrime 𝔓C) 𝔓C.ResidueField
    (fun i => algebraMap B (Localization.AtPrime 𝔓) (z i)) hkerspan hli'
  have hS'sm : Algebra.IsSmoothAt R 𝔓C :=
    (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField (R := R)
      (S := Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔓) hχsurj
        (IsNoetherian.noetherian _)).mpr hinj'
  have : Module.Finite (Localization.AtPrime 𝔓C) Ω[Localization.AtPrime 𝔓C⁄R] := inferInstance
  have : Module.Free (Localization.AtPrime 𝔓C) Ω[Localization.AtPrime 𝔓C⁄R] :=
    Module.free_of_flat_of_isLocalRing
  have hcountS' := finrank_tensor_kaehler_eq_finrank_range_add (R := R) hχsurj 𝔓C.ResidueField
  have hrankS' : Module.finrank (Localization.AtPrime 𝔓C) Ω[Localization.AtPrime 𝔓C⁄R] =
      Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R]) := by
    rw [← Module.finrank_baseChange (R := 𝔓C.ResidueField)]
    rw [hrange', Module.finrank_baseChange, hrankP, hcount] at hcountS'
    omega
  have : IsDomain (Localization.AtPrime 𝔓C) := isDomain_localization_of_isSmoothAt (R := R) 𝔓C
  have hTsm : Algebra.IsSmoothAt R 𝔮C := by
    have hmem : (⟨𝔓C, inferInstance⟩ : PrimeSpectrum (B ⧸ J₀)) ∈ Algebra.smoothLocus R (B ⧸ J₀) :=
      hS'sm
    have hspec : (⟨𝔮C, inferInstance⟩ : PrimeSpectrum (B ⧸ J₀)) ⤳ ⟨𝔓C, inferInstance⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).mp h𝔮𝔓
    exact hspec.mem_open Algebra.isOpen_smoothLocus hmem
  let iS'T : Algebra (Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔮C) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime 𝔓C)
      (Localization.AtPrime 𝔮C) 𝔓C.primeCompl 𝔮C.primeCompl
      (fun x hx h => hx (h𝔮𝔓 h))
  have : IsScalarTower (B ⧸ J₀) (Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔮C) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ _
  have : IsScalarTower R (Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔮C) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply R (B ⧸ J₀) (Localization.AtPrime 𝔮C),
        IsScalarTower.algebraMap_apply R (B ⧸ J₀) (Localization.AtPrime 𝔓C),
        ← IsScalarTower.algebraMap_apply (B ⧸ J₀)]
  have : IsLocalization (𝔮C.primeCompl.map (algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔓C)))
      (Localization.AtPrime 𝔮C) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ 𝔓C.primeCompl 𝔮C.primeCompl
      (fun x hx h => hx (h𝔮𝔓 h))
  have : Algebra.FormallyEtale (Localization.AtPrime 𝔓C) (Localization.AtPrime 𝔮C) :=
    Algebra.FormallyEtale.of_isLocalization
      (M := 𝔮C.primeCompl.map (algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔓C)))
  have eΩT : Localization.AtPrime 𝔮C ⊗[Localization.AtPrime 𝔓C] Ω[Localization.AtPrime 𝔓C⁄R]
      ≃ₗ[Localization.AtPrime 𝔮C] Ω[Localization.AtPrime 𝔮C⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R _ _
  have : Module.Free (Localization.AtPrime 𝔮C) Ω[Localization.AtPrime 𝔮C⁄R] :=
    Module.Free.of_equiv eΩT
  have : Module.Finite (Localization.AtPrime 𝔮C) Ω[Localization.AtPrime 𝔮C⁄R] :=
    Module.Finite.equiv eΩT
  have hrankT : Module.finrank (Localization.AtPrime 𝔮C) Ω[Localization.AtPrime 𝔮C⁄R] =
      Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R]) := by
    rw [← eΩT.finrank_eq, Module.finrank_baseChange, hrankS']
  have hinjU : Function.Injective (cotangentComplexBaseChange R (Localization.AtPrime q)
      (Localization.AtPrime 𝔮C) q.ResidueField) :=
    (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField (R := R)
      (S := Localization.AtPrime q) (Localization.AtPrime 𝔮C) hφqsurj
        (IsNoetherian.noetherian _)).mp ‹Algebra.IsSmoothAt R q›
  have hcountU := finrank_tensor_kaehler_eq_finrank_range_add (R := R) hφqsurj q.ResidueField
  rw [Module.finrank_baseChange, hrankT, finrank_residueField_tensor_kaehler_localization,
    LinearMap.finrank_range_of_inj hinjU] at hcountU
  have hkerU : RingHom.ker φq = ⊥ := by
    have : IsLocalHom φq := Localization.isLocalHom_localRingHom 𝔮C q π.toRingHom rfl
    let : Algebra (IsLocalRing.ResidueField (Localization.AtPrime 𝔮C)) q.ResidueField :=
      (IsLocalRing.ResidueField.map φq).toAlgebra
    have : IsScalarTower (Localization.AtPrime 𝔮C)
        (IsLocalRing.ResidueField (Localization.AtPrime 𝔮C)) q.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun x => by
        change IsLocalRing.residue _ (φq x) = IsLocalRing.ResidueField.map φq (IsLocalRing.residue
            _ x)
        rw [IsLocalRing.ResidueField.map_residue]
    have h0 : Module.finrank q.ResidueField (q.ResidueField ⊗[Localization.AtPrime 𝔮C]
        (RingHom.ker (algebraMap (Localization.AtPrime 𝔮C) (Localization.AtPrime q)))) = 0 := by
      have hcountU' : Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R]) =
          Module.finrank q.ResidueField (q.ResidueField ⊗[Localization.AtPrime 𝔮C]
            RingHom.ker (algebraMap (Localization.AtPrime 𝔮C) (Localization.AtPrime q))) +
            Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R]) := hcountU
      omega
    exact eq_bot_of_finrank_tensor_eq_zero _ (IsNoetherian.noetherian _) q.ResidueField h0
  have hkerS' : RingHom.ker φ' = ⊥ := by
    rw [hφ'ker, Ideal.map_eq_bot_iff_le_ker]
    intro c hc
    rw [RingHom.mem_ker]
    have hcT : algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔮C) c = 0 := by
      have hmem : algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔮C) c ∈ RingHom.ker φq := by
        rw [hφqker]; exact Ideal.mem_map_of_mem _ hc
      rwa [hkerU, Ideal.mem_bot] at hmem
    obtain ⟨⟨t, ht⟩, htc⟩ := (IsLocalization.map_eq_zero_iff 𝔮C.primeCompl _ c).mp hcT
    have hmul : algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔓C) t *
        algebraMap (B ⧸ J₀) (Localization.AtPrime 𝔓C) c = 0 := by
      rw [← map_mul, htc, map_zero]
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exfalso
      obtain ⟨⟨s, hs⟩, hst⟩ := (IsLocalization.map_eq_zero_iff 𝔓C.primeCompl _ t).mp h0
      have : s * t ∈ 𝔮C := by rw [hst]; exact 𝔮C.zero_mem
      rcases (inferInstance : 𝔮C.IsPrime).mem_or_mem this with h1 | h1
      · exact hs (h𝔮𝔓 h1)
      · exact ht h1
    · exact h0
  have hφ'inj : Function.Injective φ' := (RingHom.injective_iff_ker_eq_bot φ').mpr hkerS'
  let φ'ₐ : Localization.AtPrime 𝔓C →ₐ[R] Localization.AtPrime p :=
    { φ' with commutes' := fun r => localRingHom_algebraMap π p 𝔓C rfl r }
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective φ'ₐ ⟨hφ'inj, hφ'surj⟩)

end Main

end JacobianCriterion

open JacobianCriterion

end SmoothSpecialization
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SmoothSpecialization
open TensorProduct KaehlerDifferential
universe u
open JacobianCriterion
theorem Algebra.isSmoothAt_of_le_of_finrank_tensorProduct_kaehlerDifferential_eq
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (p q : Ideal A) [p.IsPrime] [q.IsPrime] (hqp : q ≤ p) [Algebra.IsSmoothAt R q]
    (h : Module.finrank p.ResidueField (p.ResidueField ⊗[A] Ω[A⁄R]) =
      Module.finrank q.ResidueField (q.ResidueField ⊗[A] Ω[A⁄R])) :
    Algebra.IsSmoothAt R p := by
  classical
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType R A›
  set 𝔓 : Ideal (MvPolynomial (Fin n) R) := Ideal.comap g.toRingHom p with h𝔓
  set φ : Localization.AtPrime 𝔓 →+* Localization.AtPrime p :=
    Localization.localRingHom 𝔓 p g.toRingHom rfl with hφ
  have hφsurj : Function.Surjective φ := RingHom.surjective_localRingHom_of_surjective g.toRingHom
      hg p
  let iPS : Algebra (Localization.AtPrime 𝔓) (Localization.AtPrime p) := φ.toAlgebra
  have : IsScalarTower R (Localization.AtPrime 𝔓) (Localization.AtPrime p) :=
    IsScalarTower.of_algebraMap_eq fun r => (localRingHom_algebraMap g p 𝔓 rfl r).symm
  let iPκ : Algebra (Localization.AtPrime 𝔓) p.ResidueField :=
    ((algebraMap (Localization.AtPrime p) p.ResidueField).comp
      (Localization.localRingHom (Ideal.comap g.toRingHom p) p g.toRingHom rfl)).toAlgebra
  have : IsScalarTower (Localization.AtPrime 𝔓) (Localization.AtPrime p) p.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcommPκ : SMulCommClass (Localization.AtPrime 𝔓) p.ResidueField p.ResidueField :=
    @Algebra.to_smulCommClass _ _ _ _ iPκ
  let tensorDifferentials : Module p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime 𝔓] Ω[Localization.AtPrime 𝔓⁄R]) :=
    @TensorProduct.leftModule (Localization.AtPrime 𝔓) p.ResidueField _ _
      p.ResidueField Ω[Localization.AtPrime 𝔓⁄R] _ _ _
      (@Algebra.toModule _ _ _ _ iPκ) _ hcommPκ
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) :=
    Algebra.FormallyEtale.of_isLocalization (M := 𝔓.primeCompl)
  have eΩP : Localization.AtPrime 𝔓 ⊗[MvPolynomial (Fin n) R] Ω[MvPolynomial (Fin n) R⁄R]
      ≃ₗ[Localization.AtPrime 𝔓] Ω[Localization.AtPrime 𝔓⁄R] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (MvPolynomial (Fin n) R) _
  have : Module.Free (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] := Module.Free.of_equiv
      eΩP
  have : Module.Finite (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] :=
    Module.Finite.equiv eΩP
  have hrankP : Module.finrank (Localization.AtPrime 𝔓) Ω[Localization.AtPrime 𝔓⁄R] =
      Module.finrank (MvPolynomial (Fin n) R) Ω[MvPolynomial (Fin n) R⁄R] := by
    rw [← eΩP.finrank_eq, Module.finrank_baseChange]
  have hcount := finrank_tensor_kaehler_eq_finrank_range_add (R := R) hφsurj p.ResidueField
  rw [Module.finrank_baseChange, hrankP, finrank_residueField_tensor_kaehler_localization, h]
    at hcount
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker g.toRingHom) : (RingHom.ker
      g.toRingHom).FG)
  have hkerφ : RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime p)) =
      Ideal.span (Set.range (fun j : s =>
        algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) (j : MvPolynomial (Fin n)
            R))) := by
    change RingHom.ker φ = _
    rw [hφ, ker_localRingHom g.toRingHom hg p 𝔓 rfl, ← hs, Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists, exists_prop]
  set u : s → p.ResidueField ⊗[Localization.AtPrime 𝔓]
      RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime p)) :=
    fun j => (1 : p.ResidueField) ⊗ₜ[Localization.AtPrime 𝔓]
      (⟨algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) (j : MvPolynomial (Fin n) R),
        hkerφ ▸ Ideal.subset_span ⟨j, rfl⟩⟩ :
        RingHom.ker (algebraMap (Localization.AtPrime 𝔓) (Localization.AtPrime p))) with hu
  set v : s → p.ResidueField ⊗[Localization.AtPrime 𝔓] Ω[Localization.AtPrime 𝔓⁄R] :=
    fun j => cotangentComplexBaseChange R (Localization.AtPrime p) (Localization.AtPrime 𝔓)
      p.ResidueField (u j) with hv
  have hW : LinearMap.range (cotangentComplexBaseChange R (Localization.AtPrime p)
      (Localization.AtPrime 𝔓) p.ResidueField) = Submodule.span p.ResidueField (Set.range v) := by
    exact cotangent_range_eq_span R (Localization.AtPrime 𝔓) (Localization.AtPrime p)
      p.ResidueField (fun j : s =>
        algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) j) hkerφ
  obtain ⟨ι, a, hainj, hspan, hli⟩ := exists_linearIndependent' (K := p.ResidueField) v
  have : Finite ι := Finite.of_injective a hainj
  let : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = Module.finrank p.ResidueField (LinearMap.range
      (cotangentComplexBaseChange R (Localization.AtPrime p) (Localization.AtPrime 𝔓)
        p.ResidueField)) := by
    calc
      Fintype.card ι = Module.finrank p.ResidueField
          (Submodule.span p.ResidueField (Set.range (v ∘ a))) :=
        (finrank_span_eq_card hli).symm
      _ = Module.finrank p.ResidueField
          (Submodule.span p.ResidueField (Set.range v)) :=
        congrArg (fun W : Submodule p.ResidueField
          (p.ResidueField ⊗[Localization.AtPrime 𝔓] Ω[Localization.AtPrime 𝔓⁄R]) =>
            Module.finrank p.ResidueField W) hspan
      _ = _ := congrArg (fun W : Submodule p.ResidueField
          (p.ResidueField ⊗[Localization.AtPrime 𝔓] Ω[Localization.AtPrime 𝔓⁄R]) =>
            Module.finrank p.ResidueField W) hW.symm
  set z : ι → MvPolynomial (Fin n) R := fun i => (a i : MvPolynomial (Fin n) R) with hzdef
  have hz : ∀ i, g (z i) = 0 := fun i => by
    have : (a i : MvPolynomial (Fin n) R) ∈ RingHom.ker g.toRingHom := by
      rw [← hs]; exact Ideal.subset_span (a i).2
    exact this
  have hli' : LinearIndependent p.ResidueField (fun i => (1 : p.ResidueField)
      ⊗ₜ[Localization.AtPrime 𝔓] D R (Localization.AtPrime 𝔓)
        (algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) (z i))) := by
    have hvz : v ∘ a = (fun i => (1 : p.ResidueField)
        ⊗ₜ[Localization.AtPrime 𝔓] D R (Localization.AtPrime 𝔓)
          (algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) (z i))) := by
      funext i
      exact cotangent_one_tmul R (Localization.AtPrime 𝔓) (Localization.AtPrime p)
        p.ResidueField ⟨algebraMap (MvPolynomial (Fin n) R) (Localization.AtPrime 𝔓) (z i),
          hkerφ ▸ Ideal.subset_span ⟨a i, rfl⟩⟩
    exact hvz ▸ hli
  refine isSmoothAt_of_relations g hg p q hqp z hz hli' ?_
  rw [hcard]
  exact hcount
end
end

section

namespace AbelianVarieties.NOSProofs.GenericTranscendence

open Polynomial

universe u v

namespace GenericBound

open AbelianVarieties.NOSProofs.TensorTranscendence.TensorPrimes

theorem main
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (𝔮 : Ideal B) [𝔮.IsPrime] :
    ∃ s : A, s ∉ 𝔮.under A ∧ ∀ (𝔔 : Ideal B) [𝔔.IsPrime], 𝔮 ≤ 𝔔 → s ∉ 𝔔.under A →
      Algebra.trdeg (A ⧸ 𝔔.under A) (B ⧸ 𝔔) ≤ Algebra.trdeg (A ⧸ 𝔮.under A) (B ⧸ 𝔮) := by
  classical
  set 𝔭 := 𝔮.under A with h𝔭
  have : Algebra.FiniteType (A ⧸ 𝔭) (B ⧸ 𝔮) := inferInstance
  obtain ⟨r, hr, d, z, hz, hint⟩ :=
    Algebra.exists_ne_zero_algebraicIndependent_forall_isIntegral_pow_smul_of_finiteType
      (R := A ⧸ 𝔭) (C := B ⧸ 𝔮)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hs : s ∉ 𝔭 := fun h => hr (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  refine ⟨s, hs, ?_⟩
  intro 𝔔 _ h𝔮𝔔 hs𝔔
  have hd : (d : Cardinal) ≤ Algebra.trdeg (A ⧸ 𝔭) (B ⧸ 𝔮) := by
    simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using
      hz.lift_cardinalMk_le_trdeg
  refine le_trans ?_ hd
  set 𝔭' := 𝔔.under A with h𝔭'
  have h𝔭𝔭' : 𝔭 ≤ 𝔭' := Ideal.comap_mono h𝔮𝔔
  let πR : A ⧸ 𝔭 →+* A ⧸ 𝔭' := Ideal.Quotient.factor h𝔭𝔭'
  let πC : B ⧸ 𝔮 →+* B ⧸ 𝔔 := Ideal.Quotient.factor h𝔮𝔔
  have hπ : ∀ x : A ⧸ 𝔭, πC (algebraMap (A ⧸ 𝔭) (B ⧸ 𝔮) x) = algebraMap (A ⧸ 𝔭') (B ⧸ 𝔔) (πR x) :=
      by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hr' : πR (Ideal.Quotient.mk 𝔭 s) ≠ 0 := by
    change Ideal.Quotient.mk 𝔭' s ≠ 0
    exact fun h => hs𝔔 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let z' : Fin d → B ⧸ 𝔔 := fun i => πC (z i)
  let D : Subalgebra (A ⧸ 𝔭) (B ⧸ 𝔮) := Algebra.adjoin (A ⧸ 𝔭) (Set.range z)
  let D' : Subalgebra (A ⧸ 𝔭') (B ⧸ 𝔔) := Algebra.adjoin (A ⧸ 𝔭') (Set.range z')
  have hDD' : ∀ x ∈ D, πC x ∈ D' := by
    intro x hx
    refine Algebra.adjoin_induction (hx := hx) ?_ ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
    · intro x; rw [hπ]; exact Subalgebra.algebraMap_mem _ _
    · intro x y _ _ hx hy; rw [map_add]; exact D'.add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul]; exact D'.mul_mem hx hy
  have : Algebra.IsAlgebraic D' (B ⧸ 𝔔) := by
    refine ⟨fun c' => ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.factor_surjective h𝔮𝔔 c'
    change IsAlgebraic D' (πC c)
    obtain ⟨n, hn⟩ := hint c
    have h1 : IsIntegral D' (πC ((Ideal.Quotient.mk 𝔭 s) ^ n • c)) := isIntegral_map_of_forall_mem
        πC D D' hDD' hn
    simp only [Algebra.smul_def, map_pow, map_mul] at h1
    rw [hπ] at h1
    let ρ : D' := ⟨algebraMap (A ⧸ 𝔭') (B ⧸ 𝔔) (πR (Ideal.Quotient.mk 𝔭 s)) ^ n,
      D'.pow_mem (Subalgebra.algebraMap_mem _ _) n⟩
    have hρ : (ρ : B ⧸ 𝔔) ≠ 0 := by
      refine pow_ne_zero _ ?_
      rw [Ne, ← map_zero (algebraMap (A ⧸ 𝔭') (B ⧸ 𝔔)),
        (FaithfulSMul.algebraMap_injective (A ⧸ 𝔭') (B ⧸ 𝔔)).eq_iff]
      exact hr'
    have hρ' : ρ ≠ 0 := fun h => hρ (by rw [h]; rfl)
    have h2 : IsAlgebraic D' (ρ • πC c) := by
      rw [Algebra.smul_def]
      exact h1.isAlgebraic
    exact IsAlgebraic.of_smul (mem_nonZeroDivisors_of_ne_zero hρ') h2
  have hrange : Cardinal.mk (Set.range z') ≤ (d : Cardinal.{v}) := by
    simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using
      Cardinal.mk_range_le_lift (f := z')
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk (A ⧸ 𝔭') (Set.range z')).trans hrange

end GenericBound

end GenericTranscendence
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.GenericTranscendence
open Polynomial
universe u v
theorem Algebra.FiniteType.exists_notMem_under_forall_trdeg_quotient_le
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (𝔮 : Ideal B) [𝔮.IsPrime] :
    ∃ s : A, s ∉ 𝔮.under A ∧ ∀ (𝔔 : Ideal B) [𝔔.IsPrime], 𝔮 ≤ 𝔔 → s ∉ 𝔔.under A →
      Algebra.trdeg (A ⧸ 𝔔.under A) (B ⧸ 𝔔) ≤ Algebra.trdeg (A ⧸ 𝔮.under A) (B ⧸ 𝔮) :=
  GenericBound.main 𝔮
end
end

section

namespace AbelianVarieties.NOSProofs.CotangentKernel

open TensorProduct

universe u

private theorem ker_algebraMap_eq_bot_of_formallySmooth_of_finrank_le_s6aux
    {k P S : Type u} [Field k] [CommRing P] [CommRing S] [IsLocalRing P] [IsLocalRing S]
        [IsNoetherianRing P]
    [Algebra k P] [Algebra k S] [Algebra P S] [IsScalarTower k P S]
    [Algebra.FormallySmooth k P] [Algebra.FormallySmooth k S] [Module.Finite P Ω[P⁄k]]
    (hPS : Function.Surjective (algebraMap P S))
    (hrank : Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField S ⊗[S] (S ⊗[P]
        Ω[P⁄k])) ≤
      Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField S ⊗[S] Ω[S⁄k])) :
    RingHom.ker (algebraMap P S) = ⊥ := by
  classical
  set ι := KaehlerDifferential.kerCotangentToTensor k P S with hι
  set g := KaehlerDifferential.mapBaseChange k P S with hg
  have hex : Function.Exact ι g := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange k
      P S hPS
  have hgs : Function.Surjective g := KaehlerDifferential.mapBaseChange_surjective k P S hPS
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection hPS).mp ‹Algebra.FormallySmooth k S›
  have hlι : ∀ c, l (ι c) = c := fun c => by
    exact congrArg (fun f => f c) hl
  have hιinj : Function.Injective ι := fun a b h => by rw [← hlι a, ← hlι b, h]
  set N : Submodule S (S ⊗[P] Ω[P⁄k]) := LinearMap.ker g with hN
  have hmemN : ∀ x, x ∈ N ↔ ∃ c, ι c = x := fun x => by rw [hN, LinearMap.mem_ker]; exact hex x
  have hsmul : ∀ (p : P) (x : S ⊗[P] Ω[P⁄k]), algebraMap P S p • x = p • x := fun p x =>
      algebraMap_smul S p x
  let r : (S ⊗[P] Ω[P⁄k]) →ₗ[S] N :=
    { toFun := fun x => ⟨ι (l x), (hmemN _).mpr ⟨_, rfl⟩⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change ι (l (x + y)) = ι (l x) + ι (l y)
        rw [map_add, map_add]
      map_smul' := fun s x => by
        obtain ⟨p, rfl⟩ := hPS s
        apply Subtype.ext
        change ι (l (algebraMap P S p • x)) = algebraMap P S p • ι (l x)
        rw [hsmul, map_smul, map_smul, hsmul] }
  have hr : ∀ n : N, r n = n := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := (hmemN x).mp hx
    ext
    change ι (l (ι c)) = ι c
    rw [hlι]
  have hrincl : r ∘ₗ N.subtype = LinearMap.id := by ext n; exact congrArg Subtype.val (hr n) ▸ rfl
  have : IsNoetherianRing S := isNoetherianRing_of_surjective P S (algebraMap P S) hPS
  have : Module.Finite S (S ⊗[P] Ω[P⁄k]) := inferInstance
  have : Module.Finite (IsLocalRing.ResidueField S) ((IsLocalRing.ResidueField S) ⊗[S] (S ⊗[P]
      Ω[P⁄k])) := inferInstance
  set gK := g.baseChange (IsLocalRing.ResidueField S) with hgK
  set iK := N.subtype.baseChange (IsLocalRing.ResidueField S) with hiK
  have hgKs : Function.Surjective gK := by
    have := LinearMap.lTensor_surjective (IsLocalRing.ResidueField S) hgs
    intro y; obtain ⟨x, hx⟩ := this y; exact ⟨x, hx⟩
  have hexN : Function.Exact N.subtype g := by
    change Function.Exact g.ker.subtype g
    exact LinearMap.exact_subtype_ker_map g
  have hexK : Function.Exact iK gK := by
    have h := @lTensor_exact S N (S ⊗[P] Ω[P⁄k]) Ω[S⁄k]
      _ _ _ _ _ _ _ N.subtype g (IsLocalRing.ResidueField S) _ _ hexN hgs
    intro y
    exact h y
  have hiKinj : Function.Injective iK := by
    intro a b hab
    have := congrArg (r.baseChange (IsLocalRing.ResidueField S)) hab
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hrincl,
      LinearMap.baseChange_id, LinearMap.id_apply, LinearMap.id_apply] at this
    exact this
  have hdim := LinearMap.finrank_range_add_finrank_ker gK
  rw [LinearMap.range_eq_top.mpr hgKs, finrank_top, LinearMap.exact_iff.mp hexK] at hdim
  have hrange0 : Module.finrank (IsLocalRing.ResidueField S) (LinearMap.range iK) = 0 := by omega
  have hrange : LinearMap.range iK = ⊥ := Submodule.finrank_eq_zero.mp hrange0
  have hKN : ∀ x : (IsLocalRing.ResidueField S) ⊗[S] N, x = 0 := by
    intro x
    apply hiKinj
    rw [map_zero]
    have : iK x ∈ LinearMap.range iK := ⟨x, rfl⟩
    rwa [hrange, Submodule.mem_bot] at this
  have hNfg : N.FG := IsNoetherian.noetherian N
  have hNbot : N = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal S) N hNfg
    · have htop : (IsLocalRing.maximalIdeal S • ⊤ : Submodule S N) = ⊤ := by
        rw [eq_top_iff]
        intro n _
        have e := TensorProduct.quotTensorEquivQuotSMul N (IsLocalRing.maximalIdeal S)
        have h0 : e.symm (Submodule.Quotient.mk n) = 0 := hKN _
        have h1 := congrArg e h0
        rw [LinearEquiv.apply_symm_apply, map_zero] at h1
        exact (Submodule.Quotient.mk_eq_zero _).mp h1
      intro x hx
      have : (⟨x, hx⟩ : N) ∈ (IsLocalRing.maximalIdeal S • ⊤ : Submodule S N) := by
        rw [htop]
        exact Submodule.mem_top
      have := Submodule.mem_map_of_mem (f := N.subtype) this
      rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at this
    · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hcot : ∀ c : (RingHom.ker (algebraMap P S)).Cotangent, c = 0 := by
    intro c
    apply hιinj
    rw [map_zero]
    have : ι c ∈ N := (hmemN _).mpr ⟨c, rfl⟩
    rwa [hNbot, Submodule.mem_bot] at this
  set K : Ideal P := RingHom.ker (algebraMap P S) with hK
  have hKsq : K ≤ K • K := by
    intro x hx
    have := (Ideal.toCotangent_eq_zero K ⟨x, hx⟩).mp (hcot _)
    rwa [pow_two, ← Ideal.smul_eq_mul] at this
  have hKtop : K ≠ ⊤ := by
    intro h
    have : (1 : P) ∈ K := h ▸ Submodule.mem_top
    rw [hK, RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson K K (IsNoetherian.noetherian K) hKsq
    (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact IsLocalRing.le_maximalIdeal hKtop)
end CotangentKernel
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.CotangentKernel
open TensorProduct
universe u
theorem Algebra.ker_algebraMap_eq_bot_of_formallySmooth_of_finrank_le
    {k P S : Type u} [Field k] [CommRing P] [CommRing S] [IsLocalRing P] [IsLocalRing S]
        [IsNoetherianRing P]
    [Algebra k P] [Algebra k S] [Algebra P S] [IsScalarTower k P S]
    [Algebra.FormallySmooth k P] [Algebra.FormallySmooth k S] [Module.Finite P Ω[P⁄k]]
    (hPS : Function.Surjective (algebraMap P S))
    (hrank : Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField S ⊗[S] (S ⊗[P]
        Ω[P⁄k])) ≤
      Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField S ⊗[S] Ω[S⁄k])) :
    RingHom.ker (algebraMap P S) = ⊥ := by
  apply AbelianVarieties.NOSProofs.CotangentKernel.ker_algebraMap_eq_bot_of_formallySmooth_of_finrank_le_s6aux (k := k) (P := P) (S := S) (hPS := hPS) (hrank := hrank) <;> assumption
end
end

section

namespace AbelianVarieties.NOSProofs.SmoothMinimalPrimes

universe u

namespace MinimalPrimes

theorem isSmoothAt_of_forall_linearIndepOn_pow
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
        [IsReduced B]
    (p : ℕ) [ExpChar k p]
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B)
    (H : ∀ s : Finset (Localization.AtPrime 𝔮), LinearIndepOn k id (s : Set
        (Localization.AtPrime 𝔮)) →
      LinearIndepOn k (· ^ p) (s : Set (Localization.AtPrime 𝔮))) :
    Algebra.IsSmoothAt k 𝔮 := by
  classical
  have hrad : ((⊥ : Ideal B).map (algebraMap B (Localization.AtPrime 𝔮))).radical =
      𝔮.map (algebraMap B (Localization.AtPrime 𝔮)) :=
    IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime 𝔮) 𝔮 ⊥ h𝔮
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← hrad, Ideal.map_bot]
    exact nilradical_eq_zero (Localization.AtPrime 𝔮)
  have hfield : IsField (Localization.AtPrime 𝔮) := IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax
  let : Field (Localization.AtPrime 𝔮) := hfield.toField
  have : Algebra.EssFiniteType k (Localization.AtPrime 𝔮) := inferInstance
  change Algebra.FormallySmooth k (Localization.AtPrime 𝔮)
  rcases expChar_is_prime_or_one k p with hprime | hp1
  swap
  · subst hp1
    have : CharZero k := charZero_of_expChar_one' k
    have : PerfectField k := PerfectField.ofCharZero
    exact Algebra.FormallySmooth.of_perfectField
  · obtain ⟨s, hs, hsep⟩ :=
      exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hprime H
    have : Algebra.IsSeparable
        ↥(IntermediateField.adjoin k (Set.range ((↑) : s → Localization.AtPrime 𝔮)))
            (Localization.AtPrime 𝔮) := by
      have hrange : Set.range ((↑) : s → Localization.AtPrime 𝔮) =
          (s : Set (Localization.AtPrime 𝔮)) := by
        ext x
        exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      rw [hrange]
      exact hsep
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

end MinimalPrimes

end SmoothMinimalPrimes
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SmoothMinimalPrimes
universe u
theorem Algebra.isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField
    {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
        [IsReduced B]
    (S : Set (PrimeSpectrum B))
    (hdense : ∀ g : B, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Algebra.FormallySmooth k K ∧ Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K))
    (𝔮 : Ideal B) [𝔮.IsPrime] (h𝔮 : 𝔮 ∈ minimalPrimes B) :
    Algebra.IsSmoothAt k 𝔮 := by
  classical
  obtain ⟨p, hp⟩ := ExpChar.exists k
  rcases hp with ⟨hp0⟩ | ⟨hpp, hpc⟩
  · have : ExpChar k 1 := ExpChar.zero
    apply MinimalPrimes.isSmoothAt_of_forall_linearIndepOn_pow 1 𝔮 h𝔮
    intro s hs
    have heq : (fun x : Localization.AtPrime 𝔮 => x ^ (1 : ℕ)) = fun x => x :=
      funext fun x => pow_one x
    rw [heq]
    exact hs
  · have : ExpChar k p := ExpChar.prime hpp
    refine MinimalPrimes.isSmoothAt_of_forall_linearIndepOn_pow p 𝔮 h𝔮 (fun s hs => ?_)
    refine Algebra.linearIndepOn_pow_localization_atPrime_of_mem_minimalPrimes_of_dense p hpp S
        hdense
      (fun 𝔰 h𝔰 => ?_) 𝔮 h𝔮 s hs
    obtain ⟨K, iF, iA, hK, hne⟩ := hsep 𝔰 h𝔰
    exact ⟨K, iF, iA, fun t ht => @Algebra.FormallySmooth.linearIndepOn_pow_of_linearIndepOn_id k
        K _ iF iA hK p hpp _ t ht, hne⟩
end
end

section

namespace AbelianVarieties.NOSProofs.SmoothFreeLocus

open TensorProduct

universe u

end SmoothFreeLocus
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SmoothFreeLocus
open TensorProduct
universe u
theorem Algebra.isOpen_setOf_isSmoothAt_and_mem_freeLocus_and_minimalPrimes_subset
    {k : Type u} [Field k] {A : Type u} [CommRing A] (M : Type u) [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] (J : Ideal A)
    [Algebra k (A ⧸ J)] [Algebra.FiniteType k (A ⧸ J)] [IsReduced (A ⧸ J)]
    (S : Set (PrimeSpectrum (A ⧸ J)))
    (hdense : ∀ g : A ⧸ J, (∀ 𝔰 ∈ S, g ∈ 𝔰.asIdeal) → g = 0)
    (hsep : ∀ 𝔰 ∈ S, ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Algebra.FormallySmooth k K ∧ Nonempty (𝔰.asIdeal.ResidueField →ₐ[k] K)) :
    IsOpen {𝔮 : PrimeSpectrum (A ⧸ J) | Algebra.IsSmoothAt k 𝔮.asIdeal ∧
      𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M)} ∧
    ∀ 𝔮 : PrimeSpectrum (A ⧸ J), 𝔮.asIdeal ∈ minimalPrimes (A ⧸ J) →
      Algebra.IsSmoothAt k 𝔮.asIdeal ∧ 𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M) := by
  classical
  have : Algebra.FinitePresentation k (A ⧸ J) := Algebra.FinitePresentation.of_finiteType.mp
      inferInstance
  refine ⟨?_, ?_⟩
  · have h1 : IsOpen (Algebra.smoothLocus k (A ⧸ J)) := Algebra.isOpen_smoothLocus
    have h2 : IsOpen (Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M)) := Module.isOpen_freeLocus
    have : {𝔮 : PrimeSpectrum (A ⧸ J) | Algebra.IsSmoothAt k 𝔮.asIdeal ∧
        𝔮 ∈ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M)} =
        Algebra.smoothLocus k (A ⧸ J) ∩ Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] M) := by
      ext 𝔮; rfl
    rw [this]
    exact h1.inter h2
  · intro 𝔮 h𝔮
    refine ⟨Algebra.isSmoothAt_of_mem_minimalPrimes_of_dense_of_formallySmooth_residueField S
        hdense hsep 𝔮.asIdeal h𝔮, ?_⟩
    rw [Module.mem_freeLocus]
    have : Ring.KrullDimLE 0 (Localization.AtPrime 𝔮.asIdeal) :=
      Ring.KrullDimLE.of_isLocalization 𝔮.asIdeal h𝔮 (Localization.AtPrime 𝔮.asIdeal)
    let hF : Field (Localization.AtPrime 𝔮.asIdeal) := Ring.KrullDimLE.isField_of_isReduced.toField
    exact Module.Free.of_divisionRing (Localization.AtPrime 𝔮.asIdeal) _
end
end

section

namespace AbelianVarieties.NOSProofs.SmoothDescent

universe u

open TensorProduct

namespace Descent

theorem projective_kaehlerDifferential_of_faithfullyFlat (R A B : Type u) [CommRing R] [CommRing
    A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Module.FinitePresentation A Ω[A⁄R]] [Module.FaithfullyFlat A B]
    [Algebra.FormallySmooth A B] [Algebra.FormallySmooth R B] :
    Module.Projective A Ω[A⁄R] := by
  have hex : Function.Exact (KaehlerDifferential.mapBaseChange R A B) (KaehlerDifferential.map R A
      B B) :=
    KaehlerDifferential.exact_mapBaseChange_map R A B
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R A B) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B x).mp hx
    have : Subsingleton (Algebra.H1Cotangent A B) := Algebra.FormallySmooth.subsingleton_h1Cotangent
    rw [Subsingleton.elim y 0, map_zero]
  have hsurj : Function.Surjective (KaehlerDifferential.map R A B B) :=
      KaehlerDifferential.map_surjective R A B
  have : Module.Projective B Ω[B⁄A] := (Algebra.formallySmooth_iff A B).mp inferInstance |>.1
  have : Module.Projective B Ω[B⁄R] := (Algebra.formallySmooth_iff R B).mp inferInstance |>.1
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (KaehlerDifferential.map R A B B)
      LinearMap.id hsurj
  obtain ⟨e, he₁, -⟩ := hex.splitSurjectiveEquiv hinj ⟨l, hl⟩
  have : Module.Projective B (B ⊗[A] Ω[A⁄R]) := by
    refine Module.Projective.of_split (KaehlerDifferential.mapBaseChange R A B)
      ((LinearMap.fst B _ _).comp e.toLinearMap) ?_
    rw [he₁]
    apply LinearMap.ext
    intro x
    change (e (e.symm (x, 0))).1 = x
    exact congrArg Prod.fst (e.apply_symm_apply (x, 0))
  have : Module.Flat A Ω[A⁄R] := Module.Flat.of_flat_tensorProduct A Ω[A⁄R] B
  exact Module.Flat.projective_of_finitePresentation

end Descent

end SmoothDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SmoothDescent
universe u
open TensorProduct
theorem
    Algebra.IsSmoothAt.of_isSmoothAt_of_smooth (R S T : Type u) [CommRing R] [CommRing S]
        [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.FinitePresentation R S] [Algebra.Smooth S T] (𝔓 : Ideal T) [𝔓.IsPrime]
    (h : Algebra.IsSmoothAt R 𝔓) (𝔭 : Ideal S) [𝔭.IsPrime] (h𝔭 : 𝔓.under S = 𝔭) :
    Algebra.IsSmoothAt R 𝔭 := by
  subst h𝔭
  have : 𝔓.LiesOver (𝔓.under S) := ⟨rfl⟩
  let algAB : Algebra (Localization.AtPrime (𝔓.under S)) (Localization.AtPrime 𝔓) :=
    Localization.AtPrime.algebraOfLiesOver (𝔓.under S) 𝔓
  let A := Localization.AtPrime (𝔓.under S)
  let B := Localization.AtPrime 𝔓
  have : Algebra.FormallySmooth R B := h
  have : Module.Flat A B := inferInstance
  have : IsLocalHom (algebraMap A B) :=
    inferInstanceAs (IsLocalHom (Localization.localRingHom (𝔓.under S) 𝔓 (algebraMap S T)
        Ideal.LiesOver.over))
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Algebra.FormallySmooth S B := inferInstance
  have : Algebra.FormallySmooth A B := Algebra.FormallySmooth.localization_base (𝔓.under
      S).primeCompl
  have : Algebra.FormallyEtale S A := Algebra.FormallyEtale.of_isLocalization (𝔓.under S).primeCompl
  have : Module.FinitePresentation A Ω[A⁄R] :=
    Module.FinitePresentation.of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S A)
  change Algebra.FormallySmooth R A
  rw [Algebra.formallySmooth_iff]
  refine ⟨Descent.projective_kaehlerDifferential_of_faithfullyFlat R A B, ?_⟩
  have eA : A ⊗[S] Algebra.H1Cotangent R S ≃ₗ[A] Algebra.H1Cotangent R A :=
    Algebra.tensorH1CotangentOfIsLocalization R A (𝔓.under S).primeCompl
  rw [← eA.toEquiv.subsingleton_congr]
  have e1 : B ⊗[A] (A ⊗[S] Algebra.H1Cotangent R S) ≃ₗ[B] B ⊗[T] (T ⊗[S] Algebra.H1Cotangent R S) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange S A B B (Algebra.H1Cotangent R S)
      ≪≫ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange S T B B (Algebra.H1Cotangent R
          S)).symm
  have eB : B ⊗[T] Algebra.H1Cotangent R T ≃ₗ[B] Algebra.H1Cotangent R B :=
    Algebra.tensorH1CotangentOfIsLocalization R B 𝔓.primeCompl
  have : Subsingleton (Algebra.H1Cotangent R B) := Algebra.FormallySmooth.subsingleton_h1Cotangent
  have : Module.Flat T B := inferInstance
  have hinj : Function.Injective
      (((Algebra.H1Cotangent.map R R S T).liftBaseChange T).baseChange B :
        B ⊗[T] (T ⊗[S] Algebra.H1Cotangent R S) →ₗ[B] B ⊗[T] Algebra.H1Cotangent R T) :=
    Module.Flat.lTensor_preserves_injective_linearMap _
      (Algebra.H1Cotangent.liftBaseChange_map_injective_of_smooth R S T)
  have : Subsingleton (B ⊗[A] (A ⊗[S] Algebra.H1Cotangent R S)) := by
    rw [e1.toEquiv.subsingleton_congr]
    exact (eB.toEquiv.injective.comp hinj).subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality A B (A ⊗[S] Algebra.H1Cotangent R S)
end
end

end Src_DotTwoNeronPort031
