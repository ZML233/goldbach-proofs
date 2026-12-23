import Conjectures.Erdos.MerelEndomorphismRank.Cancellation
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M045
import Conjectures.Erdos.MerelMaximalWeil.M048
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M050
import Conjectures.Erdos.MerelMaximalWeil.M051
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M056

section Src_DotTwoChevalleyNativePowerFactorDraft

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.ChevalleyNativePowerFactorDraft
noncomputable section
universe u

open MarkedChevalleyActionDraft NativeExactKernelFactorDraft NativePowerBaseChangeDraft

theorem exists_geometric_power_factor
    {k : Type u} [Field k] (J : MarkedChevalleyActionDraft.CG k) [QuasiCompact J.X.hom]
    (E : ActualChevalley J) (n : ℕ) (hn : (𝟙 E.affine.X : E.affine.X ⟶ E.affine.X) ^ n = 1) :
    ∃ z : E.quotient.X.left ⟶ J.X.left,
      carrierSchemeMap E.projection ≫ z = (nativePower J n).hom.hom.hom.left ∧
      z ≫ J.X.hom = E.quotient.X.hom ∧
      IsSchemeTheoreticallyDominant (carrierSchemeMap E.projection) := by
  let i : E.affine.X ⟶ J.X := carrierMap E.inclusion
  let q : J.X ⟶ E.quotient.X := carrierMap E.projection
  let f : J.X ⟶ J.X := (nativePower J n).hom.hom.hom
  let _ : IsMonHom i := E.inclusion.hom.hom.isMonHom_hom
  let _ : IsMonHom q := E.projection.hom.hom.isMonHom_hom
  let _ : IsMonHom f := (nativePower J n).hom.hom.isMonHom_hom
  let _ : SmoothOfRelativeDimension E.h q.left := E.projection_dim
  let _ : Smooth q.left := SmoothOfRelativeDimension.smooth E.h q.left
  let _ : Surjective q.left := E.projection_surjective
  let _ : QuasiCompact (q.left ≫ E.quotient.X.hom) := by
    rw [Over.w q]
    infer_instance
  let _ : IsProper E.quotient.X.hom := E.quotient_proper
  let _ : QuasiCompact q.left := QuasiCompact.of_comp _ E.quotient.X.hom
  let _ : SmoothOfRelativeDimension E.a E.quotient.X.hom := E.quotient_dim
  let _ : Smooth E.quotient.X.hom :=
    SmoothOfRelativeDimension.smooth E.a E.quotient.X.hom
  let _ : IsReduced E.quotient.X.left := isReduced_of_smooth_of_field E.quotient.X.hom
  have hdom : IsSchemeTheoreticallyDominant q.left :=
    IsSchemeTheoreticallyDominant.of_isDominant q.left
  have hkill : i ≫ f = 1 := calc
    _ = i ^ n := nativePower_point J n i
    _ = ((𝟙 E.affine.X) ^ n) ≫ i := by rw [MonObj.pow_comp, Category.id_comp]
    _ = 1 := by rw [hn, MonObj.one_comp]
  have hK (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ J.X) (hx : x ≫ q = 1) :
      ∃ z : T ⟶ E.affine.X, z ≫ i = x :=
    (E.kernelPoints T x).mp hx
  obtain ⟨z, hz, hzbase⟩ := exists_native_factor_of_unit_on_kernel i q f hK hkill
  exact ⟨z, hz, hzbase, hdom⟩

end
end DotTwoMerel.ChevalleyNativePowerFactorDraft

end Src_DotTwoChevalleyNativePowerFactorDraft

section Src_DotTwoChevalleyPort014

section ProofImplementation

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

namespace AlgebraicCurves.Geometry.Picard.Proofs
namespace exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle

universe u

noncomputable section

namespace AlgebraicGeometry

namespace WeilExtField
namespace EXT

theorem valuationRing_stalk_of_ringKrullDim_le_one (k : Type u) [Field k] {X : Scheme.{u}}
  [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of k)) [Smooth g] (x : X)
    (hx : ringKrullDim (X.presheaf.stalk x) ≤ 1) : ValuationRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨-, hic⟩ :=
    AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field g x
  have : IsNoetherianRing (X.presheaf.stalk x) := inferInstance
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr hx
  have key := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.presheaf.stalk x)).out 4 2
  exact key.mp ⟨hic, fun P hP hP' => IsLocalRing.eq_maximalIdeal (hP'.isMaximal_of_ne_bot hP)⟩

open GoodReductionJacobian.RelativeGroupLaw in
theorem main
    {k : Type u} [Field k] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of k))
    [Smooth g] [IsSeparated g] [QuasiCompact g] [IrreducibleSpace X]
    {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (hA : AbelianSchemePropertyBundle k fA)
    {U : Scheme.{u}} (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U]
    (φ : U ⟶ A) (hφ : φ ≫ fA = u ≫ g) :
    ∃ ψ : X ⟶ A, ψ ≫ fA = g ∧ u ≫ ψ = φ := by
  classical
  obtain ⟨L⟩ := hA.hasGroupLaw
  have : IsProper fA := hA.proper
  have : IsReduced X := AlgebraicGeometry.isReduced_of_smooth_of_field g
  have : IsIntegral X := (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr ⟨‹_›, ‹_›⟩
  have : A.IsSeparated := ⟨by rw [← terminal.comp_from fA]; infer_instance⟩
  let U₀ : X.Opens := u.opensRange
  have hU₀ne : (U₀ : Set X).Nonempty := ⟨u.base (Classical.arbitrary U), ⟨_, rfl⟩⟩
  have hU₀d : Dense (U₀ : Set X) := U₀.2.dense hU₀ne
  let e := u.isoOpensRange
  let φ₀ : (U₀ : Scheme.{u}) ⟶ A := e.inv ≫ φ
  have hι : e.hom ≫ U₀.ι = u := u.isoOpensRange_hom_ι
  have hι' : e.inv ≫ u = U₀.ι := u.isoOpensRange_inv_comp
  have hφ₀ : φ₀ ≫ fA = U₀.ι ≫ g := by
    change (e.inv ≫ φ) ≫ fA = U₀.ι ≫ g
    rw [Category.assoc, hφ, ← Category.assoc, hι']
  let pm : X.PartialMap A := ⟨U₀, hU₀d, φ₀⟩
  let r := pm.toRationalMap
  let : X.Over (Spec (CommRingCat.of k)) := ⟨g⟩
  let : A.Over (Spec (CommRingCat.of k)) := ⟨fA⟩
  have hpm : pm.IsOver g fA := by
    rw [Scheme.PartialMap.isOver_iff, Scheme.PartialMap.compHom_hom]
    exact hφ₀
  have hr : r.IsOver g fA := ⟨⟨pm, hpm, rfl⟩⟩
  let w := r.toPartialMap
  have hwover : w.IsOver g fA :=
    Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp
      (by rw [Scheme.RationalMap.toRationalMap_toPartialMap]; exact hr)
  have hw : w.hom ≫ fA = r.domain.ι ≫ g := by
    have h := Scheme.PartialMap.isOver_iff.mp hwover
    rwa [Scheme.PartialMap.compHom_hom] at h
  have hexist : ValuativeCriterion.Existence fA := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) fA := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  have hV1 : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ r.domain := fun x hx =>
    Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk g fA hexist pm hφ₀ x
      (valuationRing_stalk_of_ringKrullDim_le_one k g x hx)
  obtain ⟨W, d, hΔ, hrec⟩ :=
    exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
      k L g r.domain hV1 ⟨w.hom, hw⟩
  obtain ⟨ψ, hψ⟩ :=
    exists_extension_of_diagonal_difference_extension_of_dense
      k L g r.domain r.dense_domain ⟨w.hom, hw⟩ W d ⟨hΔ, hrec⟩
  refine ⟨ψ.1, ψ.2, ?_⟩
  have hUV : U₀ ≤ r.domain := pm.le_domain_toRationalMap
  have hres : X.homOfLE hUV ≫ w.hom = φ₀ := by
    exact Scheme.PartialMap.toPartialMap_toRationalMap_restrict pm
  have hψ' : r.domain.ι ≫ ψ.1 = w.hom := hψ
  calc u ≫ ψ.1 = e.hom ≫ U₀.ι ≫ ψ.1 := by rw [← Category.assoc, hι]
    _ = e.hom ≫ (X.homOfLE hUV ≫ r.domain.ι) ≫ ψ.1 := by rw [Scheme.homOfLE_ι]
    _ = e.hom ≫ X.homOfLE hUV ≫ w.hom := by rw [Category.assoc, hψ']
    _ = e.hom ≫ φ₀ := by rw [hres]
    _ = φ := e.hom_inv_id_assoc φ

end AlgebraicGeometry.WeilExtField.EXT

end

end exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle
end AlgebraicCurves.Geometry.Picard.Proofs

universe u

theorem AlgebraicGeometry.exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle
    {k : Type u} [Field k] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of k))
    [Smooth g] [IsSeparated g] [QuasiCompact g] [IrreducibleSpace X]
    {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (hA : AbelianSchemePropertyBundle k fA)
    {U : Scheme.{u}} (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U]
    (φ : U ⟶ A) (hφ : φ ≫ fA = u ≫ g) :
    ∃ ψ : X ⟶ A, ψ ≫ fA = g ∧ u ≫ ψ = φ :=
  AlgebraicCurves.Geometry.Picard.Proofs.exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle.AlgebraicGeometry.WeilExtField.EXT.main g hA u φ hφ
end ProofImplementation

end Src_DotTwoChevalleyPort014

section Src_DotTwoChevalleyPort045

section ProofImplementation


noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset_of_field {K : Type u} [Field
  K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (F : Finset C) :
    ∃ U : C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by
  classical
  let := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := K)
  obtain ⟨φ, hφ⟩ := AlgebraicCurve.exists_isFinite_hom_proj_of_isProper c
  have := hφ
  obtain ⟨W, hW, hWF⟩ := AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_isImmersion_proj
    (MvPolynomial.homogeneousSubmodule (Fin 2) K) (𝟙 (Proj _)) (F.image φ)
  refine ⟨φ ⁻¹ᵁ W, hW.preimage φ, fun x hx => ?_⟩
  exact hWF (φ x) (Finset.mem_image_of_mem _ hx)
end
end ProofImplementation

end Src_DotTwoChevalleyPort045

section Src_DotTwoCyclotomicResidueFrobDraft

namespace DotTwoMerel

theorem cyclotomicMod_val_eq_of_residue_frob
    {K C Ω R k : Type} [Field K] [Field C] [Algebra K C] [Field Ω]
    [CommRing R] [IsDomain R] [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] [∀ j : ℕ, HasEnoughRootsOfUnity C (ℓ ^ j)]
    (n q : ℕ) (σ : C ≃ₐ[K] C) {ζ : C} (hζ : IsPrimitiveRoot ζ (ℓ ^ n))
    (ι : C →+* Ω) (j : R →+* Ω) (hj : Function.Injective j)
    (r : R →+* k) (hn : ((ℓ ^ n : ℕ) : k) ≠ 0)
    (t u : R) (ht : j t = ι ζ) (hu : j u = ι (σ ζ)) (hF : r u = (r t)^q) :
    ((padicUnitReduce ℓ n (galCyclotomic K C ℓ σ) : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) = (q : ZMod (ℓ ^ n)) := by
  letI : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let a : ZMod (ℓ ^ n) := (padicUnitReduce ℓ n (galCyclotomic K C ℓ σ) : (ZMod (ℓ ^ n))ˣ)
  let ρ : C ≃+* C := MulSemiringAction.toRingAut (C ≃ₐ[K] C) C σ
  have ht0 : IsPrimitiveRoot t (ℓ ^ n) := by
    refine ⟨hj (by rw [map_pow, ht, ← map_pow, hζ.pow_eq_one, map_one, map_one]), ?_⟩
    intro m hm
    apply hζ.dvd_of_pow_eq_one
    apply ι.injective
    simpa only [map_pow, ht, map_one] using congrArg j hm
  have hbar := DotTwoResidue.isPrimitiveRoot_map_of_ne_zero r hn ht0
  have hpow : t ^ a.val = u := by
    apply hj
    rw [map_pow, ht, hu, ← map_pow]
    exact congrArg ι (cyclotomicCharacter.spec ℓ ρ ζ hζ.pow_eq_one).symm
  have he : r t ^ a.val = r t ^ (q : ZMod (ℓ ^ n)).val := calc
    _ = r u := by rw [← map_pow, hpow]
    _ = r t ^ q := hF
    _ = _ := by rw [ZMod.val_natCast]; exact pow_eq_pow_mod q hbar.pow_eq_one
  exact ZMod.val_injective _ (hbar.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he)
end DotTwoMerel

end Src_DotTwoCyclotomicResidueFrobDraft

section Src_DotTwoFiniteInertialPowerDraft

namespace DotTwoMerel
open RamificationTheory.HilbertRamification.ValuationSubring
open RamificationTheory.HilbertRamification.DiscreteValuationRing

theorem finite_inertial_conj_div_pow_has_p_power
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (V : ValuationSubring E) [IsDiscreteValuationRing V]
    (p q : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField V) p]
    [Finite (decompositionGroup K V)]
    (g : decompositionGroup K V)
    (s : (IsLocalRing.maximalIdeal V).inertia (decompositionGroup K V))
    (hg : ∀ a : IsLocalRing.ResidueField V, g • a = a ^ q) :
    ∃ a : ℕ, ((g * (s : decompositionGroup K V) * g⁻¹) *
      ((s : decompositionGroup K V) ^ q)⁻¹) ^ (p ^ a) = 1 := by
  let D := decompositionGroup K V
  let I := (IsLocalRing.maximalIdeal V).inertia D
  letI : I.Normal := maximalIdeal_inertia_normal V D
  let τ : I := MulAut.conjNormal g s
  let d : I := τ * (s ^ q)⁻¹
  let χ := inertiaResidueCharacter V D
  have hχ : χ τ = χ s ^ q := by
    calc
      χ τ = Units.map (MulSemiringAction.toRingHom D (IsLocalRing.ResidueField V) g).toMonoidHom
          (χ s) := inertiaResidueCharacter_conj V D g s
      _ = χ s ^ q := by
        apply Units.ext
        exact hg ((χ s : (IsLocalRing.ResidueField V)ˣ) : IsLocalRing.ResidueField V)
  let W := principalUnitInertia V D
  have hd : d ∈ W := by
    change d ∈ principalUnitInertia V D
    rw [principalUnitInertia_eq_character_ker, MonoidHom.mem_ker]
    change χ (τ * (s ^ q)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, hχ, mul_inv_cancel]
  obtain ⟨a, ha⟩ := (principalUnitInertia_isPGroup_of_residueChar K V p) ⟨d, hd⟩
  let j : W →* D := I.subtype.comp W.subtype
  have h := congrArg j ha
  rw [map_pow, map_one] at h
  exact ⟨a, h⟩

end DotTwoMerel

end Src_DotTwoFiniteInertialPowerDraft

section Src_DotTwoFiniteRatioFrobeniusDraft

open NumberField IsDedekindDomain

namespace DotTwoMerel

noncomputable def numberFieldArithFrobAt (K E : Type*)
    [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    (w : HeightOneSpectrum (𝓞 E)) : E ≃ₐ[K] E := by
  letI : w.asIdeal.IsPrime := w.isPrime
  letI : Finite ((𝓞 E) ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  exact arithFrobAt (𝓞 K) (E ≃ₐ[K] E) w.asIdeal

theorem numberFieldArithFrobAt_spec (K E : Type*)
    [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    (w : HeightOneSpectrum (𝓞 E)) :
    (RingOfIntegers.mapAlgHom (numberFieldArithFrobAt K E w)).IsArithFrobAt w.asIdeal := by
  letI : w.asIdeal.IsPrime := w.isPrime
  letI : Finite ((𝓞 E) ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  exact IsArithFrobAt.arithFrobAt (𝓞 K) (E ≃ₐ[K] E) w.asIdeal

theorem exists_unramified_outside_finset (K L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w : HeightOneSpectrum (𝓞 L),
      w.under (𝓞 K) ∉ S → Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  classical
  have hd : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hfin := Ideal.finite_factors hd
  refine ⟨hfin.toFinset.image (HeightOneSpectrum.under (𝓞 K)), ?_⟩
  intro w hw
  letI : w.asIdeal.IsPrime := w.isPrime
  refine (not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L) (P := w.asIdeal)).mp ?_
  intro h
  exact hw (Finset.mem_image.mpr ⟨w, (Set.Finite.mem_toFinset _).mpr h, rfl⟩)

theorem finite_ratio_eq_one_of_cofinite_frob (K E C : Type*)
    [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E] [Group C]
    (δ : (E ≃ₐ[K] E) →* C) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hδ : ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 K) ∉ S →
      δ (numberFieldArithFrobAt K E w) = 1) : δ = 1 := by
  classical
  let L := IntermediateField.fixedField δ.ker
  letI : IsGalois K L := IsGalois.of_fixedField_normal_subgroup δ.ker
  letI : NumberField L := NumberField.of_module_finite K L
  let r : (E ≃ₐ[K] E) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have hr (σ : E ≃ₐ[K] E) : r σ = 1 ↔ δ σ = 1 := by
    change σ ∈ (AlgEquiv.restrictNormalHom L).ker ↔ σ ∈ δ.ker
    rw [L.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  apply ratio_eq_one_of_finrank_one r δ hr
  obtain ⟨T, hT⟩ := exists_unramified_outside_finset K L
  refine DotTwoFrobeniusDensity.finrank_eq_one_of_cofinite_unramified_degree_one K L (S ∪ T) ?_ ?_
  · intro b hb
    exact hT b (fun h => hb (Finset.mem_union_right S h))
  · intro b hb
    letI : b.asIdeal.IsMaximal := b.isMaximal
    obtain ⟨Q, hQ, hQb⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) b.asIdeal
    letI : Q.LiesOver b.asIdeal := hQb
    let w : HeightOneSpectrum (𝓞 E) :=
      ⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot b.ne_bot Q⟩
    have hwb : w.under (𝓞 L) = b := HeightOneSpectrum.ext hQb.over.symm
    have hwK : w.under (𝓞 K) = b.under (𝓞 K) := by
      apply HeightOneSpectrum.ext
      change Q.under (𝓞 K) = b.asIdeal.under (𝓞 K)
      rw [hQb.over, Ideal.under_under]
    have hwS : w.under (𝓞 K) ∉ S := fun h => hb (Finset.mem_union_left T (hwK ▸ h))
    let σ := numberFieldArithFrobAt K E w
    have hσ : AlgEquiv.restrictNormalHom L σ = 1 := (hr σ).mpr (hδ w hwS)
    have hd := inertiaDeg_under_eq_one_of_frob_restrict_eq_one K E L w σ
      (numberFieldArithFrobAt_spec K E w) hσ
    rwa [hwb] at hd

end DotTwoMerel

end Src_DotTwoFiniteRatioFrobeniusDraft

section Src_DotTwoGeometricIdentitySectionActionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace DotTwoMerel

universe u

theorem geometricFibreCoefficientAction_on_section {R k : Type u} [CommRing R] [Field k]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) [IsIso a] (ha : a ≫ b = b)
    (p : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (pullback.snd f b)) :
    let A := geometricFibreCoefficientAction f b a ha
    let s := a ≫ p.1 ≫ inv A
    s ≫ pullback.snd f b = 𝟙 _ ∧ s ≫ pullback.fst f b = a ≫ (p.1 ≫ pullback.fst f b) := by
  intro A s
  have h₁ : A ≫ pullback.fst f b = pullback.fst f b := by simp [A, geometricFibreCoefficientAction]
  have h₂ : A ≫ pullback.snd f b = pullback.snd f b ≫ a := by simp [A, geometricFibreCoefficientAction]
  have hi₁ : inv A ≫ pullback.fst f b = pullback.fst f b := by
    apply (cancel_epi A).mp
    rw [IsIso.hom_inv_id_assoc, h₁]
  have hi₂ : inv A ≫ pullback.snd f b = pullback.snd f b ≫ inv a := by
    apply (cancel_epi A).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, h₂, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  constructor
  · change (a ≫ p.1 ≫ inv A) ≫ pullback.snd f b = 𝟙 _
    simp only [Category.assoc, hi₂]
    rw [← Category.assoc p.1, p.2, Category.id_comp, IsIso.hom_inv_id]
  · change (a ≫ p.1 ≫ inv A) ≫ pullback.fst f b = _
    simp only [Category.assoc, hi₁]

theorem geometricIdentityCoefficientAction_on_section {R k : Type u} [CommRing R] [Field k]
    {X H : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) [IsIso a] (ha : a ≫ b = b)
    (c : H ⟶ pullback f b) (e : H ≅ H)
    (he : e.hom ≫ c = c ≫ geometricFibreCoefficientAction f b a ha)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c ≫ pullback.snd f b)) :
    let A := geometricFibreCoefficientAction f b a ha
    let s := a ≫ x.1 ≫ e.inv
    s ≫ (c ≫ pullback.snd f b) = 𝟙 _ ∧ s ≫ c = a ≫ (x.1 ≫ c) ≫ inv A := by
  intro A s
  have hh : e.inv ≫ c = c ≫ inv A := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, he, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hs : s ≫ c = a ≫ (x.1 ≫ c) ≫ inv A := by
    change (a ≫ x.1 ≫ e.inv) ≫ c = a ≫ (x.1 ≫ c) ≫ inv A
    simp only [Category.assoc, hh]
  let p : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (pullback.snd f b) :=
    ⟨x.1 ≫ c, (Category.assoc _ _ _).trans x.2⟩
  have hp := (geometricFibreCoefficientAction_on_section b a ha p).1
  exact ⟨by rw [← Category.assoc, hs]; exact hp, hs⟩

end DotTwoMerel

end Src_DotTwoGeometricIdentitySectionActionDraft

section Src_DotTwoHenselianUnitTorsionDraft

open AlgebraicGeometry CategoryTheory
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel

universe u

theorem henselianRelativeTorsion_residue_existsUnique_of_isUnit
    {R V : Type} [CommRing R] [IsLocalRing R] [CommRing V] [HenselianLocalRing V]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of R)} [Smooth f]
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (t : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (hn : IsUnit (n : R)) :
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue V))
    ∀ (y : SchemeHomOver (r ≫ t) f), L.IsTorsionPoint (r ≫ t) n y →
      ∃! x : SchemeHomOver t f, L.IsTorsionPoint t n x ∧ r ≫ x.1 = y.1 := by
  obtain ⟨d, hd⟩ := L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  letI : SmoothOfRelativeDimension d f := hd
  letI : Etale (L.schemeNsmul n) :=
    L.etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension hc d n hn
  exact henselianRelativeTorsion_residue_existsUnique L t n

theorem separated_valuation_generic_restriction_injective
    {V Ω : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field Ω] [Algebra V Ω] [IsFractionRing V Ω]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]
    (b : Spec (CommRingCat.of V) ⟶ Y)
    {x y : Spec (CommRingCat.of V) ⟶ X}
    (hx : x ≫ f = b) (hy : y ≫ f = b)
    (h : Spec.map (CommRingCat.ofHom (algebraMap V Ω)) ≫ x =
      Spec.map (CommRingCat.ofHom (algebraMap V Ω)) ≫ y) :
    x = y := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap V Ω))
  let q : ValuativeCommSq f := {
    R := V
    K := Ω
    i₁ := j ≫ x
    i₂ := b
    commSq := ⟨by rw [Category.assoc, hx]⟩ }
  let qx : q.commSq.LiftStruct := ⟨x, rfl, hx⟩
  let qy : q.commSq.LiftStruct := ⟨y, h.symm, hy⟩
  exact congrArg (fun s : q.commSq.LiftStruct => s.l)
    ((IsSeparated.valuativeCriterion f q).elim qx qy)

theorem relative_valuation_generic_restriction_injective
    {R V Ω : Type u} [CommRing R] [CommRing V] [IsDomain V] [ValuationRing V]
    [Field Ω] [Algebra V Ω] [IsFractionRing V Ω]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f]
    (t : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of R)) :
    Function.Injective (GoodReductionJacobian.schemeHomOverComp (f := f) (t := t)
      (Spec.map (CommRingCat.ofHom (algebraMap V Ω))) rfl) := by
  intro x y h
  apply Subtype.ext
  exact separated_valuation_generic_restriction_injective f t x.2 y.2
    (congrArg Subtype.val h)

end DotTwoMerel

end Src_DotTwoHenselianUnitTorsionDraft

section Src_DotTwoNeronPort152

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_IsFrameOn_nonempty_pullback_iso_unit

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace Modules
open Modules

namespace FrameBridge

open FrameBridge
  (restrictFunctor' restrictFunctor'IsoPullback)

open Opposite TopologicalSpace

variable {X : Scheme.{u}}

section restrict

variable (W : X.Opens)

lemma image_le (W' : (W : Scheme.{u}).Opens) : W.ι ''ᵁ W' ≤ W :=
  (W.ι.image_le_opensRange W').trans_eq W.opensRange_ι

abbrev secX (W' : (W : Scheme.{u}).Opens) (a : Γ(W, W')) : Γ(X, W.ι ''ᵁ W') := a

end restrict

section smulHom

variable (N : X.Modules) (W : X.Opens) (τ : Γ(N, W))

def smulSectionHom : SheafOfModules.unit ((W : X.Opens) : Scheme.{u}).ringCatSheaf ⟶
    (restrictFunctor' W).obj N :=
  ⟨{ app := fun W' => by
       change ModuleCat.of Γ(X, W.ι ''ᵁ W'.unop) Γ(X, W.ι ''ᵁ W'.unop) ⟶
         ModuleCat.of Γ(X, W.ι ''ᵁ W'.unop) Γ(N, W.ι ''ᵁ W'.unop)
       exact ModuleCat.ofHom
         { toFun := fun a =>
             (secX W W'.unop a • N.presheaf.map (homOfLE (image_le W W'.unop)).op τ : Γ(N, W.ι
                 ''ᵁ W'.unop))
           map_add' := fun a b => add_smul (secX W W'.unop a) (secX W W'.unop b) _
           map_smul' := fun r a => mul_smul (secX W W'.unop r) (secX W W'.unop a) _ }
     naturality := fun {W' W''} i => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro a
       change secX W W''.unop (X.presheaf.map (W.ι.opensFunctor.map i.unop).op (secX W W'.unop a)) •
           N.presheaf.map (homOfLE (image_le W W''.unop)).op τ =
         N.presheaf.map (W.ι.opensFunctor.map i.unop).op
           (secX W W'.unop a • N.presheaf.map (homOfLE (image_le W W'.unop)).op τ)
       rw [Scheme.Modules.map_smul]
       congr 1
       change _ = (N.presheaf.map _ ≫ N.presheaf.map _) τ
       rw [← N.presheaf.map_comp]
       rfl }⟩

lemma smulSectionHom_app_apply (W' : (((W : X.Opens) : Scheme.{u}).Opens)ᵒᵖ) (a : Γ(W, W'.unop)) :
    (smulSectionHom N W τ).val.app W' a =
      secX W W'.unop a • N.presheaf.map (homOfLE (image_le W W'.unop)).op τ := rfl

variable {N W τ}

lemma isIso_smulSectionHom_of_bijective
    (hb : ∀ W' : (((W : X.Opens) : Scheme.{u}).Opens)ᵒᵖ, Function.Bijective ((smulSectionHom N W
        τ).val.app W')) :
    IsIso (smulSectionHom N W τ) := by
  set ψ := smulSectionHom N W τ
  have h₂ : IsIso ((PresheafOfModules.toPresheaf _).map ((SheafOfModules.forget _).map ψ)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro W'
    have : IsIso ((CategoryTheory.forget Ab).map
        (((PresheafOfModules.toPresheaf _).map ((SheafOfModules.forget _).map ψ)).app W')) :=
      (isIso_iff_bijective _).2 (hb W')
    exact isIso_of_reflects_iso _ (CategoryTheory.forget Ab)
  have := (SheafOfModules.fullyFaithfulForget (((W : X.Opens) :
      Scheme.{u}).ringCatSheaf)).reflectsIsomorphisms
  have h₃ := isIso_of_reflects_iso ((SheafOfModules.forget _).map ψ)
      (PresheafOfModules.toPresheaf _)
  exact isIso_of_reflects_iso ψ (SheafOfModules.forget _)

end smulHom

variable {M : X.Modules} {U V : X.Opens} {s : Γ(M, U)}

theorem isIso_smulSectionHom (h : IsFrameOn s V) (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) :
    IsIso (smulSectionHom M W (M.presheaf.map (homOfLE hWU).op s)) := by
  apply isIso_smulSectionHom_of_bijective
  intro W'
  have e : M.presheaf.map (homOfLE (image_le W W'.unop)).op (M.presheaf.map (homOfLE hWU).op s) =
      M.presheaf.map (homOfLE ((image_le W W'.unop).trans hWU)).op s := by
    change (M.presheaf.map _ ≫ M.presheaf.map _) s = _
    rw [← M.presheaf.map_comp]
    rfl
  have hb := h ((image_le W W'.unop).trans hWU) ((image_le W W'.unop).trans hWV)
  rw [← e] at hb
  exact hb

theorem nonempty_pullback_iso_unit (h : IsFrameOn s V) (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) :
    Nonempty ((Scheme.Modules.pullback W.ι).obj M ≅ SheafOfModules.unit (W :
        Scheme.{u}).ringCatSheaf) :=
  haveI := isIso_smulSectionHom h W hWU hWV
  ⟨((restrictFunctor'IsoPullback W).symm.app M) ≪≫
    (asIso (smulSectionHom M W (M.presheaf.map (homOfLE hWU).op s))).symm⟩

end FrameBridge

end AlgebraicGeometry.Scheme.Modules

end

end Scheme_Modules_IsFrameOn_nonempty_pullback_iso_unit
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_nonempty_pullback_iso_unit
universe u
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry
    Scheme_Modules_IsFrameOn_nonempty_pullback_iso_unit.AlgebraicGeometry
    AlgebraicGeometry.Scheme.Modules
    Scheme_Modules_IsFrameOn_nonempty_pullback_iso_unit.AlgebraicGeometry.Scheme.Modules in
theorem AlgebraicGeometry.Scheme.Modules.IsFrameOn.nonempty_pullback_iso_unit {X :
    AlgebraicGeometry.Scheme.{u}} {M : X.Modules} {U V : X.Opens} {s : Γ(M, U)}
    (h : AlgebraicGeometry.Scheme.Modules.IsFrameOn s V) (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V) :
    Nonempty ((AlgebraicGeometry.Scheme.Modules.pullback W.ι).obj M ≅
      SheafOfModules.unit (W : AlgebraicGeometry.Scheme.{u}).ringCatSheaf) :=
  FrameBridge.nonempty_pullback_iso_unit h W hWU hWV
end
end ProofImplementation

end Src_DotTwoNeronPort152

section Src_DotTwoNeronPort222

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_affSES_left

open AlgebraicGeometry
open CategoryTheory

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace LES

universe u

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
variable (K : V.OrderedAffineCover) {F₁ F₂ F₃ : OModulePresheaf π} (S : AffSES F₁ F₂ F₃)


omit [IsSeparated π] in
theorem mem_comap_range_iff {F : OModulePresheaf π} {i : ℕ} (x : LinearMap.ker (F.d K (i + 1))) :
    x ∈ (LinearMap.range (F.d K i)).comap (LinearMap.ker (F.d K (i + 1))).subtype
      ↔ ∃ c, F.d K i c = x.1 := by
  simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]

theorem cochain_ses (i : ℕ) :
    Function.Injective ((AffHom.cochainMap (π := π) K S.inc) i) ∧ Function.Surjective ((AffHom.cochainMap (π := π) K S.proj) i) ∧ LinearMap.range ((AffHom.cochainMap (π := π) K S.inc) i) =
      LinearMap.ker ((AffHom.cochainMap (π := π) K S.proj) i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hfg
    exact funext fun s => S.injective (K.affineInter π s) (congrFun hfg s)
  · intro g
    choose lift hlift using fun s => S.surjective (K.affineInter π s) (g s)
    exact ⟨lift, funext hlift⟩
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      refine LinearMap.mem_ker.mpr (funext fun s => ?_)
      change S.proj.app (K.affineInter π s) (S.inc.app (K.affineInter π s) (f s)) = 0
      have hzero : S.inc.app (K.affineInter π s) (f s) ∈ LinearMap.ker (S.proj.app (K.affineInter
        π s)) :=
        (S.exact (K.affineInter π s)) ▸ LinearMap.mem_range_self _ (f s)
      exact hzero
    · intro g hg
      have hgs : ∀ s, g s ∈ LinearMap.range (S.inc.app (K.affineInter π s)) := fun s =>
        (S.exact (K.affineInter π s)).symm ▸ LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp
          hg) s)
      choose lift hlift using hgs
      exact ⟨lift, funext hlift⟩

end AlgebraicGeometry.OModulePresheaf.LES

universe u
end AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_affSES_left
end ProofImplementation

universe u
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_affSES_left AlgebraicGeometry CategoryTheory in
open AlgebraicCurves.Cohomology.Cech.Proofs in
open AlgebraicGeometry OModulePresheaf_cechFinite_of_affSES_left.AlgebraicGeometry
  AlgebraicGeometry.OModulePresheaf
  OModulePresheaf_cechFinite_of_affSES_left.AlgebraicGeometry.OModulePresheaf in
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_of_affSES_left {R : Type u} [CommRing
    R] [IsNoetherianRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    [IsSeparated π] {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K :
      V.OrderedAffineCover)
    (h₂ : F₂.CechFinite K) (h₃ : F₃.CechFinite K) : F₁.CechFinite K := by
  obtain ⟨δ₀, δ, -, -, h0, hS⟩ := S.exists_connectingHom K
  refine ⟨?_, fun i => ?_⟩
  · haveI := h₂.1
    haveI := isNoetherian_of_isNoetherianRing_of_finite R (F₂.H0 K)
    exact Module.Finite.of_injective (S.inc.kerMap K 0)
      fun x y h => Subtype.ext ((LES.cochain_ses K S 0).1 (congrArg Subtype.val h))
  · rcases i with _ | j
    · have := h₃.1; have := h₂.2 0
      exact Module.Finite.of_ker_le_range_of_isNoetherianRing δ₀ (S.inc.HSuccMap K 0) h0
    · have := h₃.2 j; have := h₂.2 (j + 1)
      exact Module.Finite.of_ker_le_range_of_isNoetherianRing (δ j) (S.inc.HSuccMap K (j + 1)) (hS
        j)

end Src_DotTwoNeronPort222

section Src_DotTwoNeronPort224

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_affSES_right

universe u
end OModulePresheaf_cechFinite_of_affSES_right
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_affSES_right
universe u
open AlgebraicGeometry AlgebraicGeometry.OModulePresheaf in
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_of_affSES_right {R : Type u} [CommRing
    R] [IsNoetherianRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    [IsSeparated π] {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K :
      V.OrderedAffineCover)
    (h₁ : F₁.CechFinite K) (h₂ : F₂.CechFinite K) : F₃.CechFinite K := by
  obtain ⟨δ₀, δ, h0, hS, -, -⟩ := S.exists_connectingHom K
  refine ⟨?_, fun i => ?_⟩
  · have := h₂.1; have := h₁.2 0
    exact Module.Finite.of_ker_le_range_of_isNoetherianRing (S.proj.H0Map K) δ₀ h0
  · have := h₂.2 i; have := h₁.2 (i + 1)
    exact Module.Finite.of_ker_le_range_of_isNoetherianRing (S.proj.HSuccMap K i) (δ i) (hS i)
end
end ProofImplementation

end Src_DotTwoNeronPort224

section Src_DotTwoNeronPort234

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_pushforward_iff

universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf

section Transport

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {ρ : Z ⟶ Spec (.of R)} (H : OModulePresheaf ρ)

def resEq {U U' : Z.Opens} (h : U = U') : H.obj U ≃ₗ[R] H.obj U' where
  toFun := H.res h.ge
  invFun := H.res h.le
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    change (H.res h.le ∘ₗ H.res h.ge) x = x
    rw [← H.res_comp]; exact LinearMap.congr_fun (H.res_refl U) x
  right_inv x := by
    change (H.res h.ge ∘ₗ H.res h.le) x = x
    rw [← H.res_comp]; exact LinearMap.congr_fun (H.res_refl U') x

theorem resEq_apply {U U' : Z.Opens} (h : U = U') (x : H.obj U) : resEq H h x = H.res h.ge x := rfl

theorem res_res_apply {U₁ U₂ U₃ : Z.Opens} (h₁ : U₂ ≤ U₁) (h₂ : U₃ ≤ U₂) (x : H.obj U₁) :
    H.res h₂ (H.res h₁ x) = H.res (h₂.trans h₁) x := by
  rw [← LinearMap.comp_apply, ← H.res_comp]

end Transport

section Pushforward

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} {π : V ⟶ Spec (.of R)} (i : Z ⟶ V)
  [IsClosedImmersion i]
variable (H : OModulePresheaf (i ≫ π)) (K : V.OrderedAffineCover)

theorem map_iInf_fin' {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ} (U : Fin (n + 1) → Y.Opens) :
    (Opens.map f.base).obj (⨅ j, U j) = ⨅ j, (Opens.map f.base).obj (U j) := by
  have hsplit : ∀ {α : Type u} [CompleteLattice α] {m : ℕ} (g : Fin (m + 2) → α),
      (⨅ j : Fin (m + 2), g j) = g 0 ⊓ (⨅ j : Fin (m + 1), g j.succ) := fun g =>
    le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ))
      (le_iInf fun j => Fin.cases inf_le_left (fun k => inf_le_right.trans (iInf_le _ k)) j)
  induction n with
  | zero => simp only [show (⨅ j : Fin 1, U j) = U 0 from
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl),
      show (⨅ j : Fin 1, (Opens.map f.base).obj (U j)) = (Opens.map f.base).obj (U 0) from
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)]
  | succ m ih =>
    rw [hsplit U, show (Opens.map f.base).obj (U 0 ⊓ (⨅ j : Fin (m + 1), U j.succ))
        = (Opens.map f.base).obj (U 0) ⊓ (Opens.map f.base).obj (⨅ j : Fin (m + 1), U j.succ)
      from rfl, ih (fun j => U j.succ), hsplit (fun j => (Opens.map f.base).obj (U j))]

theorem inter_preimage {q : ℕ} (s : (K.preimage i).Idx q) :
    (K.preimage i).inter s = i ⁻¹ᵁ K.inter (show K.Idx q from s) :=
  (map_iInf_fin' i _).symm

def pushforwardCochainEquiv (q : ℕ) : H.cochain (K.preimage i) q ≃ₗ[R] (pushforward π i H).cochain
    K q :=
  letI : (s : K.Idx q) → AddCommMonoid (H.obj ((K.preimage i).inter (show (K.preimage i).Idx q
    from s))) :=
    fun s => (H.addCommGroup ((K.preimage i).inter (show (K.preimage i).Idx q from
      s))).toAddCommMonoid
  letI : (s : K.Idx q) → Module R (H.obj ((K.preimage i).inter (show (K.preimage i).Idx q from
    s))) :=
    fun s => H.module ((K.preimage i).inter (show (K.preimage i).Idx q from s))
  letI : (s : K.Idx q) → AddCommMonoid ((pushforward π i H).obj (K.inter s)) :=
    fun s => ((pushforward π i H).addCommGroup (K.inter s)).toAddCommMonoid
  letI : (s : K.Idx q) → Module R ((pushforward π i H).obj (K.inter s)) :=
    fun s => (pushforward π i H).module (K.inter s)
  LinearEquiv.piCongrRight (ι := K.Idx q) fun s =>
    resEq H (inter_preimage i K (show (K.preimage i).Idx q from s))

theorem pushforwardCochainEquiv_d (q : ℕ) (x : H.cochain (K.preimage i) q) :
    pushforwardCochainEquiv i H K (q + 1) (H.d (K.preimage i) q x)
      = (pushforward π i H).d K q (pushforwardCochainEquiv i H K q x) := by
  funext s
  change resEq H (inter_preimage i K s) (H.d (K.preimage i) q x s) = (pushforward π i H).d K q _ s
  rw [resEq_apply]
  erw [OModulePresheaf.d_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, pushforward_res, res_res_apply]
  congr 1
  change _ = H.res _ (resEq H (inter_preimage i K _) (x _))
  rw [resEq_apply, res_res_apply]
  rfl

end Pushforward

end AlgebraicGeometry.OModulePresheaf

end

end OModulePresheaf_cechFinite_pushforward_iff
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_pushforward_iff
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_iff
    {R : Type u} [CommRing R] {V Z : Scheme.{u}} {π : V ⟶ Spec (.of R)} (i : Z ⟶ V)
      [IsClosedImmersion i]
    (H : OModulePresheaf (i ≫ π)) (K : V.OrderedAffineCover) :
    (OModulePresheaf.pushforward π i H).CechFinite K ↔ H.CechFinite (K.preimage i) :=
  (AlgebraicGeometry.OModulePresheaf.cechFinite_iff_of_cochain_equiv H
    (OModulePresheaf.pushforward π i H)
    (K.preimage i) K (AlgebraicGeometry.OModulePresheaf.pushforwardCochainEquiv i H K)
    (AlgebraicGeometry.OModulePresheaf.pushforwardCochainEquiv_d i H K)).symm
end
end ProofImplementation

end Src_DotTwoNeronPort234

section Src_DotTwoNeronPort253

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs
open ProjSpaceCech
namespace ProjSpaceCech_GradedModule_finite_cohomology_of_isFG

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech

section Main

variable {R : Type u} [CommRing R] {n : ℕ}

namespace GradedModule
open GradedModule
end GradedModule
open scoped GradedModule in
theorem GradedModule.finite_cohomology_of_isFG' [IsNoetherianRing R] (D : GradedModule R n)
    (hD : GradedModule.IsFG D) (i : ℕ) :
    Module.Finite R (GradedModule.H D i) := by
  suffices h : ∀ i, ∀ (D' : GradedModule R n), GradedModule.IsFG D' →
      Module.Finite R (GradedModule.H D' i) from h i D hD
  intro i
  induction i using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨n, fun m hm D' _ => ?_⟩
    have := GradedModule.subsingleton_cohomology_of_lt D' hm
    infer_instance
  | step i IH =>
    intro D' ⟨σ⟩
    refine GradedModule.Presentation.finite_H_of_ses σ i ?_ ?_
    · exact GradedModule.finite_cohomology_pi_FD R n σ.d₀ i
    · exact IH (i + 1) (Nat.lt_succ_self i) σ.ker (GradedModule.Presentation.ker_isFG σ)

end Main

end ProjSpaceCech

end
end ProjSpaceCech_GradedModule_finite_cohomology_of_isFG
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_finite_cohomology_of_isFG
universe u
open Finset Function MvPolynomial
theorem ProjSpaceCech.GradedModule.finite_cohomology_of_isFG {R : Type u} [CommRing R]
    [IsNoetherianRing R] {n : ℕ} (D : ProjSpaceCech.GradedModule R n)
    (hD : ProjSpaceCech.GradedModule.IsFG D) (i : ℕ) : Module.Finite R
      (ProjSpaceCech.GradedModule.H D i) :=
  ProjSpaceCech.GradedModule.finite_cohomology_of_isFG' D hD i
end
end ProofImplementation

end Src_DotTwoNeronPort253

section Src_DotTwoNeronPort257

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_OrderedAffineCoverOf_aug_injective

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace OrderedAffineCoverOf
open OrderedAffineCoverOf
namespace Acyclic

universe u
section ResHelpers

variable {V : Scheme.{u}}

theorem res_refl {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) :
    (V.presheaf.map (homOfLE h).op).hom x = x := by
  have : (homOfLE h : O ⟶ O) = 𝟙 O := rfl
  rw [this, op_id, V.presheaf.map_id]; rfl

theorem res_res {O₁ O₂ O₃ : V.Opens} (h12 : O₁ ≤ O₂) (h23 : O₂ ≤ O₃)
    (x : Γ(V, O₃)) :
    (V.presheaf.map (homOfLE h12).op).hom ((V.presheaf.map (homOfLE h23).op).hom x)
      = (V.presheaf.map (homOfLE (h12.trans h23)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]; rfl

theorem altC_at_eq {W : V.Opens} {K : Scheme.OrderedAffineCoverOf W}
    {n : ℕ} (z : K.cochain n) {σ τ : K.Idx n} (h : σ = τ)
    {O : V.Opens} (hσ : O ≤ K.inter σ) (hτ : O ≤ K.inter τ) :
    (V.presheaf.map (homOfLE hσ).op).hom (z σ)
      = (V.presheaf.map (homOfLE hτ).op).hom (z τ) := by
  subst h; rfl

end ResHelpers

section Idx0
variable {V : Scheme.{u}} {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W) (i₀ : K.ι)

def idx0 : K.Idx 0 :=
  ⟨fun _ => i₀, fun a b h => absurd (Subsingleton.elim (α := Fin 1) a b) (ne_of_lt h)⟩
end Idx0

section CoverOf
variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
include π

theorem aug_injective {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    Function.Injective (K.aug π) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  intro w₁ w₂ hw
  have hcov : W ≤ ⨆ σ : K.Idx 0, K.inter σ :=
    K.iSup_eq.ge.trans (iSup_le fun i => le_iSup_of_le (idx0 K i)
      (le_iInf fun _ => le_rfl))
  exact V.sheaf.eq_of_locally_eq' (K.inter (i := 0)) W
    (fun σ => homOfLE (K.inter_le_base σ)) hcov w₁ w₂ fun σ => congrFun hw σ
end CoverOf

end AlgebraicGeometry.Scheme.OrderedAffineCoverOf.Acyclic

end

universe u

end Scheme_OrderedAffineCoverOf_aug_injective
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_OrderedAffineCoverOf_aug_injective
open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open Opposite
universe u
open AlgebraicGeometry Scheme_OrderedAffineCoverOf_aug_injective.AlgebraicGeometry in
theorem AlgebraicGeometry.Scheme.OrderedAffineCoverOf.aug_injective {R : Type u}
    [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) {W : V.Opens}
    (K : V.OrderedAffineCoverOf W) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    Function.Injective (K.aug π) :=
  Scheme.OrderedAffineCoverOf.Acyclic.aug_injective π K
end
end ProofImplementation

end Src_DotTwoNeronPort257

section Src_DotTwoOfficialEndDivision

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators

namespace DotTwoMerel
section
variable {S : Scheme.{0}} {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable (κ : Spec (CommRingCat.of F) ⟶ S) [IsIntegralHom κ]
variable {X : Over S} [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
variable (J : ∀ T : Over S, AddCommGroup (T ⟶ X))
variable (hn : ∀ (T U : Over S) (a : T ⟶ U) (x y : U ⟶ X),
  a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))

theorem naturalEndRing_domain_of_official_cancel
    [Nontrivial ↥(naturalAdditiveEndSubring (B := (Over.mk κ)) J hn)]
    (g : ℕ) (hg : topologicalKrullDim X.left = g) (hs : ¬ MerelTower.SubWitness J (Over.mk κ) g) :
    IsDomain ↥(naturalAdditiveEndSubring (B := (Over.mk κ)) J hn) := by
  let _ := J ((Over.mk κ) ⨯ X)
  let M := ↥(naturalAdditiveEndSubring (B := (Over.mk κ)) J hn)
  let e : NaturalAdditivePointFamily (Over.mk κ) X J ≃ M := naturalAdditiveEndEquiv J hn
  have hz (P : NaturalAdditivePointFamily (Over.mk κ) X J) : e P = 0 ↔ MerelTower.Trivial J P.1.1 := by
    constructor
    · intro h0
      have hZ : e (naturalAdditiveFamilyZero (B := (Over.mk κ)) J hn) = 0 := rfl
      have hP : P = naturalAdditiveFamilyZero (B := (Over.mk κ)) J hn := e.injective (h0.trans hZ.symm)
      rw [hP]
      intro T p x
      rfl
    · intro h0
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      exact h0 ((Over.mk κ) ⨯ X) prod.fst x
  let _ : NoZeroDivisors M := by
    constructor
    intro a b hab
    by_cases hb : b = 0
    · exact Or.inr hb
    · obtain ⟨P, rfl⟩ := e.surjective a
      obtain ⟨Q, rfl⟩ := e.surjective b
      left
      apply (hz P).mpr
      have hPQ : e (naturalAdditiveFamilyMul J P Q) = 0 := hab
      exact MerelTower.Relative.cancel X J hn κ g hg hs P.1.1 Q.1.1
        ⟨P.1.2, P.2⟩ ⟨Q.1.2, Q.2⟩ (fun hQ => hb ((hz Q).mpr hQ))
        ((hz (naturalAdditiveFamilyMul J P Q)).mp hPQ)
  exact NoZeroDivisors.to_isDomain _

theorem naturalEndDivision_of_frozen_rank_official_cancel (n : ℕ) (hnpos : 0 < n)
    (h : ∀ j : ℕ, (∃ P : Fin j → NaturalAdditivePointFamily (Over.mk κ) X J,
      ∀ c : Fin j → ℤ, (∀ T : Over S, ∀ (p : T ⟶ (Over.mk κ)) (x : T ⟶ X), let _ := J T
        (∑ i, c i • (P i).1.1 T p x) = 0) → ∀ i, c i = 0) ↔ j ≤ n)
    (g : ℕ) (hg : topologicalKrullDim X.left = g) (hs : ¬ MerelTower.SubWitness J (Over.mk κ) g) :
    let _ := J ((Over.mk κ) ⨯ X)
    let M := ↥(naturalAdditiveEndSubring (B := (Over.mk κ)) J hn)
    ∃ D : DivisionRing (ℚ ⊗[ℤ] M), D.toRing = (inferInstance : Ring (ℚ ⊗[ℤ] M)) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] M) = n := by
  let _ := J ((Over.mk κ) ⨯ X)
  let M := ↥(naturalAdditiveEndSubring (B := (Over.mk κ)) J hn)
  obtain ⟨hr, hfin⟩ := naturalEndRing_rationalRank_of_frozen_tests J hn n h
  have hrc : Module.rank ℤ M = (n : Cardinal) :=
    (TensorProduct.isBaseChange ℤ M ℚ).rank_eq.symm.trans hr
  let _ : CharZero M := charZero_of_pos_integer_rank (by rw [hrc]; exact_mod_cast hnpos)
  let _ : IsDomain M := naturalEndRing_domain_of_official_cancel κ J hn g hg hs
  let _ : Module.IsTorsionFree ℤ M := MerelRationalDivision.intTorsionFreeOfCharZeroDomain M
  exact ⟨MerelRationalDivision.divisionRingRatTensorOfRank M hr,
    MerelRationalDivision.divisionRingRatTensorOfRank_toRing M hr, hfin⟩
end
end DotTwoMerel

end Src_DotTwoOfficialEndDivision

section Src_DotTwoRelativeSpecialization

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel

universe u

noncomputable section

theorem restriction_bijective_of_proper
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] :
    Function.Bijective (GoodReductionJacobian.schemeHomOverComp
      (t := 𝟙 (Spec (CommRingCat.of R)))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) (Category.comp_id _) (f := f)) := by
  constructor
  · intro x y h
    apply Subtype.ext
    have hx : x.1 ≫ f = 𝟙 _ := x.2
    have hy : y.1 ≫ f = 𝟙 _ := y.2
    have he := congrArg Subtype.val h
    change Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ x.1 =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ y.1 at he
    obtain ⟨z, _, hz⟩ := proper_existsUnique_extension f
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ x.1) (𝟙 _)
      (by rw [Category.assoc, hx])
    exact (hz x.1 ⟨rfl, hx⟩).trans (hz y.1 ⟨he.symm, hy⟩).symm
  · intro y
    obtain ⟨s, hs, _⟩ := proper_existsUnique_extension f y.1 (𝟙 _)
      (by simpa using y.2)
    exact ⟨⟨s, hs.2⟩, Subtype.ext hs.1⟩

def pointRestrictionHom
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {T U : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (s : U ⟶ Spec (CommRingCat.of R))
    (j : U ⟶ T) (hj : j ≫ t = s) :
    let _ : Group (SchemeHomOver t f) := G.pointGroup t
    let _ : Group (SchemeHomOver s f) := G.pointGroup s
    SchemeHomOver t f →* SchemeHomOver s f := by
  intro sourceGroup targetGroup
  exact {
    toFun := GoodReductionJacobian.schemeHomOverComp j hj
    map_one' := G.one_natural t s j hj
    map_mul' := G.mul_natural t s j hj }

def properPointEquiv
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    [IsProper f] (G : RelativeGroupLaw R f) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let _ : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :=
      G.pointGroup (𝟙 _)
    let _ : Group (SchemeHomOver j f) := G.pointGroup j
    SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f ≃* SchemeHomOver j f := by
  intro j sourceGroup targetGroup
  exact MulEquiv.ofBijective
    (pointRestrictionHom G (𝟙 _) j j (Category.comp_id _))
    (restriction_bijective_of_proper f)

def properSpecializationHom
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    [IsProper f] (G : RelativeGroupLaw R f) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let _ : Group (SchemeHomOver j f) := G.pointGroup j
    let _ : Group (SchemeHomOver r f) := G.pointGroup r
    SchemeHomOver j f →* SchemeHomOver r f := by
  intro j r genericGroup residueGroup
  let _ : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :=
    G.pointGroup (𝟙 _)
  exact (pointRestrictionHom G (𝟙 _) r r (Category.comp_id _)).comp
    (properPointEquiv (K := K) G).symm.toMonoidHom

theorem relative_nsmul_eq_pow
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t f) (n : ℕ) :
    let _ : Group (SchemeHomOver t f) := G.pointGroup t
    G.nsmul t n x = x ^ n := by
  intro ginst
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RelativeGroupLaw.nsmul_succ, pow_succ, ih]
    rfl

theorem properSpecializationHom_torsion_kernel
    {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    [IsProper f] (G : RelativeGroupLaw R f)
    (hc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (x y : SchemeHomOver t f), G.mul t x y = G.mul t y x) (n : ℕ)
    (hn : IsUnit (n : R)) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let _ : Group (SchemeHomOver j f) := G.pointGroup j
    let _ : Group (SchemeHomOver r f) := G.pointGroup r
    ∀ x : SchemeHomOver j f, x ^ n = 1 →
      properSpecializationHom (K := K) G x = 1 → x = 1 := by
  intro j r genericGroup residueGroup x hx hred
  let t := 𝟙 (Spec (CommRingCat.of R))
  let _ : Group (SchemeHomOver t f) := G.pointGroup t
  let e := properPointEquiv (K := K) G
  let y := e.symm x
  have hy : y ^ n = 1 := by
    change (e.symm x) ^ n = 1
    rw [← map_pow, hx, map_one]
  have hyt : G.IsTorsionPoint t n y := by
    change G.nsmul t n y = G.one t
    rw [relative_nsmul_eq_pow G t y n]
    exact hy
  have h1t : G.IsTorsionPoint t n (G.one t) := G.nsmul_unit t n
  have hr : r ≫ y.1 = r ≫ (G.one t).1 := by
    change (properSpecializationHom (K := K) G x).1 =
      (pointRestrictionHom G t r r (Category.comp_id _) (G.one t)).1
    have h1 : pointRestrictionHom G t r r (Category.comp_id _) (G.one t) = 1 := by
      exact (pointRestrictionHom G t r r (Category.comp_id _)).map_one
    rw [hred, h1]
  have he := relative_torsion_points_eq_of_residue G hc t n hn y (G.one t) hyt h1t hr
  have hye : y = 1 := he
  calc
    x = e y := (e.apply_symm_apply x).symm
    _ = 1 := by rw [hye, map_one]

end

end DotTwoMerel

end Src_DotTwoRelativeSpecialization

section Src_DotTwoTamePort091

noncomputable section

universe u v w

namespace DiscreteValuationField

open ValuationTheory.DiscreteValuationField.Valuation

namespace Valuation

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

theorem normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
    (V : ValuationSubring K)
    (hval :
      ∀ z : L,
        z ∈
            (integralClosure V.valuation.valuationSubring L).toSubring ∨
          z⁻¹ ∈
            (integralClosure V.valuation.valuationSubring L).toSubring)
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (wL : Valuation L Γ) [V.valuation.HasExtension wL] :
    wL.valuationSubring =
      integralClosureValuationSubringOfMemOrInv
        (L := L) V.valuation hval := by
  let B : ValuationSubring L :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) V.valuation hval
  change wL.valuationSubring = B
  let : V.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) V.valuation hval
  have hBW : B ≤ wL.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) V.valuation wL hval
  let i : V.valuation.valuationSubring →+* B :=
    { toFun := fun a =>
        ⟨algebraMap K L (a : K),
          (integralClosureValuationSubringOfMemOrInv_pullback
            (L := L) V.valuation hval (a : K)).2 a.2⟩
      map_zero' := Subtype.ext (map_zero (algebraMap K L))
      map_one' := Subtype.ext (map_one (algebraMap K L))
      map_add' := fun a b => Subtype.ext (map_add (algebraMap K L) (a : K) (b : K))
      map_mul' := fun a b => Subtype.ext (map_mul (algebraMap K L) (a : K) (b : K)) }
  let : Algebra V.valuation.valuationSubring B := i.toAlgebra
  let : IsScalarTower V.valuation.valuationSubring B L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let P : Ideal B :=
    ValuationSubring.idealOfLE B wL.valuationSubring hBW
  have hPcomap :
      P.comap i =
        IsLocalRing.maximalIdeal V.valuation.valuationSubring := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_comap]
    change
      B.inclusion wL.valuationSubring hBW (i a) ∈
          IsLocalRing.maximalIdeal wL.valuationSubring ↔
        a ∈ IsLocalRing.maximalIdeal V.valuation.valuationSubring
    rw [Valuation.mem_maximalIdeal_iff (v := wL)]
    rw [Valuation.mem_maximalIdeal_iff (v := V.valuation)]
    have hcoe :
        ((B.inclusion wL.valuationSubring hBW (i a) :
          wL.valuationSubring) : L) = algebraMap K L (a : K) := by
      rfl
    rw [hcoe]
    exact
      Valuation.HasExtension.val_map_lt_one_iff
        V.valuation wL (a : K)
  have hBClosure :
      IsIntegralClosure B V.valuation.valuationSubring L := by
    simpa [B] using
      (integralClosureValuationSubringOfMemOrInv_isIntegralClosure
        (L := L) V.valuation hval)
  let : IsIntegralClosure B V.valuation.valuationSubring L := hBClosure
  have hBIntegral :
      Algebra.IsIntegral V.valuation.valuationSubring B :=
    IsIntegralClosure.isIntegral_algebra V.valuation.valuationSubring L
  let : Algebra.IsIntegral V.valuation.valuationSubring B := hBIntegral
  have hPmax : P.IsMaximal := by
    have hcomapMax :
        (P.comap (algebraMap V.valuation.valuationSubring B)).IsMaximal := by
      change (P.comap i).IsMaximal
      rw [hPcomap]
      exact
        IsLocalRing.maximalIdeal.isMaximal
          V.valuation.valuationSubring
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap i
      (fun x => Algebra.IsIntegral.isIntegral x) P hcomapMax
  have hP :
      ValuationSubring.idealOfLE B wL.valuationSubring hBW =
        IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal hPmax
  exact
    valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal
      B wL.valuationSubring hBW hP

end Valuation
end DiscreteValuationField

end

end Src_DotTwoTamePort091
