import Mathlib
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M056
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M110
import Conjectures.Erdos.MerelMaximalWeil.M111

section Src_DotTwoActualCofiniteMarkedGeometryDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing IsDedekindDomain NumberField GoodReductionJacobian NeronModelInfra
open scoped NumberField CategoryTheory.MonObj
namespace DotTwoMerel
noncomputable section
open EngineAConditionalDraft EngineAProperIdentityReceiverDraft
open ProperNativeResidueReceiverDraft

theorem actual_marked_full_special_properties
    {K F R : Type} [Field K] [Field F] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R F] [IsFractionRing R F] [Algebra K F]
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    {Y : Scheme} {f : Y ⟶ Spec (.of R)} (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
    (hN : NeronModelPropertyBundle R F f)
    (mark : (Over.pullback (specGenericFibreInclusion R F)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
      (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn))
    (hProper : HasProperNativeResidueIdentity (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    (d : ℕ) (hdim : topologicalKrullDim X.left = d) :
    let G := (Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).mapCommGrp.obj
      (RelativeNativeMarkDraft.nativeOfLaw LB hc)
    IsProper (RelativeGroupLaw.genericFibreStr F f) ∧
      IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧ topologicalKrullDim G.X.left = d := by
  letI : Smooth f := hN.smooth
  let j := specGenericFibreInclusion R F
  let h := Spec.algebraMap K F
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  let I := (CommGrp.forget (Over (Spec (.of F)))).mapIso mark
  let eCar : pullback f j ≅ pullback X.hom h := (Over.forget _).mapIso I
  letI : IsProper (pullback.snd f j) := GroupSchemes.property_of_overIso (@IsProper) I.symm
    (inferInstanceAs (IsProper (pullback.snd X.hom h)))
  letI : GeometricallyConnected (pullback.snd f j) := GroupSchemes.property_of_overIso (@GeometricallyConnected) I.symm
    (inferInstanceAs (GeometricallyConnected (pullback.snd X.hom h)))
  have hBK : AbelianSchemePropertyBundle F (pullback.snd f j) :=
    ⟨inferInstance, inferInstance, fun x => (pullback.snd f j).isConnected_preimage_singleton x, ⟨LB.genericFibre F⟩⟩
  obtain ⟨H, i, hi, hr, hH⟩ := hProper
  letI : IsOpenImmersion i.hom.hom.hom.left := hi
  letI : IsProper H.X.hom := hH
  obtain ⟨hAB, hGC⟩ := LB.abelianSchemeAndGeometricallyConnected_of_neronModel_of_proper_fibres
    F hN hBK (properClosedIdentity_from_native_residue LB hc i hr)
  letI : IsProper f := hAB.proper
  letI : GeometricallyConnected f := hGC
  let res := Spec.map (CommRingCat.ofHom (residue R))
  let G := (Over.pullback res).mapCommGrp.obj N
  letI : IsProper G.X.hom := inferInstanceAs (IsProper (pullback.snd f res))
  letI : Smooth G.X.hom := inferInstanceAs (Smooth (pullback.snd f res))
  letI : GeometricallyConnected G.X.hom := inferInstanceAs (GeometricallyConnected (pullback.snd f res))
  have hdG : topologicalKrullDim G.X.left = d :=
    model_special_fibre_dimension_of_generic_iso LB (overRelativeGroupLaw X J hn) j h res eCar d hdim
  exact ⟨inferInstanceAs (IsProper (pullback.snd f j)), inferInstanceAs (IsProper G.X.hom), inferInstanceAs (Smooth G.X.hom),
    inferInstanceAs (GeometricallyConnected G.X.hom), hdG⟩
end
end DotTwoMerel

end Src_DotTwoActualCofiniteMarkedGeometryDraft

section Src_DotTwoAlpogeMarkedWholeInertiaDraft

open CategoryTheory AlgebraicGeometry IsLocalRing NeronModelInfra GoodReductionJacobian
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField

namespace DotTwoMerel.EngineAConditionalDraft
noncomputable section

theorem alpoge_marked_tate_inertia_trivial
    {L F Ω : Type} [Field L] [NumberField L] [Field F] [Algebra L F]
    [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (X : Over (Spec (.of L))) (J : ∀ T, AddCommGroup (T ⟶ X))
    (hn : PointAdditionNatural X J)
    (M : AbelianBadPlaces.GoodModelGeneric L (nativeOfNaturalPointGroups X J hn).toGrp)
    {Γ Θ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation F Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (iV : 𝓞 L →+* v.valuationSubring)
    (hiV : ∀ z : 𝓞 L, algebraMap v.valuationSubring F (iV z) = algebraMap L F (z : L))
    (ha : IsUnit (iV M.a))
    {Y : Scheme} {f : Y ⟶ Spec (.of v.valuationSubring)}
    (LB : RelativeGroupLaw v.valuationSubring f) (hc : LB.IsCommutative)
    (mark : (Over.pullback (specGenericFibreInclusion v.valuationSubring F)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
      (Over.pullback (Spec.algebraMap L F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn))
    (ℓ : ℕ) [Fact ℓ.Prime] (hu : IsUnit (ℓ : v.valuationSubring)) :
    let B := (LB.genericFibre F).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring F) hc) Ω
    ∀ s : Ω ≃ₐ[F] Ω, henselianResidueAction v w s = 1 →
      ∀ x : TateModule ℓ B, nativeTateAction ℓ (Ω ≃ₐ[F] Ω) B s x = x := by
  intro B s hs x
  have he : nativeTateAction ℓ (Ω ≃ₐ[F] Ω) B s = 1 := by
    apply nativeTateAction_eq_one_of_torsion_fixed ℓ s
    intro n y hy
    exact alpoge_valued_marked_torsion_fixed X J hn M v iV hiV ha w LB hc
      mark.symm s hs (ℓ ^ n) (by simpa only [Nat.cast_pow] using hu.pow n) y hy
  rw [he]
  rfl

end
end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoAlpogeMarkedWholeInertiaDraft

section Src_DotTwoEngineAValuedProperIdentityReceiverDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj NumberField BigOperators TensorProduct

namespace DotTwoMerel.EngineAValuedProperIdentityReceiverDraft
noncomputable section

open EngineAConditionalDraft EngineAProperIdentityReceiverDraft ProperNativeResidueReceiverDraft

def MarkedValuedLevelProperIdentityForFrozen : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
    ∀ (X : Over (Spec (CommRingCat.of K)))
    (J : ∀ T : Over (Spec (CommRingCat.of K)), AddCommGroup (T ⟶ X)),
    IsProper X.hom → Smooth X.hom → GeometricallyConnected X.hom →
    topologicalKrullDim X.left = g → ¬ FrozenHasSubgroup X J g → FrozenEndRank X J g →
    ∀ (hn : PointAdditionNatural X J)
      (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
      (v : geomBase K ⟶ numberLevel L),
      v.left = Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) →
      LevelFixed J v 3 → LevelFixed J v 5 →
      ∀ (p : ℕ), (p = 2 ∨ p = 3) →
      letI : NumberField L := NumberField.of_module_finite K L
      ∀ (P : Ideal (NumberField.RingOfIntegers L)) [P.IsMaximal],
      (p : NumberField.RingOfIntegers L) ∈ P →
      ∀ (V : NumberFieldValuedCompletion L P p),
      let C := V.toCompletedDVR
      letI := C.rRing
      letI := C.rDomain
      letI := C.rDVR
      letI := C.fField
      letI := C.fAlgebra
      letI := C.fFrac
      ∀ (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of C.R))
        (LB : RelativeGroupLaw C.R f) (hc : LB.IsCommutative),
        NeronModelPropertyBundle C.R C.F f →
        ((Over.pullback (specGenericFibreInclusion C.R C.F)).mapCommGrp.obj
            (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
          (Over.pullback (Spec.map (CommRingCat.ofHom C.embed))).mapCommGrp.obj
            (levelNativeGroup (numberLevel L) J hn)) →
        HasProperNativeResidueIdentity (RelativeNativeMarkDraft.nativeOfLaw LB hc)

theorem engineA_of_markedValuedLevelProperIdentityForFrozen
    (hpLocal : MarkedValuedLevelProperIdentityForFrozen) :
    MerelMaximalWeilProof.EngineA := by
  classical
  unfold MerelMaximalWeilProof.EngineA
  intro K kField kNumber g hg
  try dsimp only
  intro X J hAV hx
  try dsimp only
  intro hs
  try dsimp only
  intro hRank L hL
  try dsimp only
  intro v hv h3 h5 p hp23 P pMax hpP
  try dsimp only
  letI : FiniteDimensional K L := hL
  letI : NumberField L := NumberField.of_module_finite K L
  letI : IsProper X.hom := hAV.1
  letI : Smooth X.hom := hAV.2.1
  letI : GeometricallyConnected X.hom := hAV.2.2.1
  let hn : PointAdditionNatural X J := hAV.2.2.2
  have hp : p.Prime := by
    rcases hp23 with h | h
    · simpa [h] using Nat.prime_two
    · simpa [h] using Nat.prime_three
  obtain ⟨V⟩ := exists_numberFieldValuedCompletion P p hp hpP
  let C := V.toCompletedDVR
  let R := C.R
  let F := C.F
  letI : CommRing R := C.rRing
  letI : IsDomain R := C.rDomain
  letI : IsDiscreteValuationRing R := C.rDVR
  letI : HenselianLocalRing R := C.rHenselian
  letI : Field F := C.fField
  letI : Algebra R F := C.fAlgebra
  letI : IsFractionRing R F := C.fFrac
  letI : CharP (IsLocalRing.ResidueField R) p := C.resChar
  letI : Field ((NumberField.RingOfIntegers L) ⧸ P) := Ideal.Quotient.field P
  let B := numberLevel L
  let c := B.hom
  let d := Spec.map (CommRingCat.ofHom C.embed)
  let b := d ≫ c
  let j := specGenericFibreInclusion R F
  let AQ := nativeOfNaturalPointGroups X J hn
  let AL := levelNativeGroup B J hn
  let AF := (Over.pullback d).mapCommGrp.obj AL
  let eL := LevelPullbackSwapDraft.levelNativeSwap B J hn
  let eA : AF ≅ (Over.pullback b).mapCommGrp.obj AQ :=
    ((Over.pullback d).mapCommGrp.mapIso eL) ≪≫
      ((GroupSchemes.baseChangeCompIso d c).app AQ).symm
  let eAF := (CommGrp.forget _).mapIso eA.symm
  letI : Smooth AF.X.hom := GroupSchemes.property_of_overIso (@Smooth) eAF
    (inferInstanceAs (Smooth (pullback.snd X.hom b)))
  letI : IsProper AF.X.hom := GroupSchemes.property_of_overIso (@IsProper) eAF
    (inferInstanceAs (IsProper (pullback.snd X.hom b)))
  letI : GeometricallyConnected AF.X.hom :=
    GroupSchemes.property_of_overIso (@GeometricallyConnected) eAF
      (inferInstanceAs (GeometricallyConnected (pullback.snd X.hom b)))
  let LA := relativeGroupLawOfBundledCommGrp AF
  have hAF : AbelianSchemePropertyBundle F AF.X.hom :=
    ⟨inferInstance, inferInstance, fun x => AF.X.hom.isConnected_preimage_singleton x, ⟨LA⟩⟩
  obtain ⟨Y, f, LB, e, hN, hc, he, hemul⟩ :=
    RelativeGroupLaw.exists_neronModel_of_abelian_variety (R := R) F LA hAF
  letI : Smooth f := hN.smooth
  letI : LocallyOfFiniteType f := hN.locallyOfFiniteType
  letI : QuasiCompact f := hN.quasiCompact
  letI : IsIso e.1 := he
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  letI : Smooth N.X.hom := hN.smooth
  let mark := RelativeNativeMarkDraft.nativeMark LB hc j AF e hemul
  let eTot : (Over.pullback j).mapCommGrp.obj N ≅ (Over.pullback b).mapCommGrp.obj AQ :=
    mark ≪≫ eA
  let I : Over.mk (pullback.snd X.hom b) ≅ Over.mk (pullback.snd f j) :=
    (CommGrp.forget _).mapIso eTot.symm
  let hI := exactMark_map_add X J hn LB hc j b eTot.symm (Over.mk (𝟙 _))
  letI : IsProper (pullback.snd f j) := GroupSchemes.property_of_overIso (@IsProper)
    ((CommGrp.forget _).mapIso mark.symm) (inferInstanceAs (IsProper AF.X.hom))
  letI : GeometricallyConnected (pullback.snd f j) :=
    GroupSchemes.property_of_overIso (@GeometricallyConnected)
      ((CommGrp.forget _).mapIso mark.symm) (inferInstanceAs (GeometricallyConnected AF.X.hom))
  have hBK : AbelianSchemePropertyBundle F (pullback.snd f j) :=
    ⟨inferInstance, inferInstance, fun x => (pullback.snd f j).isConnected_preimage_singleton x,
      ⟨LB.genericFibre F⟩⟩
  obtain ⟨H0, i0, hi0, hr0, hproper0⟩ :=
    hpLocal K g hg X J hAV.1 hAV.2.1 hAV.2.2.1 hx hs hRank hn L v hv h3 h5
      p hp23 P hpP V Y f LB hc hN mark
  letI : IsOpenImmersion i0.hom.hom.hom.left := hi0
  letI : IsProper H0.X.hom := hproper0
  have hProper := properClosedIdentity_from_native_residue LB hc i0 hr0
  obtain ⟨hAB, hGC⟩ := LB.abelianSchemeAndGeometricallyConnected_of_neronModel_of_proper_fibres
    F hN hBK hProper
  letI : IsProper f := hAB.proper
  letI : GeometricallyConnected f := hGC
  obtain ⟨Z, Jz, hpZ, hsZ, hcZ, hnZ, hdimZ, ρ, hρ⟩ :=
    model_receiver_of_good_model_on_field_points_exact_residue X J hn LB hc
      c b C.embed rfl I hI C.residueEquiv g hx p hp
  exact ⟨Z, Jz, ⟨hpZ, hsZ, hcZ, hnZ⟩, hdimZ, ρ, hρ⟩

end
end DotTwoMerel.EngineAValuedProperIdentityReceiverDraft

end Src_DotTwoEngineAValuedProperIdentityReceiverDraft

section Src_DotTwoFrozenLevelDivisionDataDraft

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open scoped BigOperators TensorProduct

namespace DotTwoMerel
noncomputable section
open EngineAConditionalDraft EngineAProperIdentityReceiverDraft

structure FrozenLevelDivisionData (S : Type) [Ring S] (g : ℕ) where
  D : Type
  [division : DivisionRing D]
  [ratAlgebra : Algebra ℚ D]
  eD : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)
  rank : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g

theorem exists_frozen_level_division_data
    {K : Type} [Field K] [NumberField K] (g : ℕ) (hg : 1 ≤ g)
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (hx : topologicalKrullDim X.left = g) (hs : ¬ FrozenHasSubgroup X J g)
    (hRank : FrozenEndRank X J g)
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (v : geomBase K ⟶ numberLevel L)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))))
    (h3 : LevelFixed J v 3) :
    Nonempty (FrozenLevelDivisionData
      ↥(naturalAdditiveEndSubring (B := numberLevel L) J hn) g) := by
  classical
  let B := numberLevel L
  let κ := (geomBase K).hom
  letI : IsIntegralHom κ := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    rw [IsIntegralHom.SpecMap_iff]
    intro x
    exact Algebra.IsIntegral.isIntegral (R := K) x
  have hRank' : ∀ n : ℕ, (∃ A : Fin n → NaturalAdditivePointFamily (Over.mk κ) X J,
      ∀ z : Fin n → ℤ, (∀ T : Over (Spec (.of K)),
        ∀ (u : T ⟶ Over.mk κ) (x : T ⟶ X), let _ := J T
        (∑ s, z s • (A s).1.1 T u x) = 0) → ∀ s, z s = 0) ↔ n ≤ 2 * g := by
    intro n
    rw [← hRank n]
    constructor
    · rintro ⟨A, ha⟩
      exact ⟨fun s => (A s).1.1, fun s => ⟨(A s).1.2, (A s).2⟩, ha⟩
    · rintro ⟨A, ha, hb⟩
      exact ⟨fun s => ⟨⟨A s, (ha s).1⟩, (ha s).2⟩, hb⟩
  let hAV : IsProper X.hom ∧ Smooth X.hom ∧ GeometricallyConnected X.hom ∧
      PointAdditionNatural X J := ⟨inferInstance, inferInstance, inferInstance, hn⟩
  obtain ⟨eSR⟩ := naturalEndRestrictEquiv_of_level_three K g hg X J hAV hx L ‹_› v hv h3
  let TEnd := ↥(naturalAdditiveEndSubring (B := Over.mk κ) J hn)
  let SEnd := ↥(naturalAdditiveEndSubring (B := B) J hn)
  obtain ⟨hr, hf⟩ := naturalEndRing_rationalRank_of_frozen_tests J hn (2 * g) hRank'
  have hrc : Module.rank ℤ TEnd = ((2 * g : ℕ) : Cardinal) :=
    (TensorProduct.isBaseChange ℤ TEnd ℚ).rank_eq.symm.trans hr
  letI : CharZero TEnd := charZero_of_pos_integer_rank
    (by rw [hrc]; exact_mod_cast (by omega : 0 < 2 * g))
  letI : IsDomain TEnd := naturalEndRing_domain_of_official_cancel κ J hn g hx hs
  letI : Module.IsTorsionFree ℤ TEnd := MerelRationalDivision.intTorsionFreeOfCharZeroDomain TEnd
  letI : DivisionRing (ℚ ⊗[ℤ] TEnd) := MerelRationalDivision.divisionRingRatTensorOfRank TEnd hr
  let eD : (ℚ ⊗[ℤ] TEnd) ≃ₐ[ℚ] (ℚ ⊗[ℤ] SEnd) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) eSR.symm.toIntAlgEquiv
  have hS : Module.finrank ℚ (ℚ ⊗[ℤ] SEnd) = 2 * g :=
    eD.toLinearEquiv.finrank_eq.symm.trans hf
  exact ⟨{ D := ℚ ⊗[ℤ] TEnd, eD := eD, rank := hS }⟩

end
end DotTwoMerel

end Src_DotTwoFrozenLevelDivisionDataDraft

section Src_DotTwoFrozenLevelMarkedNeronDraft

open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
namespace DotTwoMerel.EngineAConditionalDraft

theorem frozenLevel_markedNeron_torsion_fixed
    {K R F Ω : Type} [Field K] [CharZero K] [CommRing R] [Field F] [Algebra R F]
    [Field Ω] [IsAlgClosed Ω]
    {X : Over (Spec (CommRingCat.of K))} [IsProper X.hom] [Smooth X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (B : IntermediateField K (AlgebraicClosure K))
    [Algebra K F] [Algebra B F] [Algebra F Ω] [Algebra K Ω] [Algebra B Ω]
    [IsScalarTower K B Ω] [IsScalarTower B F Ω] [IsScalarTower K F Ω]
    (v : geomBase K ⟶ numberLevel B)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap B (AlgebraicClosure K))))
    (m : ℕ+) (hfixed : LevelFixed J v (m : ℕ))
    {Y : Scheme} {f : Y ⟶ Spec (CommRingCat.of R)}
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
    (mark : (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn) ≅
      (Over.pullback (specGenericFibreInclusion R F)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    (g : Ω ≃ₐ[F] Ω)
    (x : (LB.genericFibre F).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R F) hc) Ω)
    (hx : (m : ℕ) • x = 0) : g • x = x := by
  exact markedModel_torsion_fixed X J hn LB hc (specGenericFibreInclusion R F)
    (Spec.algebraMap K F) mark (m : ℕ)
    (frozenLevel_completed_torsion_fixed J hn B v hv m hfixed) g x hx

end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoFrozenLevelMarkedNeronDraft

section Src_DotTwoHenselianCommonTateFixedDraft

open CategoryTheory AlgebraicGeometry
namespace DotTwoMerel
open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring
universe u

theorem exists_henselian_inertia_nativeTate_ker_eq_common_fixed
    {K Ω : Type u} {Γ Θ : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (z : Valuation Ω Θ) [v.HasExtension z]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP (ResidueField v.valuationSubring) p]
    (hlp : l ≠ p)
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (h1 : ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v z s = 1 →
      ∀ y : L.AlgPoints hc Ω, l • y = 0 → s • y = y) :
    ∃ s : Ω ≃ₐ[K] Ω, henselianResidueAction v z s = 1 ∧
      ∀ x : TateModule l (L.AlgPoints hc Ω),
        x ∈ (nativeTateAction l (Ω ≃ₐ[K] Ω) (L.AlgPoints hc Ω) s - 1).ker ↔
          ∀ g : Ω ≃ₐ[K] Ω, henselianResidueAction v z g = 1 →
            nativeTateAction l (Ω ≃ₐ[K] Ω) (L.AlgPoints hc Ω) g x = x := by
  let I := (henselianResidueAction v z).ker
  let M := L.AlgPoints hc Ω
  have hI (g : I) (x : M) (hx : l • x = 0) : g • x = x :=
    h1 g (MonoidHom.mem_ker.mp g.property) x hx
  have hC (n : ℕ) : IsCyclic (levelTorsPerm I M (l ^ n)).range :=
    henselian_inertia_levelTorsPerm_range_isCyclic v z p l (Fact.out : l.Prime) hlp L hc h1 n
  obtain ⟨s, hs⟩ := exists_nativeTate_ker_eq_common_fixed l hI hC
  have hcomm (g : I) : nativeTateAction l I M g =
      nativeTateAction l (Ω ≃ₐ[K] Ω) M (g : Ω ≃ₐ[K] Ω) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    rfl
  refine ⟨s, MonoidHom.mem_ker.mp s.property, ?_⟩
  intro x
  have h := hs x
  simp only [hcomm] at h
  exact ⟨fun hx g hg => h.mp hx ⟨g, MonoidHom.mem_ker.mpr hg⟩,
    fun hg => h.mpr (fun g => hg g (MonoidHom.mem_ker.mp g.property))⟩

end DotTwoMerel

end Src_DotTwoHenselianCommonTateFixedDraft

section Src_DotTwoHenselianTateUnipotenceDraft

open CategoryTheory AlgebraicGeometry
namespace DotTwoMerel
open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring
universe u

theorem henselian_nativeTate_unipotent_of_prime_level
    {K Ω : Type u} {Γ Θ : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (z : Valuation Ω Θ) [v.HasExtension z]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)]
    (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP (ResidueField v.valuationSubring) p]
    (hl3 : 3 ≤ l) (hlp : l ≠ p)
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (r : ℕ) (hcard : ∀ n : ℕ,
      Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc Ω) ((l ^ n : ℕ) : ℤ)) = (l ^ n) ^ r)
    (h1 : ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v z s = 1 →
      ∀ y : L.AlgPoints hc Ω, l • y = 0 → s • y = y) :
    ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v z s = 1 →
      IsNilpotent (nativeTateAction l (Ω ≃ₐ[K] Ω) (L.AlgPoints hc Ω) s - 1) := by
  classical
  let q := Fintype.card (ResidueField v.valuationSubring)
  have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨F, hF⟩ := henselianResidueAction_exists_frobenius v z
  obtain ⟨b⟩ := TateModule.nonempty_basis_of_card_torsionBy l r hcard
  intro s hs
  exact nativeTateAction_sub_one_nilpotent_of_conj_pow l hl3 b F s (h1 s hs) q hq
    (absolute_frobenius_conj_eq_pow_on_primePowerTorsion
      v z p q l (Fact.out : l.Prime) hlp L hc h1 F s hF hs)

end DotTwoMerel

end Src_DotTwoHenselianTateUnipotenceDraft

section Src_DotTwoMarkedGlobalBadFrobeniusTransportDraft

open AlgebraicGeometry CategoryTheory IsLocalRing GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel.EngineAConditionalDraft

noncomputable section

universe u

theorem markedGlobal_badFrobenius_local_basis_det
    {K F Ω : Type} {Γ Θ : Type u} [Field K] [CharZero K] [Field F] [Field Ω]
    [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω] [IsGalois F Ω]
    [Algebra (AlgebraicClosure K) Ω] [IsScalarTower K (AlgebraicClosure K) Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation F Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (X : Over (Spec (CommRingCat.of K))) [IsProper X.hom] [Smooth X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    {Y : Scheme} {f : Y ⟶ Spec (CommRingCat.of v.valuationSubring)}
    (LB : RelativeGroupLaw v.valuationSubring f) (hc : LB.IsCommutative)
    (mark : (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn) ≅
      (Over.pullback (specGenericFibreInclusion v.valuationSubring F)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    (ℓ a d : ℕ) [Fact ℓ.Prime]
    (b : Module.Basis (Fin a) ℤ_[ℓ] (TateModule ℓ
      ((overRelativeGroupLaw X J hn).AlgPoints (overRelativeGroupLaw_comm X J hn) (AlgebraicClosure K))))
    (hb : tateDetBasis (G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) b =
      (galCyclotomic K (AlgebraicClosure K) ℓ) ^ d) :
    let M := (LB.genericFibre F).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring F) hc) Ω
    ∃ bN : Module.Basis (Fin a) ℤ_[ℓ] (TateModule ℓ M),
      ∀ Frob : Ω ≃ₐ[F] Ω, IsUnit (ℓ : v.valuationSubring) →
        (∀ z : ResidueField w.valuationSubring, henselianResidueAction v w Frob z =
          z ^ Nat.card (ResidueField v.valuationSubring)) →
        LinearMap.det ((nativeTateAction ℓ (Ω ≃ₐ[F] Ω) M Frob).baseChange ℚ_[ℓ]) =
          (Nat.card (ResidueField v.valuationSubring) : ℚ_[ℓ]) ^ d := by
  intro M
  let R := v.valuationSubring
  let C := AlgebraicClosure K
  let ι : C →ₐ[K] Ω := IsScalarTower.toAlgHom K C Ω
  let e := markedGlobalTateEquiv (K := K) (F := F) (C := C) (Ω := Ω) X J hn LB hc mark ℓ ι
  let bN := b.map e
  refine ⟨bN, ?_⟩
  intro Φ hℓ hΦ
  let σ := (Φ.restrictScalars K).restrictNormal C
  have hι : ι.comp σ.toAlgHom = (Φ.restrictScalars K).toAlgHom.comp ι :=
    AlgHom.ext fun x => AlgEquiv.restrictNormal_commutes (Φ.restrictScalars K) C x
  have hMark := markedGlobalTate_det_eq_local X J hn LB hc mark ℓ ι σ Φ hι
  exact local_nativeTate_det_of_matched_henselianFrob (K := K) (C := C) v w ℓ hℓ
    (Nat.card (ResidueField R)) Φ hΦ a d b bN hb hMark

end

end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoMarkedGlobalBadFrobeniusTransportDraft

section Src_DotTwoNativeNeronInertiaKernelSpecializationDraft

open AlgebraicGeometry CategoryTheory IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

universe u v w x

noncomputable section

private theorem linearIntertwiner_transport
    {R : Type u} [CommRing R] {M : Type v} {N : Type w} {P : Type x}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (q : M ≃ₗ[R] N) (e : M ≃ₗ[R] P)
    (a : M →ₗ[R] M) (b : N →ₗ[R] N) (c : P →ₗ[R] P)
    (hq : q.toLinearMap.comp a = b.comp q.toLinearMap)
    (he : e.toLinearMap.comp a = c.comp e.toLinearMap) :
    (q.symm.trans e).toLinearMap.comp b = c.comp (q.symm.trans e).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := q.surjective x
  change e (q.symm (b (q y))) = c (e (q.symm (q y)))
  have h₁ : q (a y) = b (q y) := DFunLike.congr_fun hq y
  rw [← h₁, q.symm_apply_apply, q.symm_apply_apply]
  exact DFunLike.congr_fun he y

section LocalModel

variable {K Ω : Type} {Γ Θ : Type u} [Field K] [CharZero K] [Field Ω]
variable [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω]
variable [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
variable (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
variable [IsDiscreteValuationRing v.valuationSubring]
variable [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
variable {X : Scheme} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
variable [Smooth f] [IsSeparated f] [IsProper (RelativeGroupLaw.genericFibreStr K f)]
variable (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)
variable (hN : NeronUniqueExtension v.valuationSubring K f)
variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : v.valuationSubring))


include hN hℓ in

theorem exists_nativeNeronInertiaKernelTateSpecialization
    (s F : Ω ≃ₐ[K] Ω)
    (hs : ∀ x : TateModule ℓ (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω), x ∈ ((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) s - 1).ker ↔
      ∀ g : Ω ≃ₐ[K] Ω, henselianResidueAction v w g = 1 → (nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) g x = x) :
    let U := (nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) s - 1
    let b := TateModule.map ℓ (henselianResidueTestAction v w L hc F)
    ∃ (hF : U.ker ≤ U.ker.comap ((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) F))
      (e : ↥U.ker ≃ₗ[ℤ_[ℓ]] TateModule ℓ (RelativeTestPoints L hc (Spec.map (CommRingCat.ofHom (residue w.valuationSubring)) ≫ Spec.algebraMap v.valuationSubring w.valuationSubring))),
        e.toLinearMap.comp (((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) F).restrict hF) = b.comp e.toLinearMap := by
  intro U b
  obtain ⟨e, he⟩ := exists_nativeInertiaFixedTateSpecializationEquiv v w L hc hN ℓ hℓ
  let act (g : (MonoidHom.ker (henselianResidueAction v w))) : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) →+ (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) := DistribSMul.toAddMonoidHom (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) g.1
  let a : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) →+ (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) := DistribSMul.toAddMonoidHom (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) F
  have hCommon (x : TateModule ℓ (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) : x ∈ U.ker ↔ ∀ g, TateModule.map ℓ (act g) x = x :=
    (hs x).trans ⟨fun h g => h g.1 (MonoidHom.mem_ker.mp g.2),
      fun h g hg => h ⟨g, MonoidHom.mem_ker.mpr hg⟩⟩
  have hPres : ∀ x ∈ fixedTestPointSubgroup act, a x ∈ fixedTestPointSubgroup act :=
    nativeGenericInertiaFixed_smul_mem v w L hc F
  have hK : U.ker ≤ U.ker.comap ((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) F) := fixedTateKernel_stable act ℓ U hCommon a hPres
  let q := fixedTateKernelEquiv act ℓ U hCommon
  have hq := fixedTateKernelEquiv_natural act ℓ U hCommon a hPres hK
  have he' : e.toLinearMap.comp (TateModule.map ℓ (stablePointSubgroupEnd
        (fixedTestPointSubgroup act) a hPres)) = b.comp e.toLinearMap := he F
  exact ⟨hK, q.symm.trans e, linearIntertwiner_transport q e _ _ _ hq he'⟩

end LocalModel
end
end DotTwoMerel

end Src_DotTwoNativeNeronInertiaKernelSpecializationDraft

section Src_DotTwoPeerMerelConditional

namespace MerelMaximalWeilProof

theorem maximalWeil_of_engineA (hA : EngineA) : (
by
  classical
  exact
    ∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
    let C := fun p : ℕ => ∏ j : Fin (2*g), (p^(2*g) - p^j.val)
    let D := d * C 3 * C 5
    let W := ⌈(1 + Real.sqrt ((2 : ℝ)^D))^(2*g) *
      (1 + Real.sqrt ((3 : ℝ)^D))^(2*g)⌉₊
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    let sub := ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
      ∃ (Y : O) (p : H Y q) (i : H Y X),
        AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
        AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
        (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
        ∀ (T : O) (t : H T q),
          letI := G T
          ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
    ¬ sub →
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (f T p x) (f T p y)
    let independent := fun r : ℕ =>
      ∃ F : Fin r → E q, (∀ i, lin q (F i)) ∧
        ∀ c : Fin r → ℤ, (∀ (T : O) (p : H T q) (x : H T X),
          letI := G T
          (∑ i, c i • F i T p x) = 0) → ∀ i, c i = 0
    (∀ j : ℕ, (independent j ↔ j ≤ 2*g)) →
    letI := G pt
    Set.encard {x : H pt X | IsOfFinAddOrder x} ≤ (W : ENat)
) :=
  frozen_of_engineC (engineC_of_engineB (engineB_of_engineA hA))

end MerelMaximalWeilProof

end Src_DotTwoPeerMerelConditional

section Src_DotTwoRationalIdentityTateIntertwinerDraft

open scoped TensorProduct

namespace DotTwoMerel

universe u v w x

noncomputable section


variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {H : Type u} {R : Type v} {G : Type w}
variable [AddCommGroup H] [AddCommGroup R] [AddCommGroup G]

theorem tateIdentityRetag_intertwines
    (p : R ≃+ G) (ι : H →+ G)
    (aH : H →+ H) (aR : R →+ R) (aG : G →+ G)
    (hp : p.toAddMonoidHom.comp aR = aG.comp p.toAddMonoidHom)
    (hi : ι.comp aH = aG.comp ι)
    (e : TateModule ℓ H ≃ₗ[ℤ_[ℓ]] TateModule ℓ R)
    (he : (TateModule.congr ℓ p).toLinearMap.comp e.toLinearMap = TateModule.map ℓ ι) :
    e.toLinearMap.comp (TateModule.map ℓ aH) = (TateModule.map ℓ aR).comp e.toLinearMap := by
  let q := TateModule.congr ℓ p
  have hq := tateCongr_comp_map_of_square ℓ p aR aG hp
  apply LinearMap.ext
  intro x
  apply q.injective
  change q (e (TateModule.map ℓ aH x)) = q (TateModule.map ℓ aR (e x))
  calc
    _ = TateModule.map ℓ ι (TateModule.map ℓ aH x) := DFunLike.congr_fun he _
    _ = TateModule.map ℓ aG (TateModule.map ℓ ι x) := tateMap_naturality_apply ℓ ι aH aG hi x
    _ = TateModule.map ℓ aG (q (e x)) := congrArg (TateModule.map ℓ aG) (DFunLike.congr_fun he x).symm
    _ = _ := (DFunLike.congr_fun hq (e x)).symm

theorem exists_rationalTateSpecialization_to_identity_of_pointSquares
    {M : Type x} [AddCommGroup M] [Module ℚ_[ℓ] M]
    (a : M →ₗ[ℚ_[ℓ]] M)
    (p : R ≃+ G) (ι : H →+ G)
    (aH : H →+ H) (aR : R →+ R) (aG : G →+ G)
    (hp : p.toAddMonoidHom.comp aR = aG.comp p.toAddMonoidHom)
    (hi : ι.comp aH = aG.comp ι)
    (e : TateModule ℓ H ≃ₗ[ℤ_[ℓ]] TateModule ℓ R)
    (he : (TateModule.congr ℓ p).toLinearMap.comp e.toLinearMap = TateModule.map ℓ ι)
    (s : M ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ R)
    (hs : s.toLinearMap.comp a = ((TateModule.map ℓ aR).baseChange ℚ_[ℓ]).comp s.toLinearMap) :
    ∃ q : M ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ H,
      q.toLinearMap.comp a = ((TateModule.map ℓ aH).baseChange ℚ_[ℓ]).comp q.toLinearMap := by
  let d := e.baseChange ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ H) (TateModule ℓ R)
  have hd : d.toLinearMap.comp ((TateModule.map ℓ aH).baseChange ℚ_[ℓ]) =
      ((TateModule.map ℓ aR).baseChange ℚ_[ℓ]).comp d.toLinearMap := by
    have hh := congrArg (fun b : TateModule ℓ H →ₗ[ℤ_[ℓ]] TateModule ℓ R => b.baseChange ℚ_[ℓ])
      (tateIdentityRetag_intertwines ℓ p ι aH aR aG hp hi e he)
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hh
    exact hh
  refine ⟨s.trans d.symm, ?_⟩
  apply LinearMap.ext
  intro x
  change d.symm (s (a x)) = (TateModule.map ℓ aH).baseChange ℚ_[ℓ] (d.symm (s x))
  apply d.injective
  calc
    _ = s (a x) := d.apply_symm_apply _
    _ = (TateModule.map ℓ aR).baseChange ℚ_[ℓ] (s x) := DFunLike.congr_fun hs x
    _ = (TateModule.map ℓ aR).baseChange ℚ_[ℓ] (d (d.symm (s x))) :=
      congrArg ((TateModule.map ℓ aR).baseChange ℚ_[ℓ]) (d.apply_symm_apply (s x)).symm
    _ = _ := (DFunLike.congr_fun hd (d.symm (s x))).symm

end
end DotTwoMerel

end Src_DotTwoRationalIdentityTateIntertwinerDraft
