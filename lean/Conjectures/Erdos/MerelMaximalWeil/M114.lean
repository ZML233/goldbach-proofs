import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M056
import Conjectures.Erdos.MerelMaximalWeil.M072
import Conjectures.Erdos.MerelMaximalWeil.M096
import Conjectures.Erdos.MerelMaximalWeil.M103
import Conjectures.Erdos.MerelMaximalWeil.M106
import Conjectures.Erdos.MerelMaximalWeil.M109
import Conjectures.Erdos.MerelMaximalWeil.M110
import Conjectures.Erdos.MerelMaximalWeil.M111
import Conjectures.Erdos.MerelMaximalWeil.M112
import Conjectures.Erdos.MerelMaximalWeil.M113

section Src_DotTwoActualCofiniteLocalReceiptDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing IsDedekindDomain NumberField GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField CategoryTheory.MonObj
namespace DotTwoMerel
noncomputable section
open EngineAConditionalDraft EngineAProperIdentityReceiverDraft
open ProperNativeResidueReceiverDraft WholeMarkedTateFrobeniusDraft

private theorem marked_det_at_chosen_cofinite_frob
    {K F Ω : Type} [Field K] [NumberField K] [CharZero K]
    [Field F] [CharZero F] [Algebra K F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] [IsGalois F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    [Algebra (AlgebraicClosure K) Ω] [IsScalarTower K (AlgebraicClosure K) Ω]
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (M : AbelianBadPlaces.GoodModelGeneric K (nativeOfNaturalPointGroups X J hn).toGrp)
    (d ℓ : ℕ) [Fact ℓ.Prime] (hdim : topologicalKrullDim X.left = d)
    (b : Module.Basis (Fin (2*d)) ℤ_[ℓ] (TateModule ℓ (RelativeGroupLaw.AlgPoints
      (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) (AlgebraicClosure K))))
    (p : ℕ) {Γ Θ : Type} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation F Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring] [IsFractionRing v.valuationSubring F]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [CharP (ResidueField v.valuationSubring) p] [Fintype (ResidueField v.valuationSubring)]
    (iV : 𝓞 K →+* v.valuationSubring)
    (hiV : ∀ z : 𝓞 K, algebraMap v.valuationSubring F (iV z) = algebraMap K F (z : K))
    (ha : IsUnit (iV M.a)) (hu : IsUnit (ℓ : v.valuationSubring)) (hpℓ : p ≠ ℓ)
    {Y : Scheme} {f : Y ⟶ Spec (.of v.valuationSubring)} (LB : RelativeGroupLaw v.valuationSubring f)
    (hc : LB.IsCommutative) (hN : NeronModelPropertyBundle v.valuationSubring F f)
    (mark : (Over.pullback (specGenericFibreInclusion v.valuationSubring F)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
      (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn))
    (hProper : HasProperNativeResidueIdentity (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    (g : Ω ≃ₐ[F] Ω)
    (hg : ∀ x : ResidueField w.valuationSubring, henselianResidueAction v w g x =
      x ^ Fintype.card (ResidueField v.valuationSubring)) :
    LinearMap.det (nativeTateAction ℓ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn)
        (AlgebraicClosure K)) ((g.restrictScalars K).restrictNormal (AlgebraicClosure K))) =
      (Fintype.card (ResidueField v.valuationSubring) : ℤ_[ℓ]) ^ d := by
  classical
  let R := v.valuationSubring
  let C := AlgebraicClosure K
  let iC : C →ₐ[K] Ω := IsScalarTower.toAlgHom K C Ω
  letI : Smooth f := hN.smooth
  letI : IsSeparated f := hN.separated
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  let G := (Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).mapCommGrp.obj N
  obtain ⟨hPrK, hPrG, hSmG, hGcG, hdG⟩ := actual_marked_full_special_properties
    (K := K) (F := F) (R := R) X J hn LB hc hN mark hProper d hdim
  letI : IsProper (RelativeGroupLaw.genericFibreStr F f) := hPrK
  letI : IsProper G.X.hom := hPrG
  letI : Smooth G.X.hom := hSmG
  letI : GeometricallyConnected G.X.hom := hGcG
  have hI := alpoge_marked_tate_inertia_trivial (L := K) (F := F) (Ω := Ω) X J hn M
    v w iV hiV ha LB hc mark ℓ hu
  let σ := (g.restrictScalars K).restrictNormal C
  have hiC : iC.comp σ.toAlgHom = (g.restrictScalars K).toAlgHom.comp iC :=
    AlgHom.ext fun z => AlgEquiv.restrictNormal_commutes (g.restrictScalars K) C z
  let j := markedGlobalTateEquiv X J hn LB hc mark.symm ℓ iC
  let B := RelativeGroupLaw.AlgPoints (LB.genericFibre F)
    (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R F) hc) Ω
  let _ : AddCommGroup B := RelativeGroupLaw.AlgPoints.instAddCommGroup
  let _ : DistribMulAction (Ω ≃ₐ[F] Ω) B := RelativeGroupLaw.AlgPoints.instDistribMulAction
  letI : IsAlgClosure (ResidueField R) (ResidueField w.valuationSubring) :=
    henselianResidueExtension_isAlgClosure v w
  have eFull := exists_whole_markedTate_specialization_intertwines
    (K := F) (Ω := Ω) (Y := Y) (f := f) v w LB hc hN.neronMapping ℓ hu g
  obtain ⟨e, he⟩ := eFull hI
  let AG := RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn)
    (overRelativeGroupLaw_comm X J hn) C
  let _ : AddCommGroup AG := RelativeGroupLaw.AlgPoints.instAddCommGroup
  let _ : DistribMulAction (C ≃ₐ[K] C) AG := RelativeGroupLaw.AlgPoints.instDistribMulAction
  let a₀ := nativeTateAction ℓ (C ≃ₐ[K] C) AG σ
  let a₁ := nativeTateAction ℓ (Ω ≃ₐ[F] Ω) B g
  let s := (henselianResidueAction v w g).toAlgHom
  have hJ := markedGlobalTateEquiv_intertwines X J hn LB hc mark.symm ℓ iC σ g hiC
  change LinearMap.det (A := ℤ_[ℓ]) (M := TateModule ℓ AG) a₀ =
    (Fintype.card (ResidueField R) : ℤ_[ℓ]) ^ d
  let j' : TateModule ℓ AG ≃ₗ[ℤ_[ℓ]] TateModule ℓ B := j
  let t := finiteFieldTestObj (ResidueField R) (ResidueField w.valuationSubring)
  let _ : AddCommGroup (Additive (t ⟶ G.X)) := finiteFieldPointGroups G t
  let e' : TateModule ℓ B ≃ₗ[ℤ_[ℓ]] TateModule ℓ (Additive (t ⟶ G.X)) := e
  let b' : Module.Basis (Fin (2*d)) ℤ_[ℓ] (TateModule ℓ AG) := b
  have he' : e'.toLinearMap.comp a₁ =
      (TateModule.map ℓ (finiteFieldCoeffPointAction
        (k := ResidueField R) (L := ResidueField w.valuationSubring) G s)).comp e'.toLinearMap := he
  have hJ' : ∀ x, j' (a₀ x) = a₁ (j' x) := hJ
  exact finite_residue_frob_integral_det_comp (k := ResidueField R)
    (kbar := ResidueField w.valuationSubring) (A := AG) (B := B)
    G p ℓ d hpℓ hdG s hg a₀ a₁ (r := 2*d) b' j' e' hJ' he'

private theorem actual_cofinite_local_receipt_at_valuation
    {K F : Type} [Field K] [NumberField K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (M : AbelianBadPlaces.GoodModelGeneric K (nativeOfNaturalPointGroups X J hn).toGrp)
    (d ℓ : ℕ) [Fact ℓ.Prime] (hdim : topologicalKrullDim X.left = d)
    (b : Module.Basis (Fin (2*d)) ℤ_[ℓ] (TateModule ℓ (RelativeGroupLaw.AlgPoints
      (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) (AlgebraicClosure K))))
    (P : HeightOneSpectrum (𝓞 K)) (p : ℕ)
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    [IsDiscreteValuationRing v.valuationSubring] [IsFractionRing v.valuationSubring F]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [CharP (ResidueField v.valuationSubring) p] [Fintype (ResidueField v.valuationSubring)]
    (iV : 𝓞 K →+* v.valuationSubring)
    (hiV : ∀ z : 𝓞 K, algebraMap v.valuationSubring F (iV z) = algebraMap K F (z : K))
    (ek : ResidueField v.valuationSubring ≃+* ((𝓞 K) ⧸ P.asIdeal))
    (hk : ∀ z : 𝓞 K, ek (residue v.valuationSubring (iV z)) = Ideal.Quotient.mk P.asIdeal z)
    (ha : IsUnit (iV M.a)) (hu : IsUnit (ℓ : v.valuationSubring)) (hpℓ : p ≠ ℓ)
    {Y : Scheme} {f : Y ⟶ Spec (.of v.valuationSubring)} (LB : RelativeGroupLaw v.valuationSubring f)
    (hc : LB.IsCommutative) (hN : NeronModelPropertyBundle v.valuationSubring F f)
    (mark : (Over.pullback (specGenericFibreInclusion v.valuationSubring F)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
      (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn))
    (hProper : HasProperNativeResidueIdentity (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    (n : ℕ) (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (δ : (E ≃ₐ[K] E) →* (ZMod (ℓ ^ n))ˣ)
    (hcomp : δ.comp (AlgEquiv.restrictNormalHom E : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* (E ≃ₐ[K] E)) =
      tateCyclotomicRatioMod (K := K) (Ω := AlgebraicClosure K) b d n) :
    letI : NumberField E := NumberField.of_module_finite K E
    ∃ (W : HeightOneSpectrum (𝓞 E)) (σE : E ≃ₐ[K] E), W.under (𝓞 K) = P ∧
      (RingOfIntegers.mapAlgHom σE).IsArithFrobAt W.asIdeal ∧ δ σE = 1 := by
  classical
  let C := AlgebraicClosure K
  let Ω := AlgebraicClosure F
  obtain ⟨Wv, _, _, _, huw⟩ :=
    ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring_with_hasExtension (L := Ω) v
  let w := Wv.valuation
  letI : v.HasExtension w := huw
  obtain ⟨g, hg⟩ := henselianResidueAction_exists_frobenius v w
  letI : IsScalarTower K F Ω := inferInstanceAs (IsScalarTower K F (AlgebraicClosure F))
  let iC : C →ₐ[K] Ω := IsAlgClosed.lift (R := K) (M := Ω) (S := C)
  letI : Algebra C Ω := iC.toAlgebra
  letI : IsScalarTower K C Ω := IsScalarTower.of_algebraMap_eq fun a => (iC.commutes a).symm
  have hDetGlobal := marked_det_at_chosen_cofinite_frob (K := K) (F := F) (Ω := Ω)
    X J hn M d ℓ hdim b p v w iV hiV ha hu hpℓ LB hc hN mark hProper g hg
  exact exists_arithFrobAt_killing_descended_ratio_of_henselianFrob
    v w P iV hiV ek hk ℓ (2*d) d n hu b E δ hcomp g hg hDetGlobal

theorem actual_cofinite_local_receipt
    {K : Type} [Field K] [NumberField K] [CharZero K]
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (M : AbelianBadPlaces.GoodModelGeneric K (nativeOfNaturalPointGroups X J hn).toGrp)
    (d ℓ : ℕ) [Fact ℓ.Prime] (hdim : topologicalKrullDim X.left = d)
    (b : Module.Basis (Fin (2*d)) ℤ_[ℓ] (TateModule ℓ (RelativeGroupLaw.AlgPoints
      (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) (AlgebraicClosure K))))
    (P : HeightOneSpectrum (𝓞 K)) {p : ℕ} [Fact p.Prime] (hpP : (p : 𝓞 K) ∈ P.asIdeal)
    (V : NumberFieldValuedCompletion K P.asIdeal p)
    (hgood : M.a ∉ P.asIdeal) (hℓP : (ℓ : 𝓞 K) ∉ P.asIdeal) :
    letI : Field V.F := V.fField
    letI : CharZero V.F := V.fCharZero
    letI : Algebra K V.F := V.embed.toAlgebra
    let R := V.v.valuationSubring
    letI : IsDiscreteValuationRing R := V.vDVR
    letI : IsFractionRing R V.F := (Valuation.valuationSubring.integers (v := V.v)).isFractionRing
    ∀ {Y : Scheme} {f : Y ⟶ Spec (.of R)} (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
      (hN : NeronModelPropertyBundle R V.F f)
      (mark : (Over.pullback (specGenericFibreInclusion R V.F)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
        (Over.pullback (Spec.algebraMap K V.F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn)),
      HasProperNativeResidueIdentity (RelativeNativeMarkDraft.nativeOfLaw LB hc) →
      ∀ (n : ℕ) (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)),
        letI : NumberField E := NumberField.of_module_finite K E
        ∀ (δ : (E ≃ₐ[K] E) →* (ZMod (ℓ ^ n))ˣ),
          δ.comp (AlgEquiv.restrictNormalHom E : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* (E ≃ₐ[K] E)) =
            tateCyclotomicRatioMod (K := K) (Ω := AlgebraicClosure K) b d n →
          ∃ (W : HeightOneSpectrum (𝓞 E)) (σE : E ≃ₐ[K] E), W.under (𝓞 K) = P ∧
            (RingOfIntegers.mapAlgHom σE).IsArithFrobAt W.asIdeal ∧ δ σE = 1 := by
  classical
  letI : Field V.F := V.fField
  letI : CharZero V.F := V.fCharZero
  letI : Algebra K V.F := V.embed.toAlgebra
  let R := V.v.valuationSubring
  letI : IsDiscreteValuationRing R := V.vDVR
  letI : IsFractionRing R V.F := (Valuation.valuationSubring.integers (v := V.v)).isFractionRing
  dsimp only
  intro Y f LB hc hN mark hProper n E δ hcomp
  letI : NumberField E := NumberField.of_module_finite K E
  letI : HenselianRing R (maximalIdeal R) := V.vHensel
  letI : CharP (ResidueField R) p := V.vResChar
  letI : Finite (ResidueField R) := V.vResFinite
  letI : Fintype (ResidueField R) := Fintype.ofFinite _
  have hu : IsUnit (ℓ : R) := by
    simpa only [map_natCast] using V.iV_unit (ℓ : 𝓞 K) hℓP
  have hpℓ : p ≠ ℓ := fun e => hℓP (e ▸ hpP)
  exact actual_cofinite_local_receipt_at_valuation (K := K) (F := V.F) X J hn M d ℓ hdim b P p V.v
    V.iV V.iV_frac V.residueEquiv V.residue_iV (V.iV_unit M.a hgood) hu hpℓ LB hc hN mark hProper n E δ hcomp
end
end DotTwoMerel

end Src_DotTwoActualCofiniteLocalReceiptDraft

section Src_DotTwoHenselianLevelFiveKernelSetupDraft

open AlgebraicGeometry CategoryTheory IsLocalRing GoodReductionJacobian
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped TensorProduct

namespace DotTwoMerel

universe u

noncomputable section

theorem exists_henselianLevelFiveKernelSetup
    {K Ω : Type} {Γ Θ : Type u} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)]
    (p : ℕ) (hp23 : p = 2 ∨ p = 3) [CharP (ResidueField v.valuationSubring) p]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of K)}
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (h1 : ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v w s = 1 →
      ∀ y : L.AlgPoints hc Ω, 5 • y = 0 → s • y = y) :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let M := L.AlgPoints hc Ω
    let ρ := nativeTateAction 5 (Ω ≃ₐ[K] Ω) M
    let V := ℚ_[5] ⊗[ℤ_[5]] TateModule 5 M
    let q := Nat.card (ResidueField v.valuationSubring)
    IsUnit (5 : v.valuationSubring) ∧ 1 < q ∧
    ∃ s F : Ω ≃ₐ[K] Ω,
      henselianResidueAction v w s = 1 ∧
      (∀ a : ResidueField w.valuationSubring, henselianResidueAction v w F a = a ^ q) ∧
      (∀ x : TateModule 5 M, x ∈ (ρ s - 1).ker ↔
        ∀ g : Ω ≃ₐ[K] Ω, henselianResidueAction v w g = 1 → ρ g x = x) ∧
      let U := (ρ s - 1).baseChange ℚ_[5]
      let A : V ≃ₗ[ℚ_[5]] V := rationalInertiaGL (K := ℚ_[5]) ρ F
      IsNilpotent U ∧ A.toLinearMap = (ρ F).baseChange ℚ_[5] ∧
      (∀ x : V, x ∈ U.ker ↔ ∀ g : Ω ≃ₐ[K] Ω,
        henselianResidueAction v w g = 1 → (ρ g).baseChange ℚ_[5] x = x) ∧
      (U.ker ≤ U.ker.comap A.toLinearMap) ∧
      (U.ker ≤ U.ker.comap A.symm.toLinearMap) ∧
      A.toLinearMap * U * A.symm.toLinearMap = (1 + U) ^ q - 1 := by
  intro h5 M ρ V q
  letI : Fact (Nat.Prime 5) := h5
  have hp : p.Prime := by
    rcases hp23 with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  letI : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≠ p := by omega
  have hcp : Nat.Coprime 5 p := by rcases hp23 with rfl | rfl <;> decide
  have hu : IsUnit (5 : v.valuationSubring) := natCast_isUnit_of_coprime_residue_char p 5 hp hcp
  have hq : 1 < q := by
    change 1 < Nat.card (ResidueField v.valuationSubring)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  obtain ⟨s, F, hsI, hF, hs, hConj, _, hK⟩ :=
    exists_henselianMatchedInertiaFrobenius v w p 5 hp5 L hc h1
  let U := (ρ s - 1).baseChange ℚ_[5]
  have hNilI : IsNilpotent (ρ s - 1) :=
    henselian_nativeTate_unipotent_of_prime_level_no_rank v w p 5 (by decide) hp5 L hc h1 s hsI
  have hNil : IsNilpotent U := hNilI.map (Module.End.baseChangeHom ℤ_[5] ℚ_[5] (TateModule 5 M))
  let P := fun g : Ω ≃ₐ[K] Ω => henselianResidueAction v w g = 1
  have hP (u g : Ω ≃ₐ[K] Ω) (hg : P g) : P (u⁻¹ * g * u) := by
    change henselianResidueAction v w (u⁻¹ * g * u) = 1
    change henselianResidueAction v w g = 1 at hg
    simp [map_mul, map_inv, hg]
  have hcommon (x : V) : x ∈ U.ker ↔ ∀ g, P g → (ρ g).baseChange ℚ_[5] x = x := by
    change x ∈ ((ρ s - 1).baseChange ℚ_[5]).ker ↔ _
    rw [← hK]
    rfl
  obtain ⟨hA, hInv⟩ := rationalInertiaGL_ker_stable ρ s F P hP hcommon
  exact ⟨hu, hq, s, F, hsI, hF, hs, hNil, rationalInertiaGL_toLinearMap ρ F, hcommon,
    hA, hInv, rationalInertiaGL_conj_sub_one (K := ℚ_[5]) ρ s F q hConj⟩

end

end DotTwoMerel

end Src_DotTwoHenselianLevelFiveKernelSetupDraft

section Src_DotTwoMarkedUnramifiedProperIdentityDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped CategoryTheory.MonObj TensorProduct

namespace DotTwoMerel.MarkedUnramifiedProperIdentityDraft
noncomputable section
universe u

open EngineAConditionalDraft EngineAProperIdentityReceiverDraft
open MarkedFullTateGoodDraft WholeMarkedTateSpecializationDraft

theorem proper_identity_at_marked_inertia_trivial_place
    {K F Ω : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
    [Field Ω] [Algebra F Ω] [IsGalois F Ω] [IsAlgClosed Ω] [IsAlgClosure F Ω]
    {Γ Θ : Type u} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation F Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)]
    [IsAlgClosure (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)]
    {X : Over (Spec (CommRingCat.of K))}
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (g : ℕ) (hg : 0 < g) (hx : topologicalKrullDim X.left = g)
    {Y : Scheme} {f : Y ⟶ Spec (CommRingCat.of v.valuationSubring)}
    [Smooth f] [IsSeparated f] [QuasiCompact f]
    (LB : RelativeGroupLaw v.valuationSubring f) (hc : LB.IsCommutative)
    (hN : NeronUniqueExtension v.valuationSubring F f)
    (mark : (Over.pullback (specGenericFibreInclusion v.valuationSubring F)).mapCommGrp.obj
          (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
      (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn))
    (p ℓ : ℕ) [CharP (ResidueField v.valuationSubring) p] [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ) (hℓ : IsUnit (ℓ : v.valuationSubring))
    {S D : Type} [Ring S] [DivisionRing D] [Algebra ℚ D]
    (a : S → End (geometricSpecial (RelativeNativeMarkDraft.nativeOfLaw LB hc)))
    (ha1 : a 1 = 1) (ham : ∀ x y, a (x * y) = a x * a y)
    (haa : ∀ x y, a (x + y) = nativeGroupEndProduct (a x) (a y))
    (eD : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g) :
    let B := (LB.genericFibre F).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring F) hc) Ω
    (∀ s : Ω ≃ₐ[F] Ω, henselianResidueAction v w s = 1 →
      ∀ x : TateModule ℓ B, nativeTateAction ℓ (Ω ≃ₐ[F] Ω) B s x = x) →
    HasProperNativeResidueIdentity (RelativeNativeMarkDraft.nativeOfLaw LB hc) := by
  intro B hI
  let R := v.valuationSubring
  let j := specGenericFibreInclusion R F
  let b := Spec.algebraMap K F
  let G := overRelativeGroupLaw X J hn
  let I := (CommGrp.forget (Over (Spec (CommRingCat.of F)))).mapIso mark
  let eCar : pullback f j ≅ pullback X.hom b := (Over.forget _).mapIso I
  let _ : IsProper (RelativeGroupLaw.genericFibreStr F f) :=
    GroupSchemes.property_of_overIso (@IsProper) I.symm
      (inferInstanceAs (IsProper (pullback.snd X.hom b)))
  have hcard (n : ℕ) :
      Nat.card (Submodule.torsionBy ℤ B ((ℓ ^ n : ℕ) : ℤ)) = (ℓ ^ n) ^ (2 * g) :=
    markedNeron_natCard_generic_torsion (Ω := Ω) J hn hx LB hc mark.symm (ℓ ^ n)
      (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  obtain ⟨bA⟩ := TateModule.nonempty_basis_of_card_torsionBy ℓ (2 * g) hcard
  obtain ⟨eFull⟩ := exists_whole_markedTate_specialization_of_inertia_trivial
    v w LB hc hN ℓ hℓ hI
  exact exists_proper_marked_identity_of_full_specialization
    (L := ResidueField w.valuationSubring) LB hc G j b eCar g hg hx p ℓ hpℓ
    bA eFull a ha1 ham haa eD hS

end
end DotTwoMerel.MarkedUnramifiedProperIdentityDraft

end Src_DotTwoMarkedUnramifiedProperIdentityDraft

section Src_DotTwoNativeNeronFiniteIdentityFrobeniusDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped TensorProduct CategoryTheory.MonObj

namespace DotTwoMerel

universe u

noncomputable section


set_option maxHeartbeats 550000 in
set_option maxRecDepth 768 in
private theorem finiteIdentityCoeffSquare
    {k E : Type} [Field k] [Field E] [Algebra k E]
    {H G : CommGrp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (σ : E →ₐ[k] E) :
    (finiteFieldTestAdditiveMap i (L := E)).comp (finiteFieldCoeffPointAction H σ) =
      (finiteFieldCoeffPointAction G σ).comp (finiteFieldTestAdditiveMap i (L := E)) := by
  apply AddMonoidHom.ext
  intro x
  let z : finiteFieldTestObj k E ⟶ finiteFieldTestObj k E :=
    Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (finiteFieldTest_over σ)
  exact Category.assoc z x.toMul i.hom.hom.hom

set_option maxHeartbeats 550000 in
set_option maxRecDepth 768 in
private abbrev fixedFiniteIdentityModelFibre
    {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f) (hc : L.IsCommutative) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (residue R)))).mapCommGrp.obj
    (RelativeNativeMarkDraft.nativeOfLaw L hc)

set_option maxHeartbeats 550000 in
set_option maxRecDepth 768 in
private abbrev fixedFiniteIdentityGenericPoints
    {R K Ω : Type} [CommRing R] [Field K] [Field Ω] [Algebra R K] [Algebra K Ω]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) :=
  RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L)
    (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R K) hc) Ω

set_option maxHeartbeats 550000 in
set_option maxRecDepth 768 in
theorem exists_nativeNeronRationalFixedFiniteIdentityFrobeniusEquiv
    {K Ω : Type} {Γ Θ : Type u} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
    [Smooth f] [IsSeparated f] [QuasiCompact f]
    [IsProper (RelativeGroupLaw.genericFibreStr K f)]
    (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)
    (hN : NeronUniqueExtension v.valuationSubring K f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : v.valuationSubring))
    {H₀ : CommGrp (Over (Spec (CommRingCat.of (ResidueField v.valuationSubring))))}
    (i₀ : H₀ ⟶ fixedFiniteIdentityModelFibre L hc)
    [IsOpenImmersion i₀.hom.hom.hom.left] [IsClosedImmersion i₀.hom.hom.hom.left]
    [GeometricallyConnected H₀.X.hom]
    (s F : Ω ≃ₐ[K] Ω) (hsI : henselianResidueAction v w s = 1)
    (hs : let B := fixedFiniteIdentityGenericPoints (K := K) (Ω := Ω) L hc
      let _ : AddCommGroup B := RelativeGroupLaw.AlgPoints.instAddCommGroup
        (hc := RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc)
      let _ : DistribMulAction (Ω ≃ₐ[K] Ω) B := RelativeGroupLaw.AlgPoints.instDistribMulAction
        (hc := RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc)
      let ρ := nativeTateAction ℓ (Ω ≃ₐ[K] Ω) B
      ∀ x : TateModule ℓ B, x ∈ (ρ s - (LinearMap.id : Module.End ℤ_[ℓ] (TateModule ℓ B))).ker ↔
        ∀ g : Ω ≃ₐ[K] Ω, henselianResidueAction v w g = 1 → ρ g x = x) :
    let B := fixedFiniteIdentityGenericPoints (K := K) (Ω := Ω) L hc
    let _ : AddCommGroup B := RelativeGroupLaw.AlgPoints.instAddCommGroup
        (hc := RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc)
    let _ : DistribMulAction (Ω ≃ₐ[K] Ω) B := RelativeGroupLaw.AlgPoints.instDistribMulAction
        (hc := RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc)
    let ρ := nativeTateAction ℓ (Ω ≃ₐ[K] Ω) B
    let U := (ρ s - (LinearMap.id : Module.End ℤ_[ℓ] (TateModule ℓ B))).baseChange ℚ_[ℓ]
    let a := (ρ F).baseChange ℚ_[ℓ]
    let σ := (henselianResidueAction v w F).toAlgHom
    let t := finiteFieldTestObj (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)
    let _ : AddCommGroup (Additive (t ⟶ H₀.X)) := finiteFieldPointGroups H₀ t
    (∀ y : ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ B, y ∈ U.ker ↔
      ∀ g : Ω ≃ₐ[K] Ω, henselianResidueAction v w g = 1 → (ρ g).baseChange ℚ_[ℓ] y = y) ∧
    ∃ (hF : U.ker ≤ U.ker.comap a)
      (e : ↥U.ker ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (Additive (t ⟶ H₀.X))),
      e.toLinearMap.comp (a.restrict hF) =
        ((TateModule.map ℓ (finiteFieldCoeffPointAction H₀ σ)).baseChange ℚ_[ℓ]).comp
          e.toLinearMap := by
  intro B hB hAction ρ U a σ t hT
  let _ : AddCommGroup B := hB
  let _ : DistribMulAction (Ω ≃ₐ[K] Ω) B := hAction
  let _ : AddCommGroup (Additive (t ⟶ H₀.X)) := hT
  let r := Spec.map (CommRingCat.ofHom (residue v.valuationSubring))
  let G₀ := fixedFiniteIdentityModelFibre L hc
  let _ : LocallyOfFiniteType G₀.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f r))
  let _ : QuasiCompact G₀.X.hom := inferInstanceAs (QuasiCompact (pullback.snd f r))
  obtain ⟨hMem, hF, eS, heS⟩ :=
    exists_nativeNeronRationalInertiaFixedFrobeniusEquiv v w L hc hN ℓ hℓ s F hsI hs
  obtain ⟨p, hp⟩ := exists_henselianRelativeLawFiniteResidueRetag v w L hc F
  obtain ⟨j, hj, _⟩ := exists_finiteFieldIdentityTateEquiv (L := ResidueField w.valuationSubring) i₀ ℓ σ
  let q := TateModule.congr ℓ p
  let e := j.trans q.symm
  have he : q.toLinearMap.comp e.toLinearMap = TateModule.map ℓ (finiteFieldTestAdditiveMap i₀) := by
    apply LinearMap.ext
    intro y
    change q (q.symm (j y)) = TateModule.map ℓ (finiteFieldTestAdditiveMap i₀) y
    exact (q.apply_symm_apply _).trans (DFunLike.congr_fun hj y)
  obtain ⟨d, hd⟩ := exists_rationalTateSpecialization_to_identity_of_pointSquares ℓ (a.restrict hF)
    p (finiteFieldTestAdditiveMap i₀) (finiteFieldCoeffPointAction H₀ σ)
    (henselianResidueTestAction v w L hc F) (finiteFieldCoeffPointAction G₀ σ)
    hp (finiteIdentityCoeffSquare i₀ σ) e he eS heS
  exact ⟨hMem, hF, d, hd⟩

set_option maxHeartbeats 550000 in
set_option maxRecDepth 768 in
theorem nativeNeronRationalFixedFiniteIdentityFrobenius_det
    {K Ω : Type} {Γ Θ : Type u} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
    [Smooth f] [IsSeparated f] [QuasiCompact f]
    [IsProper (RelativeGroupLaw.genericFibreStr K f)]
    (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)
    (hN : NeronUniqueExtension v.valuationSubring K f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : v.valuationSubring))
    {H₀ : CommGrp (Over (Spec (CommRingCat.of (ResidueField v.valuationSubring))))}
    (i₀ : H₀ ⟶ fixedFiniteIdentityModelFibre L hc)
    [IsOpenImmersion i₀.hom.hom.hom.left] [IsClosedImmersion i₀.hom.hom.hom.left]
    [GeometricallyConnected H₀.X.hom]
    (s F : Ω ≃ₐ[K] Ω) (hsI : henselianResidueAction v w s = 1)
    (hs : let B := fixedFiniteIdentityGenericPoints (K := K) (Ω := Ω) L hc
      let _ : AddCommGroup B := RelativeGroupLaw.AlgPoints.instAddCommGroup
        (hc := RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc)
      let _ : DistribMulAction (Ω ≃ₐ[K] Ω) B := RelativeGroupLaw.AlgPoints.instDistribMulAction
        (hc := RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc)
      let ρ := nativeTateAction ℓ (Ω ≃ₐ[K] Ω) B
      ∀ x : TateModule ℓ B, x ∈ (ρ s - (LinearMap.id : Module.End ℤ_[ℓ] (TateModule ℓ B))).ker ↔
        ∀ g : Ω ≃ₐ[K] Ω, henselianResidueAction v w g = 1 → ρ g x = x) :
    let B := fixedFiniteIdentityGenericPoints (K := K) (Ω := Ω) L hc
    let _ : AddCommGroup B := RelativeGroupLaw.AlgPoints.instAddCommGroup
        (hc := RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc)
    let _ : DistribMulAction (Ω ≃ₐ[K] Ω) B := RelativeGroupLaw.AlgPoints.instDistribMulAction
        (hc := RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc)
    let ρ := nativeTateAction ℓ (Ω ≃ₐ[K] Ω) B
    let U := (ρ s - (LinearMap.id : Module.End ℤ_[ℓ] (TateModule ℓ B))).baseChange ℚ_[ℓ]
    let a := (ρ F).baseChange ℚ_[ℓ]
    ∃ hF : U.ker ≤ U.ker.comap a,
      LinearMap.det (a.restrict hF) =
        finiteFieldCoeffTateDet H₀ (henselianResidueAction v w F).toAlgHom ℓ := by
  intro B hB hAction ρ U a
  let _ : AddCommGroup B := hB
  let _ : DistribMulAction (Ω ≃ₐ[K] Ω) B := hAction
  obtain ⟨_, hF, e, he⟩ :=
    exists_nativeNeronRationalFixedFiniteIdentityFrobeniusEquiv v w L hc hN ℓ hℓ i₀ s F hsI hs
  let c := (TateModule.map ℓ
    (finiteFieldCoeffPointAction H₀ (henselianResidueAction v w F).toAlgHom)).baseChange ℚ_[ℓ]
  have h : (e.toLinearMap.comp (a.restrict hF)).comp e.symm.toLinearMap = c := by
    apply LinearMap.ext
    intro y
    change e (a.restrict hF (e.symm y)) = c y
    exact (DFunLike.congr_fun he (e.symm y)).trans (congrArg c (e.apply_symm_apply y))
  refine ⟨hF, ?_⟩
  change LinearMap.det (a.restrict hF) = LinearMap.det c
  rw [← h]
  exact (LinearMap.det_conj (a.restrict hF) e).symm

end

end DotTwoMerel

end Src_DotTwoNativeNeronFiniteIdentityFrobeniusDraft
