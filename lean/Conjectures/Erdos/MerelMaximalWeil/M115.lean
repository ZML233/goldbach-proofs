import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M104
import Conjectures.Erdos.MerelMaximalWeil.M109
import Conjectures.Erdos.MerelMaximalWeil.M110
import Conjectures.Erdos.MerelMaximalWeil.M111
import Conjectures.Erdos.MerelMaximalWeil.M112
import Conjectures.Erdos.MerelMaximalWeil.M113
import Conjectures.Erdos.MerelMaximalWeil.M114

section Src_DotTwoCofiniteMarkedModelAtPlaceDraft

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField TensorProduct

namespace DotTwoMerel
noncomputable section

open EngineAConditionalDraft EngineAProperIdentityReceiverDraft MarkedUnramifiedProperIdentityDraft

theorem exists_proper_marked_model_at_cofinite_place
    {K S D : Type} [Field K] [NumberField K] [CharZero K]
    [Ring S] [DivisionRing D] [Algebra ℚ D]
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom] (J : ∀ T, AddCommGroup (T ⟶ X))
    (hn : PointAdditionNatural X J)
    (a : S → End (nativeOfNaturalPointGroups X J hn))
    (ha1 : a 1 = 1) (ham : ∀ x y, a (x * y) = a x * a y)
    (haa : ∀ x y, a (x + y) = nativeGroupEndProduct (a x) (a y))
    (g : ℕ) (hg : 0 < g) (hx : topologicalKrullDim X.left = g)
    (eD : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (M : AbelianBadPlaces.GoodModelGeneric K (nativeOfNaturalPointGroups X J hn).toGrp)
    {P : Ideal (𝓞 K)} {p : ℕ} [Fact p.Prime] (hpP : (p : 𝓞 K) ∈ P)
    (V : NumberFieldValuedCompletion K P p) (hgood : M.a ∉ P) (hℓP : (ℓ : 𝓞 K) ∉ P) :
    letI : Field V.F := V.fField
    letI : Algebra K V.F := V.embed.toAlgebra
    let R := V.v.valuationSubring
    letI : IsDiscreteValuationRing R := V.vDVR
    letI : IsFractionRing R V.F := (Valuation.valuationSubring.integers (v := V.v)).isFractionRing
    ∃ (Y : Scheme) (f : Y ⟶ Spec (.of R)) (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative),
      NeronModelPropertyBundle R V.F f ∧
      Nonempty ((Over.pullback (specGenericFibreInclusion R V.F)).mapCommGrp.obj
          (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
        (Over.pullback (Spec.algebraMap K V.F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn)) ∧
      HasProperNativeResidueIdentity (RelativeNativeMarkDraft.nativeOfLaw LB hc) := by
  dsimp only
  letI : Field V.F := V.fField
  letI : CharZero V.F := V.fCharZero
  letI : Algebra K V.F := V.embed.toAlgebra
  let R := V.v.valuationSubring
  letI : IsDiscreteValuationRing R := V.vDVR
  letI : HenselianLocalRing R := V.vHenselLocal
  letI : HenselianRing R (IsLocalRing.maximalIdeal R) := V.vHensel
  letI : IsFractionRing R V.F := (Valuation.valuationSubring.integers (v := V.v)).isFractionRing
  letI : CharP (IsLocalRing.ResidueField R) p := V.vResChar
  letI : Finite (IsLocalRing.ResidueField R) := V.vResFinite
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  obtain ⟨Y, f, LB, hc, hN, ⟨mark⟩⟩ :=
    exists_marked_DVR_model (R := R) (F := V.F) X J hn
  letI : Smooth f := hN.smooth
  letI : IsSeparated f := hN.separated
  letI : QuasiCompact f := hN.quasiCompact
  obtain ⟨A, hA1, hAm, hAa⟩ :=
    exists_geometric_special_action_of_marked_generic X J hn a ha1 ham haa LB hc hN mark
  let Ω := AlgebraicClosure V.F
  obtain ⟨W, _, _, _, hExt⟩ :=
    ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring_with_hasExtension
      (L := Ω) V.v
  letI : V.v.HasExtension W.valuation := hExt
  letI : IsAlgClosure (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField W.valuation.valuationSubring) :=
    henselianResidueExtension_isAlgClosure V.v W.valuation
  have hpℓ : p ≠ ℓ := fun e => hℓP (e ▸ hpP)
  have hu : IsUnit (ℓ : R) := by
    simpa only [map_natCast] using V.iV_unit (ℓ : 𝓞 K) hℓP
  have haV : IsUnit (V.iV M.a) := V.iV_unit M.a hgood
  have hI := alpoge_marked_tate_inertia_trivial (L := K) (F := V.F) (Ω := Ω)
    X J hn M V.v W.valuation V.iV V.iV_frac haV LB hc mark ℓ hu
  have hProper := proper_identity_at_marked_inertia_trivial_place
    (K := K) (F := V.F) (Ω := Ω) (X := X) (Y := Y) (f := f) (S := S) (D := D)
    V.v W.valuation J hn g hg hx LB hc hN.neronMapping mark p ℓ hpℓ hu A hA1 hAm hAa eD hS hI
  exact ⟨Y, f, LB, hc, hN, ⟨mark⟩, hProper⟩

end
end DotTwoMerel

end Src_DotTwoCofiniteMarkedModelAtPlaceDraft

section Src_DotTwoHenselianLevelFivePowerObstructionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped TensorProduct CategoryTheory.MonObj

namespace DotTwoMerel.MarkedEngineAPowerObstructionDraft
noncomputable section
universe u

open EngineAConditionalDraft FrobeniusReciprocalPolynomialDraft

theorem hasNativePowerObstruction_of_henselian_level_five
    {K Ω : Type} {Γ Θ : Type u} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)]
    (p : ℕ) (hp23 : p = 2 ∨ p = 3) [CharP (ResidueField v.valuationSubring) p]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
    [Smooth f] [IsSeparated f] [QuasiCompact f]
    [IsProper (RelativeGroupLaw.genericFibreStr K f)]
    [Smooth (RelativeGroupLaw.genericFibreStr K f)]
    [GeometricallyConnected (RelativeGroupLaw.genericFibreStr K f)]
    (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)
    (hN : NeronUniqueExtension v.valuationSubring K f)
    (g : ℕ) [Fact (Nat.Prime 5)] :
    let M := (L.genericFibre K).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω
    (∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v w s = 1 →
      ∀ y : M, 5 • y = 0 → s • y = y) →
    Module.Basis (Fin (2 * g)) ℤ_[5] (TateModule 5 M) →
    (∀ F : Ω ≃ₐ[K] Ω, IsUnit (5 : v.valuationSubring) →
      (∀ z : ResidueField w.valuationSubring,
        henselianResidueAction v w F z = z ^ Nat.card (ResidueField v.valuationSubring)) →
      LinearMap.det ((nativeTateAction 5 (Ω ≃ₐ[K] Ω) M F).baseChange ℚ_[5]) =
        (Nat.card (ResidueField v.valuationSubring) : ℚ_[5]) ^ g) →
    HasNativePowerObstruction (RelativeNativeMarkDraft.nativeOfLaw L hc) p g := by
  intro M hLevel b hDet
  have hp : p.Prime := by
    rcases hp23 with h₂ | h₃
    · simpa only [h₂] using Nat.prime_two
    · simpa only [h₃] using Nat.prime_three
  let _ : Fact p.Prime := ⟨hp⟩
  let R := v.valuationSubring
  let E := ResidueField w.valuationSubring
  let _ : IsAlgClosure (ResidueField R) E := henselianResidueExtension_isAlgClosure v w
  let j := specGenericFibreInclusion R K
  let hcK : (L.genericFibre K).IsCommutative :=
    RelativeGroupLaw.IsCommutative.baseChange j hc
  let ρ := nativeTateAction 5 (Ω ≃ₐ[K] Ω) M
  let V := ℚ_[5] ⊗[ℤ_[5]] TateModule 5 M
  obtain ⟨hunit, _, s, F, hsI, hFq, hs, hNil, hA, _, hStable, _, hConj⟩ :=
    exists_henselianLevelFiveKernelSetup v w p hp23 (L.genericFibre K) hcK hLevel
  let U := (ρ s - 1).baseChange ℚ_[5]
  let A : V ≃ₗ[ℚ_[5]] V := rationalInertiaGL (K := ℚ_[5]) ρ F
  let bV : Module.Basis (Fin (2 * g)) ℚ_[5] V := b.baseChange ℚ_[5]
  let _ : Module.Finite ℚ_[5] V := Module.Finite.of_basis bV
  have hRank : Module.finrank ℚ_[5] V = 2 * g :=
    (Module.finrank_eq_card_basis bV).trans (Fintype.card_fin _)
  have hConj' : A.toLinearMap * U * A.symm.toLinearMap =
      (1 + U) ^ Fintype.card (ResidueField R) - 1 := by
    simpa only [Nat.card_eq_fintype_card] using hConj
  have hD : A.toLinearMap.det = (Fintype.card (ResidueField R) : ℚ_[5]) ^ g :=
    (congrArg LinearMap.det hA).trans (by
      simpa only [Nat.card_eq_fintype_card] using hDet F hunit hFq)
  let σ : E →ₐ[ResidueField R] E := (henselianResidueAction v w F).toAlgHom
  have hσ (x : E) : σ x = x ^ Fintype.card (ResidueField R) := by
    change henselianResidueAction v w F x = x ^ Fintype.card (ResidueField R)
    simpa only [Nat.card_eq_fintype_card] using hFq x
  intro H i₀ ho₀ hc₀ hg₀ _ m P a i hf hi hpP hsP hgcP hsmall
  let _ : IsOpenImmersion i₀.hom.hom.hom.left := ho₀
  let _ : IsClosedImmersion i₀.hom.hom.hom.left := hc₀
  let _ : GeometricallyConnected H.X.hom := hg₀
  let _ : IsClosedImmersion i.hom.hom.hom.left := hi
  let _ : IsProper P.X.hom := hpP
  let _ : Smooth P.X.hom := hsP
  let _ : GeometricallyConnected P.X.hom := hgcP
  obtain ⟨_, hA₀, e, he⟩ :=
    exists_nativeNeronRationalFixedFiniteIdentityFrobeniusEquiv v w L hc hN 5 hunit i₀ s F hsI hs
  exact no_strict_native_power_image_of_matched_rational_inertia a i p 5 m (by omega) hf
    g hsmall σ hσ U A hNil hStable hConj' hD hRank e he

end
end DotTwoMerel.MarkedEngineAPowerObstructionDraft

end Src_DotTwoHenselianLevelFivePowerObstructionDraft

section Src_DotTwoCofiniteMarkedModelDetDraft

open AlgebraicGeometry CategoryTheory IsDedekindDomain GoodReductionJacobian NeronModelInfra
open scoped NumberField TensorProduct

namespace DotTwoMerel
noncomputable section

open EngineAConditionalDraft AlpogeCofinitePrimeSupportDraft

theorem actual_cyclotomic_det_of_global_end_action
    {K S D : Type} [Field K] [NumberField K] [CharZero K]
    [Ring S] [DivisionRing D] [Algebra ℚ D]
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom] (J : ∀ T, AddCommGroup (T ⟶ X))
    (hn : PointAdditionNatural X J)
    (a : S → End (nativeOfNaturalPointGroups X J hn))
    (ha1 : a 1 = 1) (ham : ∀ x y, a (x * y) = a x * a y)
    (haa : ∀ x y, a (x + y) = nativeGroupEndProduct (a x) (a y))
    (g : ℕ) (hg : 0 < g) (hx : topologicalKrullDim X.left = g)
    (eD : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (b : Module.Basis (Fin (2*g)) ℤ_[ℓ] (TateModule ℓ
      ((overRelativeGroupLaw X J hn).AlgPoints (overRelativeGroupLaw_comm X J hn)
        (AlgebraicClosure K)))) :
    tateDetBasis (G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) b =
      (galCyclotomic K (AlgebraicClosure K) ℓ) ^ g := by
  classical
  let G := overRelativeGroupLaw X J hn
  let hcG : G.IsCommutative := fun {T} t x y =>
    overRelativeGroupLaw_comm X J hn (T := T) t x y
  have hA : AbelianSchemePropertyBundle K X.hom :=
    ⟨inferInstance, inferInstance, fun x => X.hom.isConnected_preimage_singleton x, ⟨G⟩⟩
  obtain ⟨M⟩ := AbelianBadPlaces.hM_generic_holds K
    (nativeOfNaturalPointGroups X J hn).toGrp inferInstance hA.geometricallyIntegral
  have hfin := finite_exception_places M.a M.ha ℓ (Fact.out : ℓ.Prime).ne_zero
  apply actual_geometric_tateDet_eq_cyclotomic_of_cofinite_receipts
    (K := K) (X := X.left) (f := X.hom) G hcG g ℓ hx b hfin.toFinset
  intro n E δ hcomp P hPS
  letI : NumberField E := NumberField.of_module_finite K E
  have hexc : ¬ (M.a ∈ P.asIdeal ∨ (ℓ : 𝓞 K) ∈ P.asIdeal) := by
    intro h
    exact hPS (hfin.mem_toFinset.mpr h)
  have hgood : M.a ∉ P.asIdeal := fun h => hexc (Or.inl h)
  have hℓP : (ℓ : 𝓞 K) ∉ P.asIdeal := fun h => hexc (Or.inr h)
  obtain ⟨p, hp, hpP⟩ := exists_prime_residue_characteristic P
  letI : Fact p.Prime := ⟨hp⟩
  letI : P.asIdeal.IsMaximal := P.isMaximal
  obtain ⟨V⟩ := exists_numberFieldValuedCompletion P.asIdeal p hp hpP
  obtain ⟨Y, f, LB, hc, hN, ⟨mark⟩, hProper⟩ :=
    exists_proper_marked_model_at_cofinite_place (K := K) (S := S) (D := D)
      X J hn a ha1 ham haa g hg hx eD hS
      ℓ M hpP V hgood hℓP
  exact actual_cofinite_local_receipt (K := K) X J hn M g ℓ hx b P (p := p) hpP V hgood hℓP
    (Y := Y) (f := f) LB hc hN mark hProper n E δ hcomp

end
end DotTwoMerel

end Src_DotTwoCofiniteMarkedModelDetDraft

section Src_DotTwoFrozenLevelGlobalDetDraft

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open scoped BigOperators TensorProduct

namespace DotTwoMerel
noncomputable section
open EngineAConditionalDraft EngineAProperIdentityReceiverDraft

theorem frozen_level_tate_cyclotomic_det
    {K : Type} [Field K] [NumberField K] (g : ℕ) (hg : 1 ≤ g)
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (hx : topologicalKrullDim X.left = g) (hs : ¬ FrozenHasSubgroup X J g)
    (hRank : FrozenEndRank X J g)
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (v : geomBase K ⟶ numberLevel L)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))))
    (h3 : LevelFixed J v 3) (ℓ : ℕ) [Fact ℓ.Prime] :
    let B := numberLevel L
    let X' := MerelTower.Relative.changeBase B X
    let J' := MerelTower.Relative.relGroup B X J
    let hn' := MerelTower.Relative.natural_group B X J hn
    ∃ b : Module.Basis (Fin (2*g)) ℤ_[ℓ] (TateModule ℓ
      ((overRelativeGroupLaw X' J' hn').AlgPoints (overRelativeGroupLaw_comm X' J' hn')
        (AlgebraicClosure L))),
      tateDetBasis (G := AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) b =
        (galCyclotomic L (AlgebraicClosure L) ℓ) ^ g := by
  classical
  intro B X' J' hn'
  letI : NumberField L := NumberField.of_module_finite K L
  obtain ⟨hp', hsm', hgc', hx'⟩ := frozen_level_geometry L X J hn hx
  letI : IsProper X'.hom := hp'
  letI : Smooth X'.hom := hsm'
  letI : GeometricallyConnected X'.hom := hgc'
  let SEnd := ↥(naturalAdditiveEndSubring (B := B) J hn)
  obtain ⟨D⟩ := exists_frozen_level_division_data g hg X J hn hx hs hRank L v hv h3
  letI : DivisionRing D.D := D.division
  letI : Algebra ℚ D.D := D.ratAlgebra
  let G := overRelativeGroupLaw X' J' hn'
  let hcG : G.IsCommutative := fun {T} t x y =>
    overRelativeGroupLaw_comm X' J' hn' (T := T) t x y
  let M := G.AlgPoints hcG (AlgebraicClosure L)
  have hcard (n : ℕ) : Nat.card (Submodule.torsionBy ℤ M ((ℓ ^ n : ℕ) : ℤ)) =
      (ℓ ^ n) ^ (2 * g) := CharZeroRank.charZero_native_torsion_card_pow G hcG hx' ℓ n
  obtain ⟨b⟩ := TateModule.nonempty_basis_of_card_torsionBy ℓ (2 * g) hcard
  let a : SEnd → End (nativeOfNaturalPointGroups X' J' hn') := levelEndNativeEnd B J hn
  refine ⟨b, actual_cyclotomic_det_of_global_end_action (K := L) (S := SEnd) (D := D.D)
    X' J' hn' a ?_ ?_ ?_ g (by omega) hx' D.eD D.rank ℓ b⟩
  · exact levelEndNativeEnd_one B J hn
  · exact levelEndNativeEnd_mul B J hn
  · exact levelEndNativeEnd_add B J hn

end
end DotTwoMerel

end Src_DotTwoFrozenLevelGlobalDetDraft

section Src_DotTwoFrozenMarkedBadFrobeniusInputsDraft

open AlgebraicGeometry CategoryTheory IsLocalRing GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel.EngineAConditionalDraft

open DotTwoMerel.EngineAProperIdentityReceiverDraft

noncomputable section

universe u


set_option maxHeartbeats 520000 in
set_option maxRecDepth 768 in
theorem frozenLevelFive_marked_badFrobenius_inputs
    {K : Type} [Field K] [NumberField K] [CharZero K]
    (g : ℕ) (hg : 1 ≤ g)
    (X : Over (Spec (CommRingCat.of K))) [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom] (J : ∀ T, AddCommGroup (T ⟶ X))
    (hn : PointAdditionNatural X J) (hx : topologicalKrullDim X.left = g)
    (hs : ¬ FrozenHasSubgroup X J g) (hRank : FrozenEndRank X J g)
    (B : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K B]
    (vLevel : geomBase K ⟶ numberLevel B)
    (hvLevel : vLevel.left = Spec.map (CommRingCat.ofHom (algebraMap B (AlgebraicClosure K))))
    (h3 : LevelFixed J vLevel 3) (h5 : LevelFixed J vLevel 5)
    {F Ω : Type} {Γ Θ : Type u} [Field F] [Field Ω] [IsAlgClosed Ω]
    [Algebra B F] [Algebra K F] [IsScalarTower K B F]
    [Algebra F Ω] [IsGalois F Ω] [Algebra B Ω] [Algebra K Ω]
    [IsScalarTower B F Ω] [IsScalarTower K F Ω] [IsScalarTower K B Ω]
    [Algebra (AlgebraicClosure B) Ω] [IsScalarTower B (AlgebraicClosure B) Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation F Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    {Y : Scheme} {f : Y ⟶ Spec (CommRingCat.of v.valuationSubring)}
    (LB : RelativeGroupLaw v.valuationSubring f) (hc : LB.IsCommutative)
    (mark : (Over.pullback (specGenericFibreInclusion v.valuationSubring F)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
      (Over.pullback (Spec.algebraMap B F)).mapCommGrp.obj (levelNativeGroup (numberLevel B) J hn))
    [Fact (Nat.Prime 5)] :
    let M := (LB.genericFibre F).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring F) hc) Ω
    (∀ s : Ω ≃ₐ[F] Ω, henselianResidueAction v w s = 1 →
      ∀ y : M, 5 • y = 0 → s • y = y) ∧
    ∃ bN : Module.Basis (Fin (2 * g)) ℤ_[5] (TateModule 5 M),
      ∀ a : Ω ≃ₐ[F] Ω, IsUnit (5 : v.valuationSubring) →
        (∀ z : ResidueField w.valuationSubring, henselianResidueAction v w a z =
          z ^ Nat.card (ResidueField v.valuationSubring)) →
        LinearMap.det ((nativeTateAction 5 (Ω ≃ₐ[F] Ω) M a).baseChange ℚ_[5]) =
          (Nat.card (ResidueField v.valuationSubring) : ℚ_[5]) ^ g := by
  intro M
  constructor
  · intro s _ y hy
    exact frozenLevelFive_fixed_on_marked_level_model J hn B vLevel hvLevel h5 LB hc mark s y hy
  · let L := numberLevel B
    let X' := MerelTower.Relative.changeBase L X
    let J' := MerelTower.Relative.relGroup L X J
    let hn' := MerelTower.Relative.natural_group L X J hn
    obtain ⟨hProper, hSmooth, _, _⟩ := frozen_level_geometry B X J hn hx
    letI : IsProper X'.hom := hProper
    letI : Smooth X'.hom := hSmooth
    obtain ⟨b, hb⟩ := frozen_level_tate_cyclotomic_det g hg X J hn hx hs hRank B vLevel hvLevel h3 5
    exact markedGlobal_badFrobenius_local_basis_det v w X' J' hn' LB hc mark.symm 5 (2 * g) g b hb

end

end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoFrozenMarkedBadFrobeniusInputsDraft

section Src_DotTwoEngineAFinalDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel.EngineAFinalDraft

noncomputable section

open EngineAConditionalDraft MarkedEngineAPowerObstructionDraft


set_option maxHeartbeats 450000 in
set_option maxRecDepth 768 in
theorem markedValuedLevelPowerObstruction_for_frozen :
    MarkedValuedLevelPowerObstruction := by
  classical
  intro K kField kNumber g hg X J hpX hsX hcX hx hs hRank hn L hL v hv h3 h5
    p hp23 P hP hpP V C Y f LB hc hN mark
  let _ : IsProper X.hom := hpX
  let _ : Smooth X.hom := hsX
  let _ : GeometricallyConnected X.hom := hcX
  let _ : NumberField L := NumberField.of_module_finite K L
  letI : Field V.F := V.fField
  letI : CharZero V.F := V.fCharZero
  letI : Algebra L V.F := V.embed.toAlgebra
  let F := V.F
  let R := V.v.valuationSubring
  letI : Field F := V.fField
  letI : CommRing C.R := C.rRing
  letI : IsDomain C.R := C.rDomain
  letI : IsDiscreteValuationRing C.R := C.rDVR
  letI : Field C.F := C.fField
  letI : Algebra C.R C.F := C.fAlgebra
  letI : IsFractionRing C.R C.F := C.fFrac
  letI : Algebra C.R F := C.fAlgebra
  letI : Algebra R F := C.fAlgebra
  letI : IsDiscreteValuationRing R := V.vDVR
  letI : IsFractionRing R V.F := (Valuation.valuationSubring.integers (v := V.v)).isFractionRing
  letI : HenselianRing R (maximalIdeal R) := V.vHensel
  letI : CharP (ResidueField R) p := V.vResChar
  letI : Finite (ResidueField R) := V.vResFinite
  letI : Fintype (ResidueField R) := Fintype.ofFinite _
  let fR : Y ⟶ Spec (CommRingCat.of R) := f
  let LBR : RelativeGroupLaw R fR := LB
  let hcR : LBR.IsCommutative := hc
  let hNR : NeronModelPropertyBundle R F fR := hN
  letI : Smooth fR := hNR.smooth
  letI : IsSeparated fR := hNR.separated
  letI : QuasiCompact fR := hNR.quasiCompact
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  letI : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  letI : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let Ω := AlgebraicClosure F
  letI : Field Ω := inferInstanceAs (Field (AlgebraicClosure F))
  letI : Algebra L Ω := inferInstanceAs (Algebra L (AlgebraicClosure F))
  letI : Algebra K Ω := inferInstanceAs (Algebra K (AlgebraicClosure F))
  letI : IsScalarTower L F Ω := inferInstanceAs (IsScalarTower L F (AlgebraicClosure F))
  letI : IsScalarTower K F Ω := inferInstanceAs (IsScalarTower K F (AlgebraicClosure F))
  letI : IsScalarTower K L Ω := inferInstanceAs (IsScalarTower K L (AlgebraicClosure F))
  letI : Module.IsTorsionFree L Ω :=
    (Module.isTorsionFree_iff_algebraMap_injective (R := L) (A := Ω)).2 (algebraMap L Ω).injective
  let iC : AlgebraicClosure L →ₐ[L] Ω :=
    IsAlgClosed.lift (R := L) (M := Ω) (S := AlgebraicClosure L)
  let _ : Algebra (AlgebraicClosure L) Ω := iC.toAlgebra
  let _ : IsScalarTower L (AlgebraicClosure L) Ω :=
    IsScalarTower.of_algebraMap_eq fun a => (iC.commutes a).symm
  obtain ⟨Wv, _, _, _, hExt⟩ :=
    ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring_with_hasExtension
      (L := Ω) V.v
  let w := Wv.valuation
  let _ : V.v.HasExtension w := hExt
  let B := numberLevel L
  let X' := MerelTower.Relative.changeBase B X
  let d := Spec.algebraMap L F
  let j := specGenericFibreInclusion R F
  let N := RelativeNativeMarkDraft.nativeOfLaw LBR hcR
  let m : (Over.pullback j).mapCommGrp.obj N ≅
      (Over.pullback d).mapCommGrp.obj (levelNativeGroup B J hn) := mark
  obtain ⟨hp', hsm', hgc', _⟩ := frozen_level_geometry L X J hn hx
  let _ : IsProper X'.hom := hp'
  let _ : Smooth X'.hom := hsm'
  let _ : GeometricallyConnected X'.hom := hgc'
  let e := (CommGrp.forget _).mapIso m.symm
  letI : IsProper (RelativeGroupLaw.genericFibreStr F fR) :=
    GroupSchemes.property_of_overIso (@IsProper) e
      (inferInstanceAs (IsProper (pullback.snd X'.hom d)))
  letI : Smooth (RelativeGroupLaw.genericFibreStr F fR) :=
    GroupSchemes.property_of_overIso (@Smooth) e
      (inferInstanceAs (Smooth (pullback.snd X'.hom d)))
  letI : GeometricallyConnected (RelativeGroupLaw.genericFibreStr F fR) :=
    GroupSchemes.property_of_overIso (@GeometricallyConnected) e
      (inferInstanceAs (GeometricallyConnected (pullback.snd X'.hom d)))
  obtain ⟨hLevel, b, hDet⟩ := frozenLevelFive_marked_badFrobenius_inputs
    g hg X J hn hx hs hRank L v hv h3 h5 V.v w LBR hcR m
  letI : IsProper (RelativeGroupLaw.genericFibreStr V.F fR) :=
    inferInstanceAs (IsProper (RelativeGroupLaw.genericFibreStr F fR))
  letI : Smooth (RelativeGroupLaw.genericFibreStr V.F fR) :=
    inferInstanceAs (Smooth (RelativeGroupLaw.genericFibreStr F fR))
  letI : GeometricallyConnected (RelativeGroupLaw.genericFibreStr V.F fR) :=
    inferInstanceAs (GeometricallyConnected (RelativeGroupLaw.genericFibreStr F fR))
  have hpr : IsProper (RelativeGroupLaw.genericFibreStr F fR) :=
    inferInstanceAs (IsProper (RelativeGroupLaw.genericFibreStr F fR))
  have hsm : Smooth (RelativeGroupLaw.genericFibreStr F fR) :=
    inferInstanceAs (Smooth (RelativeGroupLaw.genericFibreStr F fR))
  have hgc : GeometricallyConnected (RelativeGroupLaw.genericFibreStr F fR) :=
    inferInstanceAs (GeometricallyConnected (RelativeGroupLaw.genericFibreStr F fR))
  exact @hasNativePowerObstruction_of_henselian_level_five F Ω _ _
    (inferInstanceAs (Field F)) (inferInstanceAs (CharZero F)) (inferInstanceAs (Field Ω))
    (inferInstanceAs (Algebra F Ω)) (inferInstanceAs (IsGalois F Ω)) (inferInstanceAs (IsAlgClosed Ω))
    _ _ V.v w hExt
    (inferInstanceAs (IsDiscreteValuationRing R)) (inferInstanceAs (HenselianRing R (maximalIdeal R)))
    (inferInstanceAs (Fintype (ResidueField R))) p hp23 (inferInstanceAs (CharP (ResidueField R) p))
    Y fR hNR.smooth hNR.separated hNR.quasiCompact hpr hsm hgc
    LBR hcR hNR.neronMapping g (inferInstanceAs (Fact (Nat.Prime 5))) hLevel b hDet

set_option maxHeartbeats 450000 in
set_option maxRecDepth 768 in
theorem engineA : MerelMaximalWeilProof.EngineA :=
  engineA_of_markedValuedLevelPowerObstruction markedValuedLevelPowerObstruction_for_frozen

end
end DotTwoMerel.EngineAFinalDraft

end Src_DotTwoEngineAFinalDraft
