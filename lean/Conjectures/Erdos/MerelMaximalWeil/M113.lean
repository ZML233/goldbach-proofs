import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M087
import Conjectures.Erdos.MerelMaximalWeil.M089
import Conjectures.Erdos.MerelMaximalWeil.M109
import Conjectures.Erdos.MerelMaximalWeil.M111
import Conjectures.Erdos.MerelMaximalWeil.M112

section Src_DotTwoFrozenLevelFiveMarkedFixedDraft

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel.EngineAConditionalDraft

noncomputable section

private theorem frozenLevelSpec_algebraMap_comp
    {K L F : Type} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower K L F] :
    Spec.algebraMap L F ≫ Spec.algebraMap K L = Spec.algebraMap K F := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h : K →+* F => Spec.map (CommRingCat.ofHom h))
    (IsScalarTower.algebraMap_eq K L F).symm

theorem frozenLevelFive_fixed_on_marked_level_model
    {K R F Ω : Type} [Field K] [CharZero K] [CommRing R] [Field F] [Algebra R F]
    [Field Ω] [IsAlgClosed Ω]
    {X : Over (Spec (CommRingCat.of K))} [IsProper X.hom] [Smooth X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (B : IntermediateField K (AlgebraicClosure K))
    [Algebra B F] [Algebra K F] [IsScalarTower K B F]
    [Algebra F Ω] [Algebra K Ω] [Algebra B Ω]
    [IsScalarTower K B Ω] [IsScalarTower B F Ω] [IsScalarTower K F Ω]
    (v : geomBase K ⟶ numberLevel B)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap B (AlgebraicClosure K))))
    (h5 : LevelFixed J v 5)
    {Y : Scheme} {f : Y ⟶ Spec (CommRingCat.of R)}
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
    (mark : (Over.pullback (specGenericFibreInclusion R F)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
      (Over.pullback (Spec.algebraMap B F)).mapCommGrp.obj (levelNativeGroup (numberLevel B) J hn))
    (g : Ω ≃ₐ[F] Ω)
    (x : (LB.genericFibre F).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R F) hc) Ω)
    (hx : 5 • x = 0) : g • x = x := by
  let d := Spec.algebraMap B F
  let c := (numberLevel B).hom
  let Q := nativeOfNaturalPointGroups X J hn
  let eA := ((Over.pullback d).mapCommGrp.mapIso
      (LevelPullbackSwapDraft.levelNativeSwap (numberLevel B) J hn)) ≪≫
    ((GroupSchemes.baseChangeCompIso d c).app Q).symm
  have hcomp : d ≫ c = Spec.algebraMap K F := frozenLevelSpec_algebraMap_comp
  let eB : (Over.pullback (d ≫ c)).mapCommGrp.obj Q ≅
      (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj Q :=
    eqToIso (congrArg (fun a => (Over.pullback a).mapCommGrp.obj Q) hcomp)
  let n : ℕ+ := ⟨5, by decide⟩
  exact frozenLevel_markedNeron_torsion_fixed J hn B v hv n h5 LB hc
    (mark ≪≫ eA ≪≫ eB).symm g x hx

end

end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoFrozenLevelFiveMarkedFixedDraft

section Src_DotTwoGenericTorsionCardPowDraft

open CategoryTheory AlgebraicGeometry

namespace DotTwoMerel
open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring
universe u

theorem generic_geometric_torsion_card_pow
    {K Ω : Type u} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (l : ℕ) [Fact l.Prime] (hl : IsUnit (l : K)) :
    ∃ r : ℕ, ∀ n : ℕ,
      Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc Ω) ((l ^ n : ℕ) : ℤ)) = (l ^ n)^r := by
  let M := L.AlgPoints hc Ω
  let m : ℕ+ := ⟨l, (Fact.out : l.Prime).pos⟩
  have hm : IsUnit ((m : ℕ) : K) := hl
  letI : Finite (ProCGroups.torsionLevel M m) := L.finite_torsionLevel_of_isUnit hc Ω m hm
  let e : (Submodule.torsionBy ℤ M ((l ^ 1 : ℕ) : ℤ)) ≃ ProCGroups.torsionLevel M m :=
    { toFun := fun x => ⟨x.val, by
        change l • x.val = 0
        simpa only [pow_one, natCast_zsmul] using (Submodule.mem_torsionBy_iff _ _).mp x.property⟩
      invFun := fun x => ⟨x.val, (Submodule.mem_torsionBy_iff _ _).mpr (by
        have hx : l • x.val = 0 := x.property
        simpa only [pow_one, natCast_zsmul] using hx)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Finite (Submodule.torsionBy ℤ M ((l ^ 1 : ℕ) : ℤ)) := Finite.of_injective e e.injective
  exact exists_torsion_card_pow_of_prime_surjective l (generic_prime_nsmul_surjective L hc l hl)

theorem henselian_nativeTate_unipotent_of_prime_level_no_rank
    {K Ω : Type u} {Γ Θ : Type*} [Field K] [CharZero K] [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (z : Valuation Ω Θ) [v.HasExtension z]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)]
    (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP (ResidueField v.valuationSubring) p]
    (hl3 : 3 ≤ l) (hlp : l ≠ p)
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f] [GeometricallyConnected f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (h1 : ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v z s = 1 →
      ∀ y : L.AlgPoints hc Ω, l • y = 0 → s • y = y) :
    ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v z s = 1 →
      IsNilpotent (nativeTateAction l (Ω ≃ₐ[K] Ω) (L.AlgPoints hc Ω) s - 1) := by
  have hl0 : IsUnit (l : K) := isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  obtain ⟨r, hr⟩ := generic_geometric_torsion_card_pow (Ω := Ω) L hc l hl0
  exact henselian_nativeTate_unipotent_of_prime_level v z p l hl3 hlp L hc r hr h1

end DotTwoMerel

end Src_DotTwoGenericTorsionCardPowDraft

section Src_DotTwoHenselianMatchedInertiaFrobeniusDraft

open AlgebraicGeometry CategoryTheory IsLocalRing
open GoodReductionJacobian
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

universe u

noncomputable section


set_option maxHeartbeats 180000 in
private theorem mul_eq_pow_mul_of_monoidHom_conj_eq
    {G S : Type*} [Group G] [Monoid S] (ρ : G →* S) (F s : G) (q : ℕ)
    (hc : ρ (F * s * F⁻¹) = (ρ s) ^ q) :
    ρ F * ρ s = (ρ s) ^ q * ρ F := by
  have hg : (F * s * F⁻¹) * F = F * s := by
    rw [mul_assoc (F * s), inv_mul_cancel, mul_one]
  calc
    ρ F * ρ s = ρ (F * s) := (map_mul ρ F s).symm
    _ = ρ ((F * s * F⁻¹) * F) := congrArg ρ hg.symm
    _ = ρ (F * s * F⁻¹) * ρ F := map_mul ρ _ _
    _ = _ := congrArg (fun t => t * ρ F) hc

set_option maxHeartbeats 180000 in
theorem exists_henselianMatchedInertiaFrobenius
    {K Ω : Type u} {Γ Θ : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)]
    (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [CharP (ResidueField v.valuationSubring) p]
    (hℓp : ℓ ≠ p)
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (h1 : ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v w s = 1 →
      ∀ y : L.AlgPoints hc Ω, ℓ • y = 0 → s • y = y) :
    let M := L.AlgPoints hc Ω
    let ρ := nativeTateAction ℓ (Ω ≃ₐ[K] Ω) M
    let q := Nat.card (ResidueField v.valuationSubring)
    let P := fun s : Ω ≃ₐ[K] Ω => henselianResidueAction v w s = 1
    ∃ s F : Ω ≃ₐ[K] Ω,
      P s ∧
      (∀ a : ResidueField w.valuationSubring, henselianResidueAction v w F a = a ^ q) ∧
      (∀ x : TateModule ℓ M, x ∈ (ρ s - 1).ker ↔ ∀ g, P g → ρ g x = x) ∧
      ρ (F * s * F⁻¹) = (ρ s) ^ q ∧
      (ρ F).baseChange ℚ_[ℓ] * (ρ s).baseChange ℚ_[ℓ] =
        ((ρ s).baseChange ℚ_[ℓ]) ^ q * (ρ F).baseChange ℚ_[ℓ] ∧
      nativeRationalTateFixed (A := M) ℓ P = ((ρ s - 1).baseChange ℚ_[ℓ]).ker := by
  intro M ρ q P
  obtain ⟨s, hsI, hs⟩ := exists_henselian_inertia_nativeTate_ker_eq_common_fixed
    v w p ℓ hℓp L hc h1
  obtain ⟨F, hF⟩ := henselianResidueAction_exists_frobenius v w
  have hFq : ∀ a : ResidueField w.valuationSubring,
      henselianResidueAction v w F a = a ^ q := by
    simpa only [q, Nat.card_eq_fintype_card] using hF
  have hcI : ρ (F * s * F⁻¹) = (ρ s) ^ q :=
    nativeTateAction_conj_eq_pow ℓ F s q
      (absolute_frobenius_conj_eq_pow_on_primePowerTorsion v w p q ℓ (Fact.out : ℓ.Prime)
        hℓp L hc h1 F s hFq hsI)
  have hmul := mul_eq_pow_mul_of_monoidHom_conj_eq ρ F s q hcI
  have hmulQ : (ρ F).baseChange ℚ_[ℓ] * (ρ s).baseChange ℚ_[ℓ] =
      ((ρ s).baseChange ℚ_[ℓ]) ^ q * (ρ F).baseChange ℚ_[ℓ] := by
    let Φ := Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ M)
    have h := congrArg Φ hmul
    rw [map_mul, map_mul, map_pow] at h
    exact h
  refine ⟨s, F, hsI, hFq, hs, hcI, hmulQ, ?_⟩
  apply nativeRationalTateFixed_eq_generatorKernel ℓ P s hsI
  intro x hx
  apply (hs x).mp
  apply LinearMap.mem_ker.mpr
  change ρ s x - x = 0
  exact sub_eq_zero.mpr hx

end

end DotTwoMerel

end Src_DotTwoHenselianMatchedInertiaFrobeniusDraft

section Src_DotTwoMarkedEngineAPowerObstructionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open scoped NumberField BigOperators TensorProduct

namespace DotTwoMerel.MarkedEngineAPowerObstructionDraft
noncomputable section

open EngineAConditionalDraft EngineAProperIdentityReceiverDraft
open EngineAValuedProperIdentityReceiverDraft MarkedFiniteIdentityChevalleyDraft

open MarkedChevalleyActionDraft MarkedProperPowerImageDraft NativePowerBaseChangeDraft
open ActualAffineCoordinatesDraft (exists_actual_affine_coordinates)

def HasNativePowerObstruction
    {R : Type} [CommRing R] [IsLocalRing R]
    (N : CommGrp (Over (Spec (CommRingCat.of R)))) (p g : ℕ) : Prop :=
  let k := IsLocalRing.ResidueField R
  let G₀ := (Over.pullback (residueMap R)).mapCommGrp.obj N
  ∀ (H : CG k) (i₀ : H ⟶ G₀),
    IsOpenImmersion i₀.hom.hom.hom.left →
    IsClosedImmersion i₀.hom.hom.hom.left →
    GeometricallyConnected H.X.hom →
    Set.range i₀.hom.hom.hom.left = connectedComponent (groupIdentityPoint G₀) →
    ∀ (m : ℕ) (P : CG k) (a : H ⟶ P) (j : P ⟶ H),
      a ≫ j = nativePower H (p ^ m) →
      IsClosedImmersion j.hom.hom.hom.left →
      IsProper P.X.hom → Smooth P.X.hom → GeometricallyConnected P.X.hom →
      topologicalKrullDim P.X.left < (g : WithBot ℕ∞) → False

theorem hasProperNativeResidueIdentity_of_frozen_power_obstruction
    {K : Type} [Field K] [NumberField K] (g : ℕ) (hg : 1 ≤ g)
    (X : Over (Spec (CommRingCat.of K)))
    (J : ∀ T : Over (Spec (CommRingCat.of K)), AddCommGroup (T ⟶ X))
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (hx : topologicalKrullDim X.left = g) (hs : ¬ FrozenHasSubgroup X J g)
    (hRank : FrozenEndRank X J g) (hn : PointAdditionNatural X J)
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (v : geomBase K ⟶ numberLevel L)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))))
    (h3 : LevelFixed J v 3)
    {R F : Type} [CommRing R] [IsLocalRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    (e : L →+* F) {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)}
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative) (hN : NeronModelPropertyBundle R F f)
    (mark : (Over.pullback (specGenericFibreInclusion R F)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapCommGrp.obj
        (levelNativeGroup (numberLevel L) J hn))
    (obstruction : HasNativePowerObstruction (RelativeNativeMarkDraft.nativeOfLaw LB hc) p g) :
    HasProperNativeResidueIdentity (RelativeNativeMarkDraft.nativeOfLaw LB hc) := by
  classical
  let B := numberLevel L
  let c := B.hom
  let d := Spec.map (CommRingCat.ofHom e)
  let b := d ≫ c
  let j := specGenericFibreInclusion R F
  let res := residueMap R
  let q := geometricResidueMap R
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  let AQ := nativeOfNaturalPointGroups X J hn
  let AL := levelNativeGroup B J hn
  let AF := (Over.pullback d).mapCommGrp.obj AL
  let eA : AF ≅ (Over.pullback b).mapCommGrp.obj AQ :=
    ((Over.pullback d).mapCommGrp.mapIso (LevelPullbackSwapDraft.levelNativeSwap B J hn)) ≪≫
      ((GroupSchemes.baseChangeCompIso d c).app AQ).symm
  let eTot : (Over.pullback j).mapCommGrp.obj N ≅ (Over.pullback b).mapCommGrp.obj AQ :=
    mark ≪≫ eA
  let eCar : pullback f j ≅ pullback X.hom b :=
    (Over.forget _).mapIso ((CommGrp.forget _).mapIso eTot)
  letI : Smooth f := hN.smooth
  letI : IsSeparated f := hN.separated
  letI : QuasiCompact f := hN.quasiCompact
  letI : Smooth N.X.hom := hN.smooth
  have mp := RelativeNativeMarkDraft.nativeMarkedGenericRestriction_bijective N AF mark hN.neronMapping
  let G₀ := (Over.pullback res).mapCommGrp.obj N
  let Gbar := geometricSpecial N
  let SEnd := ↥(naturalAdditiveEndSubring (B := B) J hn)
  let a0 : SEnd → End G₀ := levelModelSpecialEnd B J hn j d res N mark mp
  let ma := (Over.pullback q).mapCommGrp.mapEnd (X := G₀)
  let a : SEnd → End Gbar := fun z => ma (a0 z)
  have ha1 : a 1 = 1 := by
    change ma (a0 1) = 1
    rw [show a0 1 = 1 from levelModelSpecialEnd_one B J hn j d res N mark mp, map_one]
  have ham (x y : SEnd) : a (x * y) = a x * a y := by
    change ma (a0 (x * y)) = ma (a0 x) * ma (a0 y)
    rw [show a0 (x * y) = a0 x * a0 y from levelModelSpecialEnd_mul B J hn j d res N mark mp x y,
      map_mul]
  have haa (x y : SEnd) : a (x + y) = nativeGroupEndProduct (a x) (a y) := by
    change ma (a0 (x + y)) = nativeGroupEndProduct (ma (a0 x)) (ma (a0 y))
    rw [show a0 (x + y) = nativeGroupEndProduct (a0 x) (a0 y) from
      levelModelSpecialEnd_add B J hn j d res N mark mp x y]
    exact mapCommGrp_end_product (Over.pullback q) _ _
  let κ := (geomBase K).hom
  letI : IsIntegralHom κ := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    rw [IsIntegralHom.SpecMap_iff]
    intro x
    exact Algebra.IsIntegral.isIntegral (R := K) x
  have hRank' : ∀ n : ℕ, (∃ A : Fin n → NaturalAdditivePointFamily (Over.mk κ) X J,
      ∀ z : Fin n → ℤ, (∀ T : Over (Spec (CommRingCat.of K)),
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
  let k := IsLocalRing.ResidueField R
  let kbar := AlgebraicClosure k
  let _ : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  obtain ⟨H₀, i₀, ho₀, hc₀, hs₀, hsep₀, hqc₀, hgc₀, hr₀, ho, _, hrange, hDim, hAlt⟩ :=
    exists_finite_marked_identity_with_geometric_chevalley LB hc (overRelativeGroupLaw X J hn)
      j b eCar g hx
  refine ⟨H₀, i₀, ho₀, hr₀, ?_⟩
  rcases hAlt with hp₀ | hE
  · exact hp₀
  · exfalso
    obtain ⟨E⟩ := hE
    let _ : Smooth H₀.X.hom := hs₀
    let _ : IsSeparated H₀.X.hom := hsep₀
    let _ : QuasiCompact H₀.X.hom := hqc₀
    let _ : GeometricallyConnected H₀.X.hom := hgc₀
    let i : geometricNative (K := kbar) H₀ ⟶ Gbar := (Over.pullback q).mapCommGrp.map i₀
    let _ : IsOpenImmersion i.hom.hom.hom.left := ho
    obtain ⟨C⟩ := exists_actual_affine_coordinates E.affine E.affine_isAffine
    obtain ⟨m, P, u, vP, hvu, hv, hpP, hsP, hgcP, hsmall⟩ :=
      strictProperPowerImage_of_marked_affine_rank H₀ E C i hrange a p
        ha1 ham haa eD (by omega) hS hDim
    exact obstruction H₀ i₀ ho₀ hc₀ hgc₀ hr₀ m P u vP hvu hv hpP hsP hgcP hsmall

def MarkedValuedLevelPowerObstruction : Prop :=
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
        HasNativePowerObstruction (RelativeNativeMarkDraft.nativeOfLaw LB hc) p g

theorem engineA_of_markedValuedLevelPowerObstruction (h : MarkedValuedLevelPowerObstruction) :
    MerelMaximalWeilProof.EngineA := by
  apply engineA_of_markedValuedLevelProperIdentityForFrozen
  intro K kField kNumber g hg X J hpX hsX hcX hx hs hRank hn L hL v hv h3 h5
    p hp23 P hP hpP V C Y f LB hc hN mark
  let _ : IsProper X.hom := hpX
  let _ : Smooth X.hom := hsX
  let _ : GeometricallyConnected X.hom := hcX
  have hp : p.Prime := by
    rcases hp23 with h₂ | h₃
    · simpa only [h₂] using Nat.prime_two
    · simpa only [h₃] using Nat.prime_three
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NumberField L := NumberField.of_module_finite K L
  let _ := C.rRing
  let _ := C.rDomain
  let _ := C.rDVR
  let _ := C.fField
  let _ := C.fAlgebra
  let _ := C.fFrac
  let _ := C.resChar
  exact hasProperNativeResidueIdentity_of_frozen_power_obstruction g hg X J hx hs hRank hn
    L v hv h3 p C.embed LB hc hN mark
    (h K g hg X J hpX hsX hcX hx hs hRank hn L v hv h3 h5
      p hp23 P hpP V Y f LB hc hN mark)

end
end DotTwoMerel.MarkedEngineAPowerObstructionDraft

end Src_DotTwoMarkedEngineAPowerObstructionDraft

section Src_DotTwoNativeNeronRationalInertiaSpecializationDraft

open AlgebraicGeometry CategoryTheory IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped TensorProduct

namespace DotTwoMerel

universe u

noncomputable section

section SameModel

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

theorem exists_nativeNeronRationalInertiaFixedFrobeniusEquiv
    (s F : Ω ≃ₐ[K] Ω) (hsI : henselianResidueAction v w s = 1)
    (hs : ∀ x : TateModule ℓ (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω), x ∈ ((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) s - 1).ker ↔
      ∀ g : Ω ≃ₐ[K] Ω, henselianResidueAction v w g = 1 → (nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) g x = x) :
    let U := (nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) s - 1
    let UQ := U.baseChange ℚ_[ℓ]
    let A := ((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) F).baseChange ℚ_[ℓ]
    let C := (TateModule.map ℓ (henselianResidueTestAction v w L hc F)).baseChange ℚ_[ℓ]
    (∀ y : ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω), y ∈ UQ.ker ↔
      ∀ g : Ω ≃ₐ[K] Ω, henselianResidueAction v w g = 1 → ((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) g).baseChange ℚ_[ℓ] y = y) ∧
    ∃ (hF : UQ.ker ≤ UQ.ker.comap A)
      (e : ↥UQ.ker ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (RelativeTestPoints L hc (Spec.map (CommRingCat.ofHom (residue w.valuationSubring)) ≫ Spec.algebraMap v.valuationSubring w.valuationSubring))),
        e.toLinearMap.comp (A.restrict hF) = C.comp e.toLinearMap := by
  intro U UQ A C
  haveI : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := fractionField_flat_for_tateKernel
  obtain ⟨ha, e, he⟩ := exists_nativeNeronInertiaKernelTateSpecialization v w L hc hN ℓ hℓ s F hs
  constructor
  · intro y
    have hcommon (x : TateModule ℓ (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) (hx : (nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) s x = x) (g : Ω ≃ₐ[K] Ω)
        (hg : henselianResidueAction v w g = 1) : (nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) g x = x := by
      apply (hs x).mp _ g hg
      apply LinearMap.mem_ker.mpr
      exact sub_eq_zero.mpr hx
    have h := baseChange_fixed_eq_common_fixed_of_fractionRing
      (R := ℤ_[ℓ]) (F := ℚ_[ℓ]) (fun g => (nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) g)
      (fun g => henselianResidueAction v w g = 1) s hsI hcommon y
    change y ∈ (((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) s - 1).baseChange ℚ_[ℓ]).ker ↔ _
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_one, LinearMap.mem_ker]
    change (((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) s).baseChange ℚ_[ℓ] y - y = 0) ↔ _
    exact sub_eq_zero.trans h
  · obtain ⟨eF, heF⟩ := exists_rationalKernelIntertwiner ℚ_[ℓ] U ((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) F)
      (TateModule.map ℓ (henselianResidueTestAction v w L hc F)) ha e he
    exact ⟨flatBaseChangeKer_stable ℚ_[ℓ] U ((nativeTateAction ℓ (Ω ≃ₐ[K] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) F) ha, eF, heF⟩

end SameModel
end
end DotTwoMerel

end Src_DotTwoNativeNeronRationalInertiaSpecializationDraft

section Src_DotTwoWholeMarkedTateFrobeniusDraft

open AlgebraicGeometry CategoryTheory IsLocalRing GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.WholeMarkedTateFrobeniusDraft

noncomputable section

universe u

theorem exists_whole_markedTate_specialization_intertwines
    {K Ω : Type} {Γ Θ : Type u} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    {Y : Scheme} {f : Y ⟶ Spec (CommRingCat.of v.valuationSubring)}
    [Smooth f] [IsSeparated f] [IsProper (RelativeGroupLaw.genericFibreStr K f)]
    (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)
    (hN : NeronUniqueExtension v.valuationSubring K f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : v.valuationSubring)) (F : Ω ≃ₐ[K] Ω) :
    let R := v.valuationSubring
    let B := RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L)
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R K) hc) Ω
    let _ : AddCommGroup B := RelativeGroupLaw.AlgPoints.instAddCommGroup
    let _ : DistribMulAction (Ω ≃ₐ[K] Ω) B := RelativeGroupLaw.AlgPoints.instDistribMulAction
    let r := Spec.map (CommRingCat.ofHom (residue R))
    let G := (Over.pullback r).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw L hc)
    let t := finiteFieldTestObj (ResidueField R) (ResidueField w.valuationSubring)
    let _ : AddCommGroup (Additive (t ⟶ G.X)) := finiteFieldPointGroups G t
    let ρ := nativeTateAction ℓ (Ω ≃ₐ[K] Ω) B
    let σ := (henselianResidueAction v w F).toAlgHom
    (∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v w s = 1 →
      ∀ x : TateModule ℓ B, ρ s x = x) →
    ∃ e : TateModule ℓ B ≃ₗ[ℤ_[ℓ]] TateModule ℓ (Additive (t ⟶ G.X)),
      e.toLinearMap.comp (ρ F) =
        (TateModule.map ℓ (finiteFieldCoeffPointAction (k := ResidueField R)
          (L := ResidueField w.valuationSubring) G σ)).comp e.toLinearMap := by
  intro R B hB hAction r G t hG ρ σ hI
  let _ : AddCommGroup B := hB
  let _ : DistribMulAction (Ω ≃ₐ[K] Ω) B := hAction
  let _ : AddCommGroup (Additive (t ⟶ G.X)) := hG
  let T := TateModule ℓ B
  let U : T →ₗ[ℤ_[ℓ]] T := ρ 1 - 1
  have hU : U = 0 := by
    change ρ 1 - 1 = 0
    rw [map_one, sub_self]
  have hx (x : T) : x ∈ U.ker := by
    rw [LinearMap.mem_ker, hU]
    rfl
  have hcommon (x : T) : x ∈ U.ker ↔
      ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v w s = 1 → ρ s x = x :=
    ⟨fun _ s hs => hI s hs x, fun _ => hx x⟩
  obtain ⟨hF, e, he⟩ := exists_nativeNeronInertiaKernelTateSpecialization
    v w L hc hN ℓ hℓ 1 F hcommon
  obtain ⟨p, hp⟩ := exists_henselianRelativeLawFiniteResidueRetag v w L hc F
  let a := henselianResidueTestAction v w L hc F
  let b := finiteFieldCoeffPointAction (k := ResidueField R)
    (L := ResidueField w.valuationSubring) G σ
  have hq := tateCongr_comp_map_of_square ℓ p a b hp
  exact exists_wholeIntertwiner_of_zero_kernel U (ρ F) hU hF (TateModule.map ℓ a) e he
    (TateModule.map ℓ b) (TateModule.congr ℓ p) hq

end

end DotTwoMerel.WholeMarkedTateFrobeniusDraft

end Src_DotTwoWholeMarkedTateFrobeniusDraft

section Src_DotTwoWholeMarkedTateSpecializationDraft

open AlgebraicGeometry CategoryTheory IsLocalRing GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.WholeMarkedTateSpecializationDraft
noncomputable section
universe u

theorem exists_whole_markedTate_specialization_of_inertia_trivial
    {K Ω : Type} {Γ Θ : Type u} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    {Y : Scheme} {f : Y ⟶ Spec (CommRingCat.of v.valuationSubring)}
    [Smooth f] [IsSeparated f] [IsProper (RelativeGroupLaw.genericFibreStr K f)]
    (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)
    (hN : NeronUniqueExtension v.valuationSubring K f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : v.valuationSubring)) :
    let R := v.valuationSubring
    let B := RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L)
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R K) hc) Ω
    let r := Spec.map (CommRingCat.ofHom (residue R))
    let N := RelativeNativeMarkDraft.nativeOfLaw L hc
    let G := (Over.pullback r).mapCommGrp.obj N
    let t := finiteFieldTestObj (ResidueField R) (ResidueField w.valuationSubring)
    (∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v w s = 1 →
      ∀ x : TateModule ℓ B, nativeTateAction ℓ (Ω ≃ₐ[K] Ω) B s x = x) →
    Nonempty (TateModule ℓ B ≃ₗ[ℤ_[ℓ]] TateModule ℓ (Additive (t ⟶ G.X))) := by
  intro R B r N G t hI
  let T := TateModule ℓ B
  let ρ := nativeTateAction ℓ (Ω ≃ₐ[K] Ω) B
  let U : T →ₗ[ℤ_[ℓ]] T := ρ 1 - 1
  have hU : U = 0 := by
    change ρ 1 - 1 = 0
    rw [map_one, sub_self]
  have hx (x : T) : x ∈ U.ker := by
    rw [LinearMap.mem_ker, hU]
    rfl
  have hcommon (x : T) : x ∈ U.ker ↔
      ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v w s = 1 → ρ s x = x :=
    ⟨fun _ s hs => hI s hs x, fun _ => hx x⟩
  obtain ⟨_, e, _⟩ := exists_nativeNeronInertiaKernelTateSpecialization
    v w L hc hN ℓ hℓ 1 1 hcommon
  let c : T →ₗ[ℤ_[ℓ]] ↥U.ker := LinearMap.id.codRestrict U.ker hx
  have hc' : Function.Bijective c := by
    constructor
    · intro x y hxy
      exact congrArg (fun z : ↥U.ker => (z : T)) hxy
    · intro x
      exact ⟨x.1, Subtype.ext rfl⟩
  let eTop := LinearEquiv.ofBijective c hc'
  obtain ⟨er, _⟩ := exists_henselianRelativeLawFiniteResidueRetag v w L hc 1
  exact ⟨eTop.trans (e.trans (TateModule.congr ℓ er))⟩

end
end DotTwoMerel.WholeMarkedTateSpecializationDraft

end Src_DotTwoWholeMarkedTateSpecializationDraft
