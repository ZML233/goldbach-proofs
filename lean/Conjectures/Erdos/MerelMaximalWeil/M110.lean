import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M087
import Conjectures.Erdos.MerelMaximalWeil.M089
import Conjectures.Erdos.MerelMaximalWeil.M092
import Conjectures.Erdos.MerelMaximalWeil.M093
import Conjectures.Erdos.MerelMaximalWeil.M099
import Conjectures.Erdos.MerelMaximalWeil.M103
import Conjectures.Erdos.MerelMaximalWeil.M104
import Conjectures.Erdos.MerelMaximalWeil.M108
import Conjectures.Erdos.MerelMaximalWeil.M109

section Src_DotTwoActualFiniteInertiaRestrictionDraft

namespace DotTwoMerel
open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring

theorem absolute_commutator_frob_pow_mem_finiteFixingSubgroup
    {K Ω Γ Θ : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (z : Valuation Ω Θ) [v.HasExtension z]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (p q : ℕ) [Fact p.Prime] [CharP (ResidueField v.valuationSubring) p]
    (F σ : Ω ≃ₐ[K] Ω)
    (hF : ∀ a : ResidueField z.valuationSubring, henselianResidueAction v z F a = a ^ q)
    (hσ : henselianResidueAction v z σ = 1)
    (E : FiniteGaloisIntermediateField K Ω) :
    ∃ a : ℕ, (((F * σ * F⁻¹) * (σ ^ q)⁻¹) ^ (p ^ a)) ∈ E.fixingSubgroup := by
  let w : Valuation E Θ := z.comap (algebraMap E Ω)
  letI : w.HasExtension z := ⟨fun _ _ => Iff.rfl⟩
  letI : v.HasExtension w := by
    constructor
    change v.IsEquiv ((z.comap (algebraMap E Ω)).comap (algebraMap K E))
    rw [← Valuation.comap_comp, ← IsScalarTower.algebraMap_eq K E Ω]
    exact Valuation.HasExtension.val_isEquiv_comap
  let W := w.valuationSubring
  letI : CharP (ResidueField W) p := charP_of_injective_algebraMap
    (algebraMap (ResidueField v.valuationSubring) (ResidueField W)).injective p
  letI : CharZero E := charZero_of_injective_ringHom (algebraMap K E).injective
  have hW : W ≠ ⊤ := by
    intro htop
    have hinv : ((p : E)⁻¹) ∈ W := by
      rw [htop]
      exact ValuationSubring.mem_top _
    let b : W := ⟨(p : E)⁻¹, hinv⟩
    have hb : (p : W) * b = 1 := by
      apply Subtype.ext
      change (p : E) * (p : E)⁻¹ = 1
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ((Fact.out : p.Prime).ne_zero))
    have hh : (0 : ResidueField W) = 1 := by
      simpa only [map_mul, map_one, map_natCast, CharP.cast_eq_zero, zero_mul] using
        congrArg (residue W) hb
    exact zero_ne_one hh
  letI : IsDiscreteValuationRing W :=
    ValuationSubring.isDiscreteValuationRing_of_algebraMap_mem_of_finite
      (A := v.valuationSubring) (K := K) W (by
        intro a
        change w (algebraMap K E (a : K)) ≤ 1
        exact (Valuation.HasExtension.val_map_le_one_iff v w (a : K)).mpr a.property) hW
  let D := decompositionGroup K W
  let g : D := henselianGalToDecomposition v w (F.restrictNormal E)
  let s₀ : D := henselianGalToDecomposition v w (σ.restrictNormal E)
  have hs : s₀ ∈ inertiaGroup K W := by
    have h : σ.restrictNormal E ∈ (henselianResidueAction v w).ker :=
      MonoidHom.mem_ker.mpr (henselianResidueAction_restrictNormal_eq_one v w z σ hσ)
    rw [henselianResidueAction_ker v w] at h
    exact h
  have hSI : s₀ ∈ (maximalIdeal W).inertia D := by
    change s₀ ∈ (maximalIdeal W).toAddSubgroup.inertia (decompositionGroup K W)
    rw [TameAbhyankar.SGA1.TameInertiaCyclicCore.valuationSubring_maximalIdeal_inertia_eq K W]
    exact hs
  let s : (maximalIdeal W).inertia D := ⟨s₀, hSI⟩
  have hg (y : ResidueField W) : g • y = y ^ q :=
    henselianResidueAction_restrictNormal_pow v w z F q hF y
  obtain ⟨a, ha⟩ := finite_inertial_conj_div_pow_has_p_power (K := K) W p q g s hg
  have ha' := congrArg (fun d : D => (d : E ≃ₐ[K] E)) ha
  refine ⟨a, (FiniteGaloisIntermediateField.mem_fixingSubgroup_iff _ E).mpr ?_⟩
  change (AlgEquiv.restrictNormalHom E) (((F * σ * F⁻¹) * (σ ^ q)⁻¹) ^ (p ^ a)) = 1
  simp only [map_pow, map_mul, map_inv]
  exact ha'

end DotTwoMerel

end Src_DotTwoActualFiniteInertiaRestrictionDraft

section Src_DotTwoFrozenLevelDimensionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel
noncomputable section
open EngineAConditionalDraft

theorem frozen_level_geometry
    {K : Type} [Field K] (L : IntermediateField K (AlgebraicClosure K))
    (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    {g : ℕ} (hx : topologicalKrullDim X.left = g) :
    let X' := MerelTower.Relative.changeBase (numberLevel L) X
    IsProper X'.hom ∧ Smooth X'.hom ∧ GeometricallyConnected X'.hom ∧
      topologicalKrullDim X'.left = g := by
  intro X'
  let c := (numberLevel L).hom
  let e := LevelPullbackSwapDraft.swapOver (numberLevel L) X
  refine ⟨GroupSchemes.property_of_overIso (@IsProper) e.symm
      (inferInstanceAs (IsProper (pullback.snd X.hom c))),
    GroupSchemes.property_of_overIso (@Smooth) e.symm
      (inferInstanceAs (Smooth (pullback.snd X.hom c))),
    GroupSchemes.property_of_overIso (@GeometricallyConnected) e.symm
      (inferInstanceAs (GeometricallyConnected (pullback.snd X.hom c))), ?_⟩
  obtain ⟨d, hd⟩ := model_field_baseChange_dimensions (overRelativeGroupLaw X J hn)
  let idK : Spec (.of K) ⟶ Spec (.of K) := 𝟙 _
  let e₀ : pullback X.hom idK ≅ X.left := asIso (pullback.fst X.hom idK)
  have h0 : topologicalKrullDim ↥(pullback X.hom idK : Scheme) = g :=
    (IsHomeomorph.topologicalKrullDim_eq _ e₀.hom.homeomorph.isHomeomorph).trans hx
  have hL : topologicalKrullDim ↥(pullback X.hom c : Scheme) = g :=
    (hd L c).trans ((hd K idK).symm.trans h0)
  exact (IsHomeomorph.topologicalKrullDim_eq _
    ((Over.forget _).mapIso e).hom.homeomorph.isHomeomorph).trans hL

end
end DotTwoMerel

end Src_DotTwoFrozenLevelDimensionDraft

section Src_DotTwoFrozenLevelGeometricFixedDraft

open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
namespace DotTwoMerel.EngineAConditionalDraft
noncomputable section

theorem frozenLevel_geometric_torsion_fixed
    {K : Type} [Field K] {X : Over (Spec (CommRingCat.of K))}
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (B : IntermediateField K (AlgebraicClosure K))
    (v : geomBase K ⟶ numberLevel B)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap B (AlgebraicClosure K))))
    (n : ℕ) (hfixed : LevelFixed J v n)
    (g : AlgebraicClosure K ≃ₐ[B] AlgebraicClosure K)
    (x : ((overRelativeGroupLaw X J hn).baseChange (Spec.algebraMap K B)).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K B)
        (overRelativeGroupLaw_comm X J hn)) (AlgebraicClosure K))
    (hx : n • x = 0) : g • x = x := by
  let G := overRelativeGroupLaw X J hn
  let hc : G.IsCommutative := overRelativeGroupLaw_comm X J hn
  let e := furtherBaseChangeAlgPointsEquiv (F := B) (Ω := AlgebraicClosure K) G hc
  letI := J (geomBase K)
  let p : G.AlgPoints hc (AlgebraicClosure K) ≃+ (geomBase K ⟶ X) :=
    { (RelativeGroupLaw.AlgPoints.equivPoint (L := G) (hc := hc)
        (T := AlgebraicClosure K)).trans (overPointEquiv X (geomBase K)) with
      map_add' := fun _ _ => rfl }
  let φ := CommRingCat.ofHom g.toAlgHom.toRingHom
  let k := CommRingCat.ofHom (algebraMap B (AlgebraicClosure K))
  have hk : k ≫ φ = k := by
    change CommRingCat.ofHom (algebraMap B (AlgebraicClosure K)) ≫
      CommRingCat.ofHom g.toAlgHom.toRingHom = _
    rw [← CommRingCat.ofHom_comp]
    apply congrArg CommRingCat.ofHom
    apply RingHom.ext
    intro a
    exact g.commutes a
  have hw : Spec.map φ ≫ v.left = v.left := by
    rw [hv, ← Spec.map_comp, hk]
  let h : geomBase K ⟶ geomBase K := Over.homMk (Spec.map φ) (by
    rw [← Over.w v, ← Category.assoc, hw])
  have hh : h ≫ v = v := Over.OverMorphism.ext hw
  have hpx : n • p (e x) = 0 := by rw [← map_nsmul, ← map_nsmul, hx, map_zero, map_zero]
  have hp : p ((g.restrictScalars K) • e x) = h ≫ p (e x) := by
    apply Over.OverMorphism.ext
    change (RelativeGroupLaw.AlgPoints.toPoint ((g.restrictScalars K) • e x)).val =
      Spec.map φ ≫ (RelativeGroupLaw.AlgPoints.toPoint (e x)).val
    exact RelativeGroupLaw.AlgPoints.toPoint_smul_coe (g.restrictScalars K) (e x)
  apply e.injective
  apply p.injective
  change p (furtherBaseChangeAlgPointsEquiv (F := B) (Ω := AlgebraicClosure K) G hc (g • x)) = p (e x)
  rw [furtherBaseChangeAlgPointsEquiv_smul, hp]
  exact hfixed h hh (p (e x)) hpx
end
end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoFrozenLevelGeometricFixedDraft

section Src_DotTwoGenericEndActionSpecializationDraft

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel
noncomputable section
open EngineAConditionalDraft

theorem exists_geometric_special_action_of_marked_generic
    {K R F S : Type} [Field K] [CommRing R] [IsLocalRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra K F] [Ring S]
    (X : Over (Spec (.of K))) (J : ∀ T, AddCommGroup (T ⟶ X))
    (hn : PointAdditionNatural X J)
    (a : S → End (nativeOfNaturalPointGroups X J hn))
    (ha1 : a 1 = 1) (ham : ∀ x y, a (x * y) = a x * a y)
    (haa : ∀ x y, a (x + y) = nativeGroupEndProduct (a x) (a y))
    {Y : Scheme} {f : Y ⟶ Spec (.of R)}
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative) (hN : NeronModelPropertyBundle R F f)
    (mark : (Over.pullback (specGenericFibreInclusion R F)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc) ≅
      (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn)) :
    ∃ A : S → End (geometricSpecial (RelativeNativeMarkDraft.nativeOfLaw LB hc)),
      A 1 = 1 ∧ (∀ x y, A (x * y) = A x * A y) ∧
      ∀ x y, A (x + y) = nativeGroupEndProduct (A x) (A y) := by
  let j := specGenericFibreInclusion R F
  let b := Spec.algebraMap K F
  let r := residueMap R
  let q := geometricResidueMap R
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  let Aη := (Over.pullback b).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn)
  letI : Smooth N.X.hom := hN.smooth
  let mp := RelativeNativeMarkDraft.nativeMarkedGenericRestriction_bijective N Aη mark hN.neronMapping
  let e := neronModelNativeEndRestriction j N Aη mark mp
  let B := (Over.pullback b).mapCommGrp.mapEnd (X := nativeOfNaturalPointGroups X J hn)
  let aη : S → End Aη := fun x => B (a x)
  have h1 : aη 1 = 1 := by change B (a 1) = 1; rw [ha1, map_one]
  have hm (x y : S) : aη (x * y) = aη x * aη y := by
    change B (a (x * y)) = B (a x) * B (a y)
    rw [ham, map_mul]
  have ha (x y : S) : aη (x + y) = nativeGroupEndProduct (aη x) (aη y) := by
    change B (a (x + y)) = nativeGroupEndProduct (B (a x)) (B (a y))
    rw [haa]
    exact mapCommGrp_end_product (Over.pullback b) _ _
  let H := Over.pullback r
  let a0 := extendSpecializeGroupAction e H aη
  let Q := (Over.pullback q).mapCommGrp.mapEnd (X := H.mapCommGrp.obj N)
  let A : S → End (geometricSpecial N) := fun x => Q (a0 x)
  have he := neronModelNativeEndRestriction_symm_product j N Aη mark mp
  refine ⟨A, ?_, ?_, ?_⟩
  · change Q (a0 1) = 1
    rw [show a0 1 = 1 from extendSpecializeGroupAction_one e H aη h1, map_one]
  · intro x y
    change Q (a0 (x * y)) = Q (a0 x) * Q (a0 y)
    rw [show a0 (x * y) = a0 x * a0 y from extendSpecializeGroupAction_mul e H aη hm x y,
      map_mul]
  · intro x y
    change Q (a0 (x + y)) = nativeGroupEndProduct (Q (a0 x)) (Q (a0 y))
    rw [show a0 (x + y) = nativeGroupEndProduct (a0 x) (a0 y) from
      extendSpecializeGroupAction_add e he H aη ha x y]
    exact mapCommGrp_end_product (Over.pullback q) _ _

end
end DotTwoMerel

end Src_DotTwoGenericEndActionSpecializationDraft

section Src_DotTwoHenselianFiniteRatioReceiptDraft

open NumberField IsDedekindDomain IsLocalRing
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField
namespace DotTwoMerel
noncomputable section
theorem exists_arithFrobAt_killing_descended_ratio_of_henselianFrob
    {K F C Ω M : Type} [Field K] [NumberField K] [Field F] [Field C] [Field Ω]
    [Algebra K F] [Algebra K C] [Normal K C] [Algebra F Ω] [Algebra C Ω] [Algebra K Ω]
    [IsScalarTower K F Ω] [IsScalarTower K C Ω] [IsGalois F Ω]
    [AddCommGroup M] [DistribMulAction (C ≃ₐ[K] C) M]
    {Γ Θ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation F Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Fintype (ResidueField v.valuationSubring)]
    (P : HeightOneSpectrum (𝓞 K)) (iV : 𝓞 K →+* v.valuationSubring)
    (hi : ∀ z : 𝓞 K, algebraMap v.valuationSubring F (iV z) = algebraMap K F (z : K))
    (ek : ResidueField v.valuationSubring ≃+* ((𝓞 K) ⧸ P.asIdeal))
    (hk : ∀ z : 𝓞 K, ek (residue v.valuationSubring (iV z)) = Ideal.Quotient.mk P.asIdeal z)
    (ℓ r d n : ℕ) [Fact ℓ.Prime] [∀ m : ℕ, HasEnoughRootsOfUnity C (ℓ ^ m)]
    (hℓ : IsUnit (ℓ : v.valuationSubring))
    (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M))
    (E : FiniteGaloisIntermediateField K C) (δ : (E ≃ₐ[K] E) →* (ZMod (ℓ ^ n))ˣ)
    (hcomp : δ.comp (AlgEquiv.restrictNormalHom E : (C ≃ₐ[K] C) →* (E ≃ₐ[K] E)) =
      tateCyclotomicRatioMod (K := K) (Ω := C) b d n)
    (g : Ω ≃ₐ[F] Ω)
    (hg : ∀ a : ResidueField w.valuationSubring,
      henselianResidueAction v w g a = a ^ Fintype.card (ResidueField v.valuationSubring))
    (hdet : LinearMap.det (nativeTateAction ℓ (C ≃ₐ[K] C) M
        ((g.restrictScalars K).restrictNormal C)) = (Fintype.card (ResidueField v.valuationSubring) : ℤ_[ℓ]) ^ d) :
    letI : NumberField E := NumberField.of_module_finite K E
    ∃ (W : HeightOneSpectrum (𝓞 E)) (σE : E ≃ₐ[K] E), W.under (𝓞 K) = P ∧
      (RingOfIntegers.mapAlgHom σE).IsArithFrobAt W.asIdeal ∧ δ σE = 1 := by
  letI : NumberField E := NumberField.of_module_finite K E
  let σ := (g.restrictScalars K).restrictNormal C
  let q := Fintype.card (ResidueField v.valuationSubring)
  obtain ⟨W, hW, hF⟩ := exists_arithFrobAt_of_henselianFrob v w P iV hi ek hk E g hg
  have hcyc := cyclotomicMod_val_of_henselianFrob (K := K) (C := C) v w ℓ hℓ n q g hg
  have hd : ((tateDetMod b n σ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) =
      (q : ZMod (ℓ ^ n)) ^ d := by
    change PadicInt.toZModPow n ((tateDetBasis b σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = _
    rw [tateDetBasis_coe, hdet, map_pow, map_natCast]
  have hUnit : tateDetMod b n σ = (padicUnitReduce ℓ n (galCyclotomic K C ℓ σ)) ^ d := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hcyc]
    exact hd
  have hδ := DFunLike.congr_fun hcomp σ
  change δ (σ.restrictNormal E) = tateCyclotomicRatioMod b d n σ at hδ
  refine ⟨W, σ.restrictNormal E, hW, hF, ?_⟩
  rw [hδ, tateCyclotomicRatioMod_apply, hUnit]
  simp
end
end DotTwoMerel

end Src_DotTwoHenselianFiniteRatioReceiptDraft

section Src_DotTwoHenselianFiniteResidueRetagDraft

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped CategoryTheory.MonObj
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

noncomputable section

private theorem henselianFiniteResidue_restriction_over_base
    {K Ω : Type} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)] (F : Ω ≃ₐ[K] Ω) :
    let b := Spec.map (CommRingCat.ofHom (residue w.valuationSubring)) ≫
      Spec.algebraMap v.valuationSubring w.valuationSubring
    Spec.map (CommRingCat.ofHom (henselianResidueAction v w F).toRingHom) ≫ b = b := by
  dsimp only
  rw [← Category.assoc, henselianValuationAction_residue_square v w F,
    Category.assoc, henselianValuationAction_over_base v w F]

theorem exists_henselianFiniteResidueRetag
    {K Ω : Type} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (A : CommGrp (Over (Spec (CommRingCat.of v.valuationSubring)))) (F : Ω ≃ₐ[K] Ω) :
    let R := v.valuationSubring
    let S := w.valuationSubring
    let r := Spec.map (CommRingCat.ofHom (residue R))
    let G := relativeGroupLawOfBundledCommGrp A
    let hc : G.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
    let a := Spec.map (CommRingCat.ofHom (residue S)) ≫ Spec.algebraMap R S
    let B := (Over.pullback r).mapCommGrp.obj A
    let t := finiteFieldTestObj (ResidueField R) (ResidueField S)
    let _ : AddCommGroup (Additive (t ⟶ B.X)) := finiteFieldPointGroups B t
    ∃ E : RelativeTestPoints G hc a ≃+
        Additive (t ⟶ B.X),
      E.toAddMonoidHom.comp (henselianResidueTestAction v w G hc F) =
        (finiteFieldCoeffPointAction B (henselianResidueAction v w F).toAlgHom).comp
          E.toAddMonoidHom := by
  exact exists_localRingFiniteResidueRetag A (henselianResidueAction v w F).toAlgHom
    (henselianFiniteResidue_restriction_over_base v w F)

end

end DotTwoMerel

end Src_DotTwoHenselianFiniteResidueRetagDraft

section Src_DotTwoHenselianMatchedCyclotomicDetDraft

open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

noncomputable section

section Frobenius

variable {K F C Ω : Type} [Field K] [Field F] [Field C] [Field Ω]
variable [Algebra K F] [Algebra K C] [Normal K C] [Algebra F Ω] [Algebra C Ω] [Algebra K Ω]
variable [IsScalarTower K F Ω] [IsScalarTower K C Ω] [IsGalois F Ω]
variable {Γ Θ : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
variable (v : Valuation F Γ) (w : Valuation Ω Θ) [v.HasExtension w]
variable [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
variable (ℓ : ℕ) [Fact ℓ.Prime] [∀ m : ℕ, HasEnoughRootsOfUnity C (ℓ ^ m)]

theorem cyclotomic_val_of_matched_henselianFrob
    (hℓ : IsUnit (ℓ : v.valuationSubring)) (q : ℕ) (g : Ω ≃ₐ[F] Ω)
    (hg : ∀ a : ResidueField w.valuationSubring, henselianResidueAction v w g a = a ^ q) :
    let σ := (g.restrictScalars K).restrictNormal C
    (galCyclotomic K C ℓ σ : ℤ_[ℓ]) = (q : ℤ_[ℓ]) := by
  intro σ
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_natCast]
  exact cyclotomicMod_val_of_henselianFrob (K := K) (C := C) v w ℓ hℓ n q g hg

theorem local_nativeTate_det_of_matched_henselianFrob
    (hℓ : IsUnit (ℓ : v.valuationSubring)) (q : ℕ) (g : Ω ≃ₐ[F] Ω)
    (hg : ∀ a : ResidueField w.valuationSubring, henselianResidueAction v w g a = a ^ q)
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [DistribMulAction (C ≃ₐ[K] C) M] [DistribMulAction (Ω ≃ₐ[F] Ω) N]
    (r d : ℕ) (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M))
    (bN : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ N))
    (hD : tateDetBasis (G := C ≃ₐ[K] C) b = (galCyclotomic K C ℓ) ^ d)
    (hMark : LinearMap.det (nativeTateAction ℓ (C ≃ₐ[K] C) M ((g.restrictScalars K).restrictNormal C)) =
      LinearMap.det (nativeTateAction ℓ (Ω ≃ₐ[F] Ω) N g)) :
    LinearMap.det ((nativeTateAction ℓ (Ω ≃ₐ[F] Ω) N g).baseChange ℚ_[ℓ]) =
      (q : ℚ_[ℓ]) ^ d := by
  let σ := (g.restrictScalars K).restrictNormal C
  letI := Module.Free.of_basis bN
  letI := Module.Finite.of_basis bN
  have hC : (galCyclotomic K C ℓ σ : ℤ_[ℓ]) = (q : ℤ_[ℓ]) :=
    cyclotomic_val_of_matched_henselianFrob (K := K) (C := C) v w ℓ hℓ q g hg
  have hσ : tateDetBasis b σ = (galCyclotomic K C ℓ σ) ^ d := DFunLike.congr_fun hD σ
  have hZ : LinearMap.det (nativeTateAction ℓ (C ≃ₐ[K] C) M σ) = (q : ℤ_[ℓ]) ^ d := by
    rw [← tateDetBasis_coe b σ, hσ, Units.val_pow_eq_pow_val, hC]
  rw [LinearMap.det_baseChange, ← hMark, hZ, map_pow, map_natCast]

end Frobenius

end

end DotTwoMerel

end Src_DotTwoHenselianMatchedCyclotomicDetDraft

section Src_DotTwoMarkedFiniteIdentityChevalleyDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel.MarkedFiniteIdentityChevalleyDraft
noncomputable section

open MarkedChevalleyActionDraft EngineAConditionalDraft

theorem exists_finite_marked_identity_with_geometric_chevalley
    {R Q K : Type} [CommRing R] [IsLocalRing R] [Field Q] [Field K]
    {Y X : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)} {fX : X ⟶ Spec (CommRingCat.of Q)}
    [Smooth f] [IsSeparated f] [QuasiCompact f] [Smooth fX]
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative) (LX : RelativeGroupLaw Q fX)
    (j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Q))
    (mark : pullback f j ≅ pullback fX b) (g : ℕ) (hx : topologicalKrullDim X = g) :
    let G₀ := (Over.pullback (residueMap R)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc)
    let F := (Over.pullback (geometricResidueMap R)).mapCommGrp
    ∃ (H₀ : CG (IsLocalRing.ResidueField R)) (i₀ : H₀ ⟶ G₀),
      IsOpenImmersion i₀.hom.hom.hom.left ∧ IsClosedImmersion i₀.hom.hom.hom.left ∧
      Smooth H₀.X.hom ∧ IsSeparated H₀.X.hom ∧ QuasiCompact H₀.X.hom ∧
      GeometricallyConnected H₀.X.hom ∧
      Set.range i₀.hom.hom.hom.left = connectedComponent (groupIdentityPoint G₀) ∧
      let H := F.obj H₀
      let i := F.map i₀
      IsOpenImmersion i.hom.hom.hom.left ∧ IsClosedImmersion i.hom.hom.hom.left ∧
      Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint (F.obj G₀)) ∧
      topologicalKrullDim H.X.left ≤ (g : WithBot ℕ∞) ∧
      (IsProper H₀.X.hom ∨ Nonempty (ActualChevalley H)) := by
  intro G₀ F
  let r := residueMap R
  let q := geometricResidueMap R
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  let _ : Smooth G₀.X.hom := inferInstanceAs (Smooth (pullback.snd f r))
  let _ : IsSeparated G₀.X.hom := inferInstanceAs (IsSeparated (pullback.snd f r))
  let _ : QuasiCompact G₀.X.hom := inferInstanceAs (QuasiCompact (pullback.snd f r))
  let _ : LocallyOfFiniteType G₀.X.hom := inferInstance
  obtain ⟨H₀, i₀, hio₀, hic₀, hgc₀, hir₀⟩ := exists_native_identity_component G₀
  let _ : IsOpenImmersion i₀.hom.hom.hom.left := hio₀
  let _ : IsClosedImmersion i₀.hom.hom.hom.left := hic₀
  let _ : GeometricallyConnected H₀.X.hom := hgc₀
  have hH₀map := Over.w i₀.hom.hom.hom
  let _ : Smooth H₀.X.hom := by rw [← hH₀map]; infer_instance
  let _ : IsSeparated H₀.X.hom := by rw [← hH₀map]; infer_instance
  let _ : QuasiCompact H₀.X.hom := by rw [← hH₀map]; infer_instance
  let H := F.obj H₀
  let i := F.map i₀
  let _ : Smooth H.X.hom := inferInstanceAs (Smooth (pullback.snd H₀.X.hom q))
  let _ : IsSeparated H.X.hom := inferInstanceAs (IsSeparated (pullback.snd H₀.X.hom q))
  let _ : QuasiCompact H.X.hom := inferInstanceAs (QuasiCompact (pullback.snd H₀.X.hom q))
  let _ : GeometricallyConnected H.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd H₀.X.hom q))
  let _ : ConnectedSpace H.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := H.X.hom)
  obtain ⟨hio, hic, hir⟩ := NativeIdentityBaseChangeDraft.identity_range_baseChange
    (K := AlgebraicClosure (IsLocalRing.ResidueField R)) i₀
  have hFullDim : topologicalKrullDim ↥(pullback f (q ≫ r) : Scheme.{0}) = g :=
    model_special_fibre_dimension_of_generic_iso LB LX j b (q ≫ r) mark g hx
  let eGeom := pullbackLeftPullbackSndIso f r q
  have hGdim : topologicalKrullDim (F.obj G₀).X.left = g :=
    (IsHomeomorph.topologicalKrullDim_eq _ eGeom.hom.homeomorph.isHomeomorph).trans hFullDim
  let _ : IsOpenImmersion i.hom.hom.hom.left := hio
  have hDim : topologicalKrullDim H.X.left ≤ (g : WithBot ℕ∞) :=
    i.hom.hom.hom.left.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hGdim.le
  refine ⟨H₀, i₀, hio₀, hic₀, inferInstance, inferInstance, inferInstance, hgc₀, hir₀,
    hio, hic, hir, hDim, ?_⟩
  by_cases hp : IsProper H₀.X.hom
  · exact Or.inl hp
  · right
    have hnp : ¬ IsProper H.X.hom := by
      intro hhp
      let _ : IsProper (pullback.snd H₀.X.hom q) := hhp
      exact hp (goodMorphism_smooth_proper_descend_fpqc H₀.X.hom q).2
    obtain ⟨d, hd⟩ :=
      (relativeGroupLawOfBundledCommGrp H).exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
    let _ : SmoothOfRelativeDimension d H.X.hom := hd
    exact exists_actual_chevalley_of_not_proper H d hnp

end
end DotTwoMerel.MarkedFiniteIdentityChevalleyDraft

end Src_DotTwoMarkedFiniteIdentityChevalleyDraft

section Src_DotTwoMarkedFixedDetProperDraft

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace DotTwoMerel.MarkedFixedDetProperDraft
noncomputable section

open MarkedChevalleyActionDraft
open ActualAffineCoordinatesDraft (exists_actual_affine_coordinates)
open MarkedProperPowerImageDraft ProperPowerImageFixedDetDraft

theorem proper_of_marked_rank_and_rational_fixed_det
    {k K L : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [Field L] [Algebra k L] [IsAlgClosure k L]
    (H : CG k) [Smooth H.X.hom] [IsSeparated H.X.hom] [QuasiCompact H.X.hom]
    [GeometricallyConnected H.X.hom] {Gbar : CG K}
    (i : geometricNative (K := K) H ⟶ Gbar) [IsOpenImmersion i.hom.hom.hom.left]
    (hi : Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint Gbar))
    (hAlt : IsProper H.X.hom ∨ Nonempty (ActualChevalley (geometricNative (K := K) H)))
    {S D : Type} [Ring S] [DivisionRing D] [Algebra ℚ D] (b : S → End Gbar)
    (p ℓ : ℕ) [CharP k p] [CharP K p] [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (hb1 : b 1 = 1) (hbm : ∀ x y, b (x * y) = b x * b y)
    (hba : ∀ x y, b (x + y) = nativeGroupEndProduct (b x) (b y))
    (e : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) {g r : ℕ} (hg : 0 < g)
    (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g)
    (hG : topologicalKrullDim (geometricNative (K := K) H).X.left ≤ (g : WithBot ℕ∞))
    (σ : L →ₐ[k] L) (hσ : ∀ z : L, σ z = z ^ Fintype.card k)
    (hr : r = 2 * g)
    (hdet : finiteFieldCoeffTateDet H σ ℓ ^ 2 = (Fintype.card k : ℚ_[ℓ]) ^ r) :
    IsProper H.X.hom := by
  rcases hAlt with hp | hE
  · exact hp
  · exfalso
    obtain ⟨E⟩ := hE
    obtain ⟨C⟩ := exists_actual_affine_coordinates E.affine E.affine_isAffine
    obtain ⟨m, P, a, j, hf, hj, hp, hs, hc, hsmall⟩ :=
      strictProperPowerImage_of_marked_affine_rank H E C i hi b p
        hb1 hbm hba e hg hS hG
    let _ : IsClosedImmersion j.hom.hom.hom.left := hj
    let _ : IsProper P.X.hom := hp
    let _ : Smooth P.X.hom := hs
    let _ : GeometricallyConnected P.X.hom := hc
    exact no_strict_proper_power_image_of_rational_fixed_det H P σ hσ p ℓ m hpℓ a j hf
      hsmall (by simpa only [hr] using hdet)

end
end DotTwoMerel.MarkedFixedDetProperDraft

end Src_DotTwoMarkedFixedDetProperDraft

section Src_DotTwoMarkedModelAlgPointsDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel.EngineAConditionalDraft

universe u
noncomputable section

section Fibre
variable {R F Ω : Type u} [CommRing R] [Field F] [Field Ω] [Algebra F Ω]
variable {Y : Scheme.{u}} {f : Y ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative)
variable (j : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of R))

def algPointsOverFibreAddEquiv :
    let T := Over.mk (Spec.algebraMap F Ω)
    let _ := overFibreAddCommGroup G hc j T
    (G.baseChange j).AlgPoints (RelativeGroupLaw.IsCommutative.baseChange j hc) Ω ≃+
      (T ⟶ Over.mk (pullback.snd f j)) := by
  let T := Over.mk (Spec.algebraMap F Ω)
  letI := overFibreAddCommGroup G hc j T
  let hcj : (G.baseChange j).IsCommutative := RelativeGroupLaw.IsCommutative.baseChange j hc
  let w := (RelativeGroupLaw.AlgPoints.equivPoint (L := G.baseChange j) (hc := hcj) (T := Ω)).trans
    (schemeHomOverEquivOverHom T.hom (pullback.snd f j))
  refine { w with map_add' := ?_ }
  intro x y
  apply (overFibreHomEquiv j f T).injective
  rw [overFibreEquiv_add G hc j T]
  change RelativeGroupLaw.baseChangePointToBase j
      ((G.baseChange j).mul T.hom (RelativeGroupLaw.AlgPoints.toPoint x)
        (RelativeGroupLaw.AlgPoints.toPoint y)) =
    G.mul (T.hom ≫ j) (RelativeGroupLaw.baseChangePointToBase j (RelativeGroupLaw.AlgPoints.toPoint x))
      (RelativeGroupLaw.baseChangePointToBase j (RelativeGroupLaw.AlgPoints.toPoint y))
  exact RelativeGroupLaw.baseChangePointToBase_mul j G T.hom _ _

theorem algPointsOverFibreAddEquiv_left
    (x : (G.baseChange j).AlgPoints (RelativeGroupLaw.IsCommutative.baseChange j hc) Ω) :
    (algPointsOverFibreAddEquiv G hc j x).left = (RelativeGroupLaw.AlgPoints.toPoint x).val := rfl
end Fibre

section Mark
variable {K R F Ω : Type} [Field K] [CommRing R] [Field F] [Field Ω] [Algebra F Ω]
variable (X : Over (Spec (CommRingCat.of K)))
variable (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
variable {Y : Scheme} {f : Y ⟶ Spec (CommRingCat.of R)}
variable (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
variable (j : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of R))
variable (b : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K))
variable (mark : (Over.pullback b).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn) ≅
  (Over.pullback j).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc))

def markedModelAlgPointsEquiv : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange b (overRelativeGroupLaw X J hn)) (RelativeGroupLaw.IsCommutative.baseChange b (overRelativeGroupLaw_comm X J hn)) Ω) ≃+ (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange j LB) (RelativeGroupLaw.IsCommutative.baseChange j hc) Ω) := by
  let T := Over.mk (Spec.algebraMap F Ω)
  letI := overFibreAddCommGroup (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) b T
  letI := overFibreAddCommGroup LB hc j T
  let E : Over.mk (pullback.snd X.hom b) ≅ Over.mk (pullback.snd f j) :=
    (CommGrp.forget _).mapIso mark
  let q : (T ⟶ Over.mk (pullback.snd X.hom b)) ≃+ (T ⟶ Over.mk (pullback.snd f j)) :=
    { E.homToEquiv with map_add' := exactMark_map_add X J hn LB hc j b mark T }
  let p := algPointsOverFibreAddEquiv (Ω := Ω) LB hc j
  exact (algPointsOverFibreAddEquiv (Ω := Ω) (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) b).trans (q.trans p.symm)

theorem markedModelAlgPointsEquiv_toPoint (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange b (overRelativeGroupLaw X J hn)) (RelativeGroupLaw.IsCommutative.baseChange b (overRelativeGroupLaw_comm X J hn)) Ω)) :
    (RelativeGroupLaw.AlgPoints.toPoint (markedModelAlgPointsEquiv X J hn LB hc j b mark x)).val =
      (RelativeGroupLaw.AlgPoints.toPoint x).val ≫ ((CommGrp.forget _).mapIso mark).hom.left := by
  let T := Over.mk (Spec.algebraMap F Ω)
  letI := overFibreAddCommGroup (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) b T
  letI := overFibreAddCommGroup LB hc j T
  let E : Over.mk (pullback.snd X.hom b) ≅ Over.mk (pullback.snd f j) :=
    (CommGrp.forget _).mapIso mark
  let p := algPointsOverFibreAddEquiv (Ω := Ω) LB hc j
  let p₀ := algPointsOverFibreAddEquiv (Ω := Ω) (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) b
  change (RelativeGroupLaw.AlgPoints.toPoint (p.symm ((p₀ x) ≫ E.hom))).val = _
  rw [← algPointsOverFibreAddEquiv_left LB hc j (p.symm ((p₀ x) ≫ E.hom))]
  change (p (p.symm ((p₀ x) ≫ E.hom))).left = _
  rw [p.apply_symm_apply]
  change (p₀ x).left ≫ E.hom.left = (RelativeGroupLaw.AlgPoints.toPoint x).val ≫ E.hom.left
  exact congrArg (fun a => a ≫ E.hom.left) (algPointsOverFibreAddEquiv_left (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) b x)

theorem markedModelAlgPointsEquiv_smul (g : Ω ≃ₐ[F] Ω) (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange b (overRelativeGroupLaw X J hn)) (RelativeGroupLaw.IsCommutative.baseChange b (overRelativeGroupLaw_comm X J hn)) Ω)) :
    markedModelAlgPointsEquiv X J hn LB hc j b mark (g • x) =
      g • markedModelAlgPointsEquiv X J hn LB hc j b mark x := by
  apply RelativeGroupLaw.AlgPoints.toPoint_injective
  apply Subtype.ext
  rw [markedModelAlgPointsEquiv_toPoint, RelativeGroupLaw.AlgPoints.toPoint_smul_coe,
    RelativeGroupLaw.AlgPoints.toPoint_smul_coe, markedModelAlgPointsEquiv_toPoint] <;> exact Category.assoc _ _ _

include mark in
theorem markedModel_torsion_fixed (n : ℕ)
    (h : ∀ (g : Ω ≃ₐ[F] Ω) (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange b (overRelativeGroupLaw X J hn)) (RelativeGroupLaw.IsCommutative.baseChange b (overRelativeGroupLaw_comm X J hn)) Ω)), n • x = 0 → g • x = x)
    (g : Ω ≃ₐ[F] Ω) (y : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange j LB) (RelativeGroupLaw.IsCommutative.baseChange j hc) Ω)) (hy : n • y = 0) : g • y = y := by
  let P := markedModelAlgPointsEquiv (Ω := Ω) X J hn LB hc j b mark
  obtain ⟨x, rfl⟩ := P.surjective y
  have hx : n • x = 0 := by
    apply P.injective
    simpa only [map_nsmul, map_zero] using hy
  change g • markedModelAlgPointsEquiv X J hn LB hc j b mark x = _
  rw [← markedModelAlgPointsEquiv_smul, h g x hx]
end Mark

end
end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoMarkedModelAlgPointsDraft

section Src_DotTwoNativeGenericFixedTateBridgeDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

universe u

noncomputable section

private theorem specAlgebraMap_comp_generic
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    Spec.algebraMap S T ≫ Spec.algebraMap R S = Spec.algebraMap R T := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h : R →+* T => Spec.map (CommRingCat.ofHom h))
    (IsScalarTower.algebraMap_eq R S T).symm

section Native

variable {K Ω : Type u} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
variable (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
variable [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
variable (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)


private theorem nativeGenericBase_eq : (Spec.algebraMap K Ω) ≫ (specGenericFibreInclusion v.valuationSubring K) = (Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring) :=
  (specAlgebraMap_comp_generic (R := v.valuationSubring) (S := K) (T := Ω)).trans
    (specAlgebraMap_comp_generic (R := v.valuationSubring) (S := w.valuationSubring) (T := Ω)).symm

abbrev nativeGenericTestPointAddEquiv : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) ≃+ RelativeTestPoints L hc ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) :=
  retaggedBaseChangeAlgPoints_relativeTestAddEquiv L hc (specGenericFibreInclusion v.valuationSubring K) ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring)) (nativeGenericBase_eq v w)

abbrev nativeGenericTestPointAddEquiv_coe (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) :=
  retaggedBaseChangeAlgPoints_relativeTestAddEquiv_coe L hc (specGenericFibreInclusion v.valuationSubring K) ((Spec.algebraMap w.valuationSubring Ω) ≫ (Spec.algebraMap v.valuationSubring w.valuationSubring))
    (nativeGenericBase_eq v w) x

theorem nativeGenericTestPointAddEquiv_smul (σ : Ω ≃ₐ[K] Ω) (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) :
    nativeGenericTestPointAddEquiv v w L hc (σ • x) =
      henselianGenericTestAction v w L hc σ (nativeGenericTestPointAddEquiv v w L hc x) := by
  let e := nativeGenericTestPointAddEquiv v w L hc
  let s := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let y := e x
  change relativeTestToPoint (e (σ • x)) =
    relativeTestToPoint (henselianGenericTestAction v w L hc σ y)
  apply Subtype.ext
  have hs : (relativeTestToPoint (henselianGenericTestAction v w L hc σ y)).1 =
      s ≫ (relativeTestToPoint y).1 := rfl
  calc
    _ = (RelativeGroupLaw.AlgPoints.toPoint (σ • x)).1 ≫ pullback.fst f (specGenericFibreInclusion v.valuationSubring K) :=
      nativeGenericTestPointAddEquiv_coe v w L hc (σ • x)
    _ = (s ≫ (RelativeGroupLaw.AlgPoints.toPoint x).1) ≫ pullback.fst f (specGenericFibreInclusion v.valuationSubring K) :=
      congrArg (fun m => m ≫ pullback.fst f (specGenericFibreInclusion v.valuationSubring K)) (RelativeGroupLaw.AlgPoints.toPoint_smul_coe σ x)
    _ = s ≫ ((RelativeGroupLaw.AlgPoints.toPoint x).1 ≫ pullback.fst f (specGenericFibreInclusion v.valuationSubring K)) := Category.assoc _ _ _
    _ = s ≫ (relativeTestToPoint y).1 :=
      congrArg (fun m => s ≫ m) (nativeGenericTestPointAddEquiv_coe v w L hc x).symm
    _ = _ := hs.symm

def nativeGenericInertiaFixedPointSubgroup : AddSubgroup (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) :=
  fixedTestPointSubgroup (fun σ : (henselianResidueAction v w).ker =>
    DistribSMul.toAddMonoidHom (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) σ.1)

def nativeGenericInertiaFixedAddEquiv : nativeGenericInertiaFixedPointSubgroup v w L hc ≃+
    henselianInertiaFixedTestPoints v w L hc := by
  let e := nativeGenericTestPointAddEquiv v w L hc
  have h (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) : x ∈ nativeGenericInertiaFixedPointSubgroup v w L hc ↔
      e x ∈ henselianInertiaFixedTestPoints v w L hc := by
    constructor
    · intro hx σ
      exact (nativeGenericTestPointAddEquiv_smul v w L hc σ.1 x).symm.trans
        (congrArg e (hx σ))
    · intro hx σ
      apply e.injective
      exact (nativeGenericTestPointAddEquiv_smul v w L hc σ.1 x).trans (hx σ)
  exact {
    toEquiv := e.toEquiv.subtypeEquiv h
    map_add' := fun x y => Subtype.ext (e.map_add x.1 y.1) }

end Native

end

end DotTwoMerel

end Src_DotTwoNativeGenericFixedTateBridgeDraft

section Src_DotTwoNeronInertiaFixedTateFrobeniusDraft

open AlgebraicGeometry CategoryTheory IsLocalRing
open GoodReductionJacobian NeronModelInfra EtaleFundamentalGroups.Inertia
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

universe u

private noncomputable local instance s4NIIA {A K L : Type*}
    [CommRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra.IsAlgebraic K L] :
    MulSemiringAction (L ≃ₐ[K] L) (integralClosure A L) :=
  normalizationInertiaImageAction A K L

theorem exists_neronInertiaFixedTateSpecializationEquiv
    {K Ω : Type} {Γ Θ : Type u} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
    [Smooth f] [IsSeparated f] [IsProper (RelativeGroupLaw.genericFibreStr K f)]
    (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)
    (hN : NeronUniqueExtension v.valuationSubring K f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : v.valuationSubring)) :
    let t := Spec.algebraMap v.valuationSubring w.valuationSubring
    let j := Spec.algebraMap w.valuationSubring Ω
    let r := Spec.map (CommRingCat.ofHom (residue w.valuationSubring))
    let F := henselianInertiaFixedTestPoints v w L hc
    let g := relativeTestRestriction L hc t (j ≫ t) j rfl
    let q := relativeTestRestriction L hc t (r ≫ t) r rfl
    ∃ e : TateModule ℓ F ≃ₗ[ℤ_[ℓ]] TateModule ℓ (RelativeTestPoints L hc (r ≫ t)),
      e.toLinearMap.comp (TateModule.map ℓ (fixedTateGenericPointMap g F)) =
        TateModule.map ℓ (fixedTateResiduePointMap g q F) ∧
      ∀ σ : Ω ≃ₐ[K] Ω,
        let b := henselianGenericTestAction v w L hc σ
        let b₀ : F →+ F :=
          { toFun := fun x => ⟨b x.1, henselianGenericTestAction_maps_fixed v w L hc σ x.1 x.2⟩
            map_zero' := Subtype.ext b.map_zero
            map_add' := fun x y => Subtype.ext (b.map_add x.1 y.1) }
        e.toLinearMap.comp (TateModule.map ℓ b₀) =
          (TateModule.map ℓ (henselianResidueTestAction v w L hc σ)).comp e.toLinearMap := by
  intro t j r F g q
  obtain ⟨Q, hQ, hQR, hQI⟩ := exists_originalNormalizationPrime_of_henselianValuation v w
  letI : Q.IsMaximal := hQ
  letI : Q.LiesOver (maximalIdeal v.valuationSubring) := hQR
  letI : (Q.inertia (Ω ≃ₐ[K] Ω)).Normal := by
    rw [hQI]
    infer_instance
  letI : HenselianLocalRing w.valuationSubring :=
    ValuationSubring.henselianLocalRing_of_isAlgClosed w.valuationSubring
  obtain ⟨d, hd⟩ := L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  letI : SmoothOfRelativeDimension d f := hd
  have hnR (n : ℕ) : IsUnit (((ℓ ^ n : ℕ)) : v.valuationSubring) := by
    simpa only [Nat.cast_pow] using hℓ.pow n
  have hnK (n : ℕ) : IsUnit (((ℓ ^ n : ℕ)) : K) := by
    simpa only [map_natCast] using (hnR n).map (algebraMap v.valuationSubring K)
  have hEt (n : ℕ) : Etale (L.schemeNsmul (ℓ ^ n)) :=
    L.etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension hc d (ℓ ^ n) (hnR n)
  have hgi : Function.Injective g := by
    intro x y h
    change relativeTestToPoint x = relativeTestToPoint y
    exact relative_valuation_generic_restriction_injective (Ω := Ω) t h
  have hFixed (n : ℕ) (x : RelativeTestPoints L hc t) (hx : ℓ ^ n • x = 0) : g x ∈ F := by
    haveI : Etale (L.schemeNsmul (ℓ ^ n)) := hEt n
    exact henselian_integral_torsion_restricts_to_fixed v w L hc (ℓ ^ n) x hx
  have hGen (n : ℕ) (y : F) (hy : ℓ ^ n • y.1 = 0) :
      ∃ x : RelativeTestPoints L hc t, ℓ ^ n • x = 0 ∧ g x = y.1 := by
    have hp : ∀ σ : Ω ≃ₐ[K] Ω, σ ∈ Q.inertia (Ω ≃ₐ[K] Ω) →
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (relativeTestToPoint y.1).1 =
          (relativeTestToPoint y.1).1 := by
      intro σ hσ
      rw [hQI] at hσ
      exact congrArg (fun z : RelativeTestPoints L hc (j ≫ t) => (relativeTestToPoint z).1)
        (y.2 ⟨σ, hσ⟩)
    obtain ⟨x, hx, hxy⟩ := neron_point_valuation_torsion_lift_of_fixed_model_point
      Q w.valuationSubring L hc hN (ℓ ^ n) (hnK n) (relativeTestToPoint y.1)
      ((relativeTest_nsmul_eq_zero_iff _ _).mp hy) hp
    exact ⟨relativeTestOfPoint x, (relativeTest_nsmul_eq_zero_iff _ _).mpr hx, Subtype.ext hxy⟩
  have hRed (n : ℕ) (y : RelativeTestPoints L hc (r ≫ t)) (hy : ℓ ^ n • y = 0) :
      ∃! x : RelativeTestPoints L hc t, ℓ ^ n • x = 0 ∧ q x = y := by
    haveI : Etale (L.schemeNsmul (ℓ ^ n)) := hEt n
    obtain ⟨x, ⟨hx, hxy⟩, hu⟩ := henselianRelativeTorsion_residue_existsUnique L t (ℓ ^ n)
      (relativeTestToPoint y) ((relativeTest_nsmul_eq_zero_iff _ _).mp hy)
    refine ⟨relativeTestOfPoint x, ⟨(relativeTest_nsmul_eq_zero_iff _ _).mpr hx,
      Subtype.ext hxy⟩, ?_⟩
    intro z hz
    change relativeTestToPoint z = x
    exact hu _ ⟨(relativeTest_nsmul_eq_zero_iff _ _).mp hz.1,
      congrArg (fun b : RelativeTestPoints L hc (r ≫ t) => (relativeTestToPoint b).1) hz.2⟩
  obtain ⟨hg, e, he⟩ := exists_fixedTateSpecializationEquiv_of_pointLifts ℓ g q F hgi hFixed hGen hRed
  refine ⟨e, he, ?_⟩
  intro σ
  exact fixedTateSpecialization_naturality_of_pointSquares ℓ g q F
    (henselianValuationTestAction v w L hc σ) (henselianGenericTestAction v w L hc σ)
    (henselianResidueTestAction v w L hc σ) (henselianGenericTestAction_square v w L hc σ)
    (henselianResidueTestAction_square v w L hc σ)
    (henselianGenericTestAction_maps_fixed v w L hc σ) hg.surjective e.toLinearMap he

end DotTwoMerel

end Src_DotTwoNeronInertiaFixedTateFrobeniusDraft

section Src_DotTwoPeerMerelEngine

namespace MerelMaximalWeilProof

def PeerEngineA : Prop := by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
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
    ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
    ∀ v : H q B, v.left = AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) →
    (∀ h : H q q, m h v = v → ∀ x : H q X, 3 • x = 0 → m h x = x) →
    (∀ h : H q q, m h v = v → ∀ x : H q X, 5 • x = 0 → m h x = x) →
    ∀ p : ℕ, (p = 2 ∨ p = 3) →
    ∀ (P : Ideal (NumberField.RingOfIntegers L)) [P.IsMaximal],
      (p : NumberField.RingOfIntegers L) ∈ P →
    let S' := AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers L ⧸ P))
    let O' := CategoryTheory.Over S'
    let H' := fun X Y : O' => Quiver.Hom X Y
    let m' := fun {X Y Z : O'} (f : H' X Y) (g : H' Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt' : O' := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S')
    let AV' := fun (X : O') (G : ∀ Y : O', AddCommGroup (H' Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O') (f : H' Y Z) (u v : H' Z X), m' f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m' f u) (m' f v)
    ∃ (Y : O') (J : ∀ T : O', AddCommGroup (H' T Y)), AV' Y J ∧
      topologicalKrullDim Y.left = g ∧
      letI : AddCommGroup (H B X) := G B
      letI : AddCommGroup (H' pt' Y) := J pt'
      ∃ ρ : H B X →+ H' pt' Y,
        ∀ x : H B X, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ x = 0 → x = 0

def EngineB : Prop := by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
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
    ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
    ∀ v : H q B, v.left = AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) →
    (∀ h : H q q, m h v = v → ∀ x : H q X, 3 • x = 0 → m h x = x) →
    (∀ h : H q q, m h v = v → ∀ x : H q X, 5 • x = 0 → m h x = x) →
    ∀ p : ℕ, (p = 2 ∨ p = 3) →
    ∃ (k : Type) (_ : Field k) (_ : Fintype k), Fintype.card k ≤ p ^ Module.finrank ℚ L ∧
    let S' := AlgebraicGeometry.Spec (CommRingCat.of k)
    let O' := CategoryTheory.Over S'
    let H' := fun X Y : O' => Quiver.Hom X Y
    let m' := fun {X Y Z : O'} (f : H' X Y) (g : H' Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt' : O' := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S')
    let AV' := fun (X : O') (G : ∀ Y : O', AddCommGroup (H' Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O') (f : H' Y Z) (u v : H' Z X), m' f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m' f u) (m' f v)
    ∃ (Y : O') (J : ∀ T : O', AddCommGroup (H' T Y)), AV' Y J ∧
      topologicalKrullDim Y.left = g ∧
      letI : AddCommGroup (H B X) := G B
      letI : AddCommGroup (H' pt' Y) := J pt'
      ∃ ρ : H B X →+ H' pt' Y,
        ∀ x : H B X, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ x = 0 → x = 0

def EngineC : Prop := by
  classical
  exact
    ∀ g d : ℕ, 1 ≤ g → 1 ≤ d →
    let C := fun p : ℕ => ∏ j : Fin (2*g), (p^(2*g) - p^j.val)
    let D := d * C 3 * C 5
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
    ∀ p : ℕ, (p = 2 ∨ p = 3) →
    ∃ (k : Type) (_ : Field k) (_ : Fintype k), Fintype.card k ≤ p ^ D ∧
    let S' := AlgebraicGeometry.Spec (CommRingCat.of k)
    let O' := CategoryTheory.Over S'
    let H' := fun X Y : O' => Quiver.Hom X Y
    let m' := fun {X Y Z : O'} (f : H' X Y) (g : H' Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt' : O' := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S')
    let AV' := fun (X : O') (G : ∀ Y : O', AddCommGroup (H' Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O') (f : H' Y Z) (u v : H' Z X), m' f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m' f u) (m' f v)
    ∃ (Y : O') (J : ∀ T : O', AddCommGroup (H' T Y)), AV' Y J ∧
      topologicalKrullDim Y.left = g ∧
      letI : AddCommGroup (H pt X) := G pt
      letI : AddCommGroup (H' pt' Y) := J pt'
      ∃ ρ : H pt X →+ H' pt' Y,
        ∀ x : H pt X, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ x = 0 → x = 0

theorem peerEngineA_eq_engineA : PeerEngineA = EngineA := rfl

end MerelMaximalWeilProof

end Src_DotTwoPeerMerelEngine

section Src_DotTwoProperNativeResidueReceiverDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel.ProperNativeResidueReceiverDraft
noncomputable section

open EngineAConditionalDraft

theorem properClosedIdentity_from_native_residue
    {R : Type} [CommRing R] [IsLocalRing R] {Y : Scheme.{0}}
    {f : Y ⟶ Spec (CommRingCat.of R)}
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
    {H : CommGrp (Over (Spec (CommRingCat.of (IsLocalRing.ResidueField R))))}
    (i : H ⟶ (Over.pullback (residueMap R)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    [IsOpenImmersion i.hom.hom.hom.left] [IsProper H.X.hom]
    (hi : Set.range i.hom.hom.hom.left = connectedComponent
      (groupIdentityPoint ((Over.pullback (residueMap R)).mapCommGrp.obj
        (RelativeNativeMarkDraft.nativeOfLaw LB hc)))) :
    ∀ (W : Scheme.{0}) (w : W ⟶ pullback f (residueMap R)) [IsOpenImmersion w],
      Set.range w = connectedComponent (((LB.baseChange (residueMap R)).one (𝟙 _)).1
        (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))) →
      IsProper (w ≫ pullback.snd f (residueMap R)) := by
  let k := IsLocalRing.ResidueField R
  let res := residueMap R
  let F := pullback.snd f res
  let N := RelativeNativeMarkDraft.nativeOfLaw LB hc
  let A := (Over.pullback res).mapCommGrp.obj N
  let Ls := LB.baseChange res
  have h0 {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) :
      (relativeGroupLawOfBundledCommGrp N).one t = LB.one t :=
    relativeGroupLawOfGrpObj_grpObjOverMk_one LB t
  have h1 : (relativeGroupLawOfBundledCommGrp A).one (𝟙 _) = Ls.one (𝟙 _) :=
    nativeBaseChange_one N LB h0 res (𝟙 _)
  have hpoint : (Ls.one (𝟙 _)).1 (IsLocalRing.closedPoint k) = groupIdentityPoint A := by
    rw [← h1]
    rfl
  let v : H.X.left ⟶ pullback f res := i.hom.hom.hom.left
  haveI hv : IsOpenImmersion v := ‹IsOpenImmersion i.hom.hom.hom.left›
  haveI hvp : IsProper (v ≫ F) := by
    change IsProper (i.hom.hom.hom.left ≫ A.X.hom)
    rw [Over.w i.hom.hom.hom]
    infer_instance
  intro W w hw hwr
  have hr : Set.range w = Set.range v :=
    hwr.trans ((congrArg connectedComponent hpoint).trans hi.symm)
  exact @proper_of_open_range_eq _ _ _ _ v w F hv hw hvp hr

end
end DotTwoMerel.ProperNativeResidueReceiverDraft

end Src_DotTwoProperNativeResidueReceiverDraft
