import Conjectures.Erdos.MerelGeometricTorsion
import Conjectures.Erdos.MerelPointInjection
import Conjectures.Erdos.MerelPrimeLevel
import Conjectures.Erdos.MerelTwoReductions
import Conjectures.Erdos.MerelWeilPoints
import Mathlib
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M087
import Conjectures.Erdos.MerelMaximalWeil.M089
import Conjectures.Erdos.MerelMaximalWeil.M092
import Conjectures.Erdos.MerelMaximalWeil.M093
import Conjectures.Erdos.MerelMaximalWeil.M096
import Conjectures.Erdos.MerelMaximalWeil.M099
import Conjectures.Erdos.MerelMaximalWeil.M103
import Conjectures.Erdos.MerelMaximalWeil.M109
import Conjectures.Erdos.MerelMaximalWeil.M110

section Src_DotTwoAbsoluteInertiaPointsDraft

open CategoryTheory AlgebraicGeometry
namespace DotTwoMerel
open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring
universe u

theorem absolute_frobenius_conj_eq_pow_on_primePowerTorsion
    {K Ω : Type u} {Γ Θ : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (z : Valuation Ω Θ) [v.HasExtension z]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (p q l : ℕ) [Fact p.Prime] [CharP (ResidueField v.valuationSubring) p]
    (hl : l.Prime) (hlp : l ≠ p)
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (h1 : ∀ g : Ω ≃ₐ[K] Ω, henselianResidueAction v z g = 1 →
      ∀ y : L.AlgPoints hc Ω, l • y = 0 → g • y = y)
    (F σ : Ω ≃ₐ[K] Ω)
    (hF : ∀ a : ResidueField z.valuationSubring, henselianResidueAction v z F a = a ^ q)
    (hσ : henselianResidueAction v z σ = 1)
    (n : ℕ) (x : L.AlgPoints hc Ω) (hx : l ^ n • x = 0) :
    (F * σ * F⁻¹) • x = σ ^ q • x := by
  let δ := (F * σ * F⁻¹) * (σ ^ q)⁻¹
  have hδI : henselianResidueAction v z δ = 1 := by
    change henselianResidueAction v z ((F * σ * F⁻¹) * (σ ^ q)⁻¹) = 1
    simp only [map_mul, map_inv, map_pow, hσ, mul_one, one_pow, inv_one, mul_inv_cancel]
  have hδ (y : L.AlgPoints hc Ω) (hy : l ^ n • y = 0) : δ • y = y := by
    let m : ℕ+ := ⟨l ^ n, pow_pos hl.pos n⟩
    let t : ProCGroups.torsionLevel (L.AlgPoints hc Ω) m := ⟨y, hy⟩
    have hm : IsUnit ((m : ℕ) : K) := isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt m.property))
    obtain ⟨E, hE⟩ := exists_finiteGalois_fixing_torsion_point L hc m hm t
    obtain ⟨a, ha⟩ := absolute_commutator_frob_pow_mem_finiteFixingSubgroup
      v z p q F σ hF hσ E
    have hcpr : l.Coprime (p ^ a) := by
      simpa only [pow_one] using Nat.coprime_pow_primes 1 a hl (Fact.out : p.Prime) hlp
    exact smul_eq_self_of_coprime_power_on_torsion δ l (p ^ a) hcpr
      (h1 δ hδI) n y hy (hE (δ ^ (p ^ a)) ha)
  have hmap : σ ^ q • (l ^ n • x) = l ^ n • (σ ^ q • x) :=
    map_nsmul (DistribSMul.toAddMonoidHom (L.AlgPoints hc Ω) (σ ^ q)) (l ^ n) x
  have hyn : l ^ n • (σ ^ q • x) = 0 := by rw [← hmap, hx, smul_zero]
  have hy := hδ (σ ^ q • x) hyn
  change ((F * σ * F⁻¹) * (σ ^ q)⁻¹) • (σ ^ q • x) = σ ^ q • x at hy
  simpa only [mul_smul, inv_smul_smul] using hy

end DotTwoMerel

end Src_DotTwoAbsoluteInertiaPointsDraft

section Src_DotTwoActualCofiniteCyclotomicDetDraft

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain GoodReductionJacobian
open scoped NumberField
namespace DotTwoMerel
noncomputable section

theorem actual_geometric_tateDet_eq_cyclotomic_of_cofinite_receipts
    {K : Type} [Field K] [NumberField K] [CharZero K]
    {X : Scheme} {f : X ⟶ Spec (.of K)} [IsProper f] [Smooth f] [GeometricallyConnected f]
    (G : RelativeGroupLaw K f) (hc : G.IsCommutative)
    (d ℓ : ℕ) [Fact ℓ.Prime] (hdim : topologicalKrullDim X = d)
    (b : Module.Basis (Fin (2*d)) ℤ_[ℓ] (TateModule ℓ (G.AlgPoints hc (AlgebraicClosure K))))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (H : ∀ (n : ℕ) (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)),
      letI : NumberField E := NumberField.of_module_finite K E
      ∀ (δ : (E ≃ₐ[K] E) →* (ZMod (ℓ ^ n))ˣ),
        δ.comp (AlgEquiv.restrictNormalHom E : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* (E ≃ₐ[K] E)) =
          tateCyclotomicRatioMod (K := K) (Ω := AlgebraicClosure K) b d n →
        ∀ P : HeightOneSpectrum (𝓞 K), P ∉ S →
          ∃ (W : HeightOneSpectrum (𝓞 E)) (σE : E ≃ₐ[K] E), W.under (𝓞 K) = P ∧
            (RingOfIntegers.mapAlgHom σE).IsArithFrobAt W.asIdeal ∧ δ σE = 1) :
    tateDetBasis (G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) b =
      (galCyclotomic K (AlgebraicClosure K) ℓ) ^ d := by
  classical
  let C := AlgebraicClosure K
  have hcard (j : ℕ) : Nat.card (Stacks.TorsionCount.tors (G.AlgPoints hc C) (ℓ ^ j)) = (ℓ ^ j) ^ (2*d) :=
    CharZeroRank.charZero_native_torsion_card_pow G hc hdim ℓ j
  apply tateDetBasis_eq_cyclotomic_of_cofinite_descended_ratios (K := K) (Ω := C) ℓ (2*d) d b
  intro n
  obtain ⟨E, δ, hcomp⟩ := actual_geometric_tateCyclotomicRatioMod_descends (Ω := C)
    G hc ℓ (2*d) d n b hcard
  letI : NumberField E := NumberField.of_module_finite K E
  obtain ⟨T, hT⟩ := exists_unramified_outside_finset K E
  refine ⟨E, δ, S ∪ T, hcomp, ?_⟩
  intro W hW
  let P := W.under (𝓞 K)
  have hPS : P ∉ S := fun h => hW (Finset.mem_union_left T h)
  have hPT : P ∉ T := fun h => hW (Finset.mem_union_right S h)
  obtain ⟨V, σE, hV, hF, hδ⟩ := H n E δ hcomp P hPS
  letI : Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := hT W hPT
  exact ratio_frob_eq_one_at_same_place δ V W hV σE hF hδ
end
end DotTwoMerel

end Src_DotTwoActualCofiniteCyclotomicDetDraft

section Src_DotTwoActualCyclicInertiaDraft

open CategoryTheory AlgebraicGeometry
namespace DotTwoMerel
open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring
open RamificationTheory.HilbertRamification.DiscreteValuationRing
universe u

theorem henselian_inertia_levelTorsPerm_range_isCyclic
    {K Ω : Type u} {Γ Θ : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (z : Valuation Ω Θ) [v.HasExtension z]
    [IsDiscreteValuationRing v.valuationSubring]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (p l : ℕ) [Fact p.Prime] [CharP (ResidueField v.valuationSubring) p]
    (hl : l.Prime) (hlp : l ≠ p)
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (h1 : ∀ s : Ω ≃ₐ[K] Ω, henselianResidueAction v z s = 1 →
      ∀ y : L.AlgPoints hc Ω, l • y = 0 → s • y = y) (n : ℕ) :
    IsCyclic (levelTorsPerm ((henselianResidueAction v z).ker)
      (L.AlgPoints hc Ω) (l ^ n)).range := by
  let m : ℕ+ := ⟨l ^ n, pow_pos hl.pos n⟩
  have hm : IsUnit ((m : ℕ) : K) := isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt m.property))
  obtain ⟨E, hE⟩ := exists_finiteGalois_fixing_torsion_level (Ω := Ω) L hc m hm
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
  let I := (henselianResidueAction v z).ker
  let J := (maximalIdeal W).inertia D
  let s₀ : I →* D := ((henselianGalToDecomposition v w).comp
    (AlgEquiv.restrictNormalHom E)).domRestrict I
  have hs (g : I) : s₀ g ∈ J := by
    have hg : henselianResidueAction v z (g : Ω ≃ₐ[K] Ω) = 1 :=
      MonoidHom.mem_ker.mp g.property
    have h : (g : Ω ≃ₐ[K] Ω).restrictNormal E ∈ (henselianResidueAction v w).ker :=
      MonoidHom.mem_ker.mpr (henselianResidueAction_restrictNormal_eq_one v w z g hg)
    rw [henselianResidueAction_ker v w] at h
    change s₀ g ∈ (maximalIdeal W).toAddSubgroup.inertia (decompositionGroup K W)
    rw [TameAbhyankar.SGA1.TameInertiaCyclicCore.valuationSubring_maximalIdeal_inertia_eq K W]
    exact h
  let r : I →* J := s₀.codRestrict J hs
  let χ := inertiaResidueCharacter W D
  have hWild : IsPGroup p χ.ker := by
    change IsPGroup p (inertiaResidueCharacter W D).ker
    rw [← principalUnitInertia_eq_character_ker W D]
    exact principalUnitInertia_isPGroup_of_residueChar K W p
  have hI (g : I) (x : L.AlgPoints hc Ω) (hx : l • x = 0) : g • x = x :=
    h1 g (MonoidHom.mem_ker.mp g.property) x hx
  apply levelTorsPerm_range_isCyclic_of_finite_tame_character r χ l p hl hlp hWild hI n
  intro g hg x hx
  have he : (g : Ω ≃ₐ[K] Ω) ∈ E.fixingSubgroup := by
    apply (FiniteGaloisIntermediateField.mem_fixingSubgroup_iff _ E).mpr
    exact congrArg (fun a : J => ((a : D) : E ≃ₐ[K] E)) hg
  exact hE g he ⟨x, hx⟩

end DotTwoMerel

end Src_DotTwoActualCyclicInertiaDraft

section Src_DotTwoAlpogeValuedMarkedInertiaDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing IsDedekindDomain NeronModelInfra GoodReductionJacobian
open RamificationTheory.HilbertRamification.ValuationSubring
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped NumberField WithZero CategoryTheory.MonObj
namespace DotTwoMerel.EngineAConditionalDraft
noncomputable section

theorem alpoge_valued_marked_torsion_fixed
    {L F Ω : Type} [Field L] [NumberField L] [Field F] [Algebra L F] [Field Ω]
    (X : Over (Spec (.of L))) (J : ∀ T, AddCommGroup (T ⟶ X))
    (hn : PointAdditionNatural X J)
    (M : AbelianBadPlaces.GoodModelGeneric L (nativeOfNaturalPointGroups X J hn).toGrp)
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (iV : 𝓞 L →+* v.valuationSubring)
    (hiV : ∀ z : 𝓞 L, algebraMap v.valuationSubring F (iV z) = algebraMap L F (z : L))
    (ha : IsUnit (iV M.a))
    [Algebra F Ω] [IsGalois F Ω]
    {Θ : Type*} [LinearOrderedCommGroupWithZero Θ]
    (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring
      (maximalIdeal v.valuationSubring)]
    {Y : Scheme} {f : Y ⟶ Spec (.of v.valuationSubring)}
    (LB : RelativeGroupLaw v.valuationSubring f) (hc : LB.IsCommutative)
    (mark : (Over.pullback (Spec.algebraMap L F)).mapCommGrp.obj
        (nativeOfNaturalPointGroups X J hn) ≅
      (Over.pullback (specGenericFibreInclusion v.valuationSubring
        F)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    (g : Ω ≃ₐ[F] Ω) (hg : henselianResidueAction v w g = 1)
    (n : ℕ) (hunit : IsUnit (n : v.valuationSubring))
    (x : (LB.genericFibre F).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion
        v.valuationSubring F) hc) Ω)
    (hx : n • x = 0) : g • x = x := by
  let Q := nativeOfNaturalPointGroups X J hn
  letI : GrpObj X := Q.grp
  letI : Algebra L Ω := ((algebraMap F Ω).comp (algebraMap L F)).toAlgebra
  letI : IsScalarTower L F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j := specGenericFibreInclusion v.valuationSubring F
  let b := Spec.algebraMap L F
  let G := overRelativeGroupLaw X J hn
  let hcG : G.IsCommutative := overRelativeGroupLaw_comm X J hn
  let D := markedModelAlgPointsEquiv (Ω := Ω) X J hn LB hc j b mark
  obtain ⟨y, rfl⟩ := D.surjective x
  have hy : n • y = 0 := by
    apply D.injective
    simpa only [map_nsmul, map_zero] using hx
  let e := furtherBaseChangeAlgPointsEquiv (F := F) (Ω := Ω) G hcG
  let T := Over.mk (Spec.algebraMap L Ω)
  letI := J T
  let p : G.AlgPoints hcG Ω ≃+ (T ⟶ X) :=
    { (RelativeGroupLaw.AlgPoints.equivPoint (L := G) (hc := hcG) (T := Ω)).trans
        (overPointEquiv X T) with map_add' := fun _ _ => rfl }
  have hnpy : n • p (e y) = 0 := by
    rw [← map_nsmul, ← map_nsmul, hy, map_zero, map_zero]
  have hpw (k : ℕ) : (p (e y)) ^ k = k • p (e y) := by
    induction k with
    | zero => rw [pow_zero, zero_nsmul, nativeOfNatural_one X J hn T]; rfl
    | succ k ih =>
        rw [pow_succ, nativeOfNatural_mul X J hn T, ih, succ_nsmul]
        first | rfl | exact add_comm _ _
  have hpy : (p (e y)) ^ n = 1 := by
    rw [hpw, hnpy, nativeOfNatural_one X J hn T]; rfl
  obtain ⟨hs, hpfix⟩ := alpoge_valued_inertia_fixes_native_torsion M (algebraMap L F) v iV hiV ha w g hg n hunit
    (p (e y)) hpy
  have hp : p ((g.restrictScalars L) • e y) =
      Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) hs ≫ p (e y) := by
    apply Over.OverMorphism.ext
    exact RelativeGroupLaw.AlgPoints.toPoint_smul_coe (g.restrictScalars L) (e y)
  have hyFix : g • y = y := by
    apply e.injective
    apply p.injective
    change p (furtherBaseChangeAlgPointsEquiv (F := F) (Ω := Ω) G hcG (g • y)) = p (e y)
    rw [furtherBaseChangeAlgPointsEquiv_smul, hp, hpfix]
  change g • D y = D y
  rw [← markedModelAlgPointsEquiv_smul, hyFix]
end
end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoAlpogeValuedMarkedInertiaDraft

section Src_DotTwoDirectDoubleFixedDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian

namespace DotTwoMerel

universe u
noncomputable section
section Abstract
variable {K B F Ω : Type u} [Field K] [Field B] [Field F] [Field Ω]
  [Algebra K B] [Algebra B F] [Algebra K F] [Algebra F Ω]
  [Algebra B Ω] [Algebra K Ω] [IsScalarTower K B Ω] [IsScalarTower B F Ω] [IsScalarTower K F Ω]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
variable (G : RelativeGroupLaw K f) (hc : G.IsCommutative)

theorem directBaseChange_torsion_fixed_of_double
    (n : ℕ) (hDouble : ∀ (g : Ω ≃ₐ[F] Ω) (y : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange (Spec.algebraMap B F) (RelativeGroupLaw.baseChange (Spec.algebraMap K B) G)) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap B F) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K B) hc)) Ω)), n • y = 0 → g • y = y)
    (g : Ω ≃ₐ[F] Ω) (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange (Spec.algebraMap K F) G) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K F) hc) Ω)) (hx : n • x = 0) : g • x = x := by
  let e1 := furtherBaseChangeAlgPointsEquiv (F := F) (Ω := Ω) (RelativeGroupLaw.baseChange (Spec.algebraMap K B) G) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K B) hc)
  let e0 := furtherBaseChangeAlgPointsEquiv (F := B) (Ω := Ω) G hc
  let e := e1.trans e0
  let eD := furtherBaseChangeAlgPointsEquiv (F := F) (Ω := Ω) G hc
  obtain ⟨y, hy⟩ := e.surjective (eD x)
  have hxD : n • eD x = 0 := by rw [← map_nsmul, hx, map_zero]
  have hy0 : n • y = 0 := by
    apply e.injective
    simpa only [map_nsmul, map_zero, hy] using hxD
  have hyFix : g • y = y := hDouble g y hy0
  have he (z : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.baseChange (Spec.algebraMap B F) (RelativeGroupLaw.baseChange (Spec.algebraMap K B) G)) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap B F) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K B) hc)) Ω)) : e (g • z) = (g.restrictScalars K) • e z := by
    change e0 (e1 (g • z)) = (g.restrictScalars K) • e0 (e1 z)
    calc
      e0 (e1 (g • z)) = e0 ((g.restrictScalars B) • e1 z) :=
        congrArg e0 (furtherBaseChangeAlgPointsEquiv_smul (RelativeGroupLaw.baseChange (Spec.algebraMap K B) G) (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K B) hc) g z)
      _ = ((g.restrictScalars B).restrictScalars K) • e0 (e1 z) :=
        furtherBaseChangeAlgPointsEquiv_smul G hc (g.restrictScalars B) (e1 z)
      _ = (g.restrictScalars K) • e0 (e1 z) := rfl
  apply eD.injective
  calc
    eD (g • x) = (g.restrictScalars K) • eD x := furtherBaseChangeAlgPointsEquiv_smul G hc g x
    _ = (g.restrictScalars K) • e y := congrArg (fun z => (g.restrictScalars K) • z) hy.symm
    _ = e (g • y) := (he y).symm
    _ = eD x := by rw [hyFix, hy]
end Abstract

namespace EngineAConditionalDraft

theorem frozenLevel_completed_torsion_fixed
    {K F Ω : Type} [Field K] [CharZero K] [Field F] [Field Ω] [IsAlgClosed Ω]
    {X : Over (Spec (CommRingCat.of K))} [IsProper X.hom] [Smooth X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    (B : IntermediateField K (AlgebraicClosure K))
    [Algebra K F] [Algebra B F] [Algebra F Ω] [Algebra K Ω] [Algebra B Ω]
    [IsScalarTower K B Ω] [IsScalarTower B F Ω] [IsScalarTower K F Ω]
    (v : geomBase K ⟶ numberLevel B)
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap B (AlgebraicClosure K))))
    (m : ℕ+) (hfixed : LevelFixed J v (m : ℕ))
    (g : Ω ≃ₐ[F] Ω)
    (x : ((overRelativeGroupLaw X J hn).baseChange (Spec.algebraMap K F)).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K F)
        (overRelativeGroupLaw_comm X J hn)) Ω)
    (hx : (m : ℕ) • x = 0) : g • x = x := by
  letI : IsAlgClosure B (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  let G := overRelativeGroupLaw X J hn
  let hc : G.IsCommutative := overRelativeGroupLaw_comm X J hn
  let GB := G.baseChange (Spec.algebraMap K B)
  let hcB : GB.IsCommutative := RelativeGroupLaw.IsCommutative.baseChange (Spec.algebraMap K B) hc
  have hm : IsUnit ((m : ℕ) : B) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt m.pos))
  refine directBaseChange_torsion_fixed_of_double (B := B) G hc (m : ℕ) ?_ g x hx
  exact furtherBaseChange_torsion_fixed_of_geometric_level (F := F) (C := AlgebraicClosure K)
    GB hcB m hm (frozenLevel_geometric_torsion_fixed J hn B v hv (m : ℕ) hfixed)

end EngineAConditionalDraft
end
end DotTwoMerel

end Src_DotTwoDirectDoubleFixedDraft

section Src_DotTwoEngineAProperIdentityReceiverDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj NumberField BigOperators TensorProduct

namespace DotTwoMerel.EngineAProperIdentityReceiverDraft
noncomputable section

open EngineAConditionalDraft ProperNativeResidueReceiverDraft

def FrozenHasSubgroup {K : Type} [Field K] (X : Over (Spec (CommRingCat.of K)))
    (J : ∀ T : Over (Spec (CommRingCat.of K)), AddCommGroup (T ⟶ X)) (g : ℕ) : Prop :=
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := J q
    let sub := ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
      ∃ (Y : O) (p : H Y q) (i : H Y X),
        AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
        AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
        (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
        ∀ (T : O) (t : H T q),
          letI := J T
          ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
    sub

def FrozenEndRank {K : Type} [Field K] (X : Over (Spec (CommRingCat.of K)))
    (J : ∀ T : Over (Spec (CommRingCat.of K)), AddCommGroup (T ⟶ X)) (g : ℕ) : Prop :=
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := J q
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (J T).toAdd x y) =
          @Add.add _ (J T).toAdd (f T p x) (f T p y)
    let independent := fun r : ℕ =>
      ∃ F : Fin r → E q, (∀ i, lin q (F i)) ∧
        ∀ c : Fin r → ℤ, (∀ (T : O) (p : H T q) (x : H T X),
          letI := J T
          (∑ i, c i • F i T p x) = 0) → ∀ i, c i = 0
    ∀ j : ℕ, independent j ↔ j ≤ 2*g

def HasProperNativeResidueIdentity {R : Type} [CommRing R] [IsLocalRing R]
    (N : CommGrp (Over (Spec (CommRingCat.of R)))) : Prop :=
  let G := (Over.pullback (residueMap R)).mapCommGrp.obj N
  ∃ (H : CommGrp (Over (Spec (CommRingCat.of (IsLocalRing.ResidueField R))))) (i : H ⟶ G),
    IsOpenImmersion i.hom.hom.hom.left ∧
    Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint G) ∧ IsProper H.X.hom

def MarkedLevelProperIdentityForFrozen : Prop :=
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
      ∀ (C : NumberFieldCompletedDVR L P p),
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

theorem engineA_of_markedLevelProperIdentityForFrozen (hpLocal : MarkedLevelProperIdentityForFrozen) :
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
  obtain ⟨C⟩ := exists_numberFieldCompletedDVR P p hp hpP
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
      p hp23 P hpP C Y f LB hc hN mark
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
end DotTwoMerel.EngineAProperIdentityReceiverDraft

end Src_DotTwoEngineAProperIdentityReceiverDraft

section Src_DotTwoHenselianRelativeLawResidueRetagDraft

open AlgebraicGeometry CategoryTheory IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring
open DotTwoMerel.NativeLawRoundTripDraft
open scoped CategoryTheory.MonObj

namespace DotTwoMerel

noncomputable section

private theorem exists_henselianFiniteResidueRetag_of_law_eq
    {K Ω : Type} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (A : CommGrp (Over (Spec (CommRingCat.of v.valuationSubring))))
    (L : RelativeGroupLaw v.valuationSubring A.X.hom) (hc : L.IsCommutative)
    (h : L = relativeGroupLawOfBundledCommGrp A) (F : Ω ≃ₐ[K] Ω) :
    let R := v.valuationSubring
    let S := w.valuationSubring
    let r := Spec.map (CommRingCat.ofHom (residue R))
    let b := Spec.map (CommRingCat.ofHom (residue S)) ≫ Spec.algebraMap R S
    let G := (Over.pullback r).mapCommGrp.obj A
    let t := finiteFieldTestObj (ResidueField R) (ResidueField S)
    ∃ p : RelativeTestPoints L hc b ≃+ Additive (t ⟶ G.X),
      p.toAddMonoidHom.comp (henselianResidueTestAction v w L hc F) =
        (finiteFieldCoeffPointAction G (henselianResidueAction v w F).toAlgHom).comp
          p.toAddMonoidHom := by
  subst L
  exact exists_henselianFiniteResidueRetag v w A F

theorem exists_henselianRelativeLawFiniteResidueRetag
    {K Ω : Type} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    {X : Scheme} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
    (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative) (F : Ω ≃ₐ[K] Ω) :
    let R := v.valuationSubring
    let S := w.valuationSubring
    let r := Spec.map (CommRingCat.ofHom (residue R))
    let b := Spec.map (CommRingCat.ofHom (residue S)) ≫ Spec.algebraMap R S
    let G := (Over.pullback r).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw L hc)
    let t := finiteFieldTestObj (ResidueField R) (ResidueField S)
    ∃ p : RelativeTestPoints L hc b ≃+ Additive (t ⟶ G.X),
      p.toAddMonoidHom.comp (henselianResidueTestAction v w L hc F) =
        (finiteFieldCoeffPointAction G (henselianResidueAction v w F).toAlgHom).comp
          p.toAddMonoidHom := by
  exact exists_henselianFiniteResidueRetag_of_law_eq v w (RelativeNativeMarkDraft.nativeOfLaw L hc)
    L hc (nativeOfLaw_relative_roundtrip L hc).symm F

end

end DotTwoMerel

end Src_DotTwoHenselianRelativeLawResidueRetagDraft

section Src_DotTwoMarkedFiniteIdentityFixedDetDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra
open scoped TensorProduct CategoryTheory.MonObj

namespace DotTwoMerel.MarkedFiniteIdentityFixedDetDraft
noncomputable section

open EngineAConditionalDraft MarkedChevalleyActionDraft
open MarkedFiniteIdentityChevalleyDraft MarkedFixedDetProperDraft MarkedProperPowerImageDraft

theorem finiteFieldIdentity_coeffTateDet_eq
    {k L : Type} [Field k] [Field L] [Algebra k L] {H G : CG k}
    (i : H ⟶ G) [IsOpenImmersion i.hom.hom.hom.left] [IsClosedImmersion i.hom.hom.hom.left]
    [GeometricallyConnected H.X.hom] [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (σ : L →ₐ[k] L) (ℓ : ℕ) [Fact ℓ.Prime] :
    finiteFieldCoeffTateDet H σ ℓ = finiteFieldCoeffTateDet G σ ℓ := by
  obtain ⟨E, -, hc⟩ := exists_finiteFieldIdentityTateEquiv (L := L) i ℓ σ
  let A := TateModule.map ℓ (finiteFieldCoeffPointAction (k := k) (L := L) H σ)
  let B := TateModule.map ℓ (finiteFieldCoeffPointAction (k := k) (L := L) G σ)
  have hAB : E.toLinearMap.comp A = B.comp E.toLinearMap := hc
  let E' := E.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  let A' := A.baseChange ℚ_[ℓ]
  let B' := B.baseChange ℚ_[ℓ]
  have hAB' : E'.toLinearMap.comp A' = B'.comp E'.toLinearMap := by
    simpa only [E', A', B', LinearMap.baseChange_comp, LinearEquiv.coe_baseChange] using
      congrArg (LinearMap.baseChange ℚ_[ℓ]) hAB
  have hconj : B' = E'.toLinearMap ∘ₗ A' ∘ₗ E'.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hAB' (E'.symm x)
    change E' (A' (E'.symm x)) = B' (E' (E'.symm x)) at hx
    rw [E'.apply_symm_apply] at hx
    exact hx.symm
  change LinearMap.det A' = LinearMap.det B'
  exact ((congrArg LinearMap.det hconj).trans (LinearMap.det_conj A' E')).symm

theorem exists_proper_marked_identity_of_rational_fixed_det
    {R Q K L : Type} [CommRing R] [IsLocalRing R] [Field Q] [Field K] [Field L]
    [Algebra (IsLocalRing.ResidueField R) L] [IsAlgClosure (IsLocalRing.ResidueField R) L]
    [Fintype (IsLocalRing.ResidueField R)]
    {Y X : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)} {fX : X ⟶ Spec (CommRingCat.of Q)}
    [Smooth f] [IsSeparated f] [QuasiCompact f] [Smooth fX]
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative) (LX : RelativeGroupLaw Q fX)
    (j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Q))
    (mark : pullback f j ≅ pullback fX b)
    (g : ℕ) (hg : 0 < g) (hx : topologicalKrullDim X = g)
    (p ℓ : ℕ) [CharP (IsLocalRing.ResidueField R) p] [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ)
    {S D : Type} [Ring S] [DivisionRing D] [Algebra ℚ D]
    (a : S → End (geometricSpecial (RelativeNativeMarkDraft.nativeOfLaw LB hc)))
    (ha1 : a 1 = 1) (ham : ∀ x y, a (x * y) = a x * a y)
    (haa : ∀ x y, a (x + y) = nativeGroupEndProduct (a x) (a y))
    (eD : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g)
    (σ : L →ₐ[IsLocalRing.ResidueField R] L)
    (hσ : ∀ z : L, σ z = z ^ Fintype.card (IsLocalRing.ResidueField R))
    (r : ℕ) (hr : r = 2 * g)
    (hdet : let G₀ := (Over.pullback (residueMap R)).mapCommGrp.obj
              (RelativeNativeMarkDraft.nativeOfLaw LB hc)
      finiteFieldCoeffTateDet G₀ σ ℓ ^ 2 =
        (Fintype.card (IsLocalRing.ResidueField R) : ℚ_[ℓ]) ^ r) :
    let G₀ := (Over.pullback (residueMap R)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc)
    ∃ (H₀ : CG (IsLocalRing.ResidueField R)) (i₀ : H₀ ⟶ G₀),
      IsOpenImmersion i₀.hom.hom.hom.left ∧
      Set.range i₀.hom.hom.hom.left = connectedComponent (groupIdentityPoint G₀) ∧
      IsProper H₀.X.hom := by
  intro G₀
  let k := IsLocalRing.ResidueField R
  let Kbar := AlgebraicClosure k
  let Gbar := geometricSpecial (RelativeNativeMarkDraft.nativeOfLaw LB hc)
  let q := geometricResidueMap R
  let _ : CharP Kbar p := charP_of_injective_algebraMap (algebraMap k Kbar).injective p
  let _ : QuasiCompact G₀.X.hom := inferInstanceAs (QuasiCompact (pullback.snd f (residueMap R)))
  let _ : LocallyOfFiniteType G₀.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (residueMap R)))
  obtain ⟨H₀, i₀, ho₀, hc₀, hs₀, hsep₀, hqc₀, hg₀, hr₀, ho, _, hrange, hDim, hAlt⟩ :=
    exists_finite_marked_identity_with_geometric_chevalley LB hc LX j b mark g hx
  let _ : IsOpenImmersion i₀.hom.hom.hom.left := ho₀
  let _ : IsClosedImmersion i₀.hom.hom.hom.left := hc₀
  let _ : Smooth H₀.X.hom := hs₀
  let _ : IsSeparated H₀.X.hom := hsep₀
  let _ : QuasiCompact H₀.X.hom := hqc₀
  let _ : GeometricallyConnected H₀.X.hom := hg₀
  let i : geometricNative (K := Kbar) H₀ ⟶ Gbar := (Over.pullback q).mapCommGrp.map i₀
  let _ : IsOpenImmersion i.hom.hom.hom.left := ho
  have hid : finiteFieldCoeffTateDet H₀ σ ℓ ^ 2 = (Fintype.card k : ℚ_[ℓ]) ^ r := by
    rw [finiteFieldIdentity_coeffTateDet_eq i₀ σ ℓ]
    exact hdet
  exact ⟨H₀, i₀, ho₀, hr₀, proper_of_marked_rank_and_rational_fixed_det
    H₀ i hrange hAlt a p ℓ hpℓ ha1 ham haa eD hg hS hDim σ hσ hr hid⟩

end
end DotTwoMerel.MarkedFiniteIdentityFixedDetDraft

end Src_DotTwoMarkedFiniteIdentityFixedDetDraft

section Src_DotTwoMarkedFullTateGoodDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj TensorProduct

namespace DotTwoMerel.MarkedFullTateGoodDraft
noncomputable section

open EngineAConditionalDraft MarkedChevalleyActionDraft ActualAffineCoordinatesDraft
open MarkedAffineTorsionDraft MarkedFiniteIdentityChevalleyDraft
open ChevalleyProperPowerImageDraft NativePowerImageRankContradictionDraft

theorem exists_proper_marked_identity_of_full_specialization
    {R Q K L A : Type} [CommRing R] [IsLocalRing R] [Field Q] [Field K] [Field L]
    [Algebra (IsLocalRing.ResidueField R) L] [IsAlgClosure (IsLocalRing.ResidueField R) L]
    [Fintype (IsLocalRing.ResidueField R)] [AddCommGroup A]
    {Y X : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)} {fX : X ⟶ Spec (CommRingCat.of Q)}
    [Smooth f] [IsSeparated f] [QuasiCompact f] [Smooth fX]
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative) (LX : RelativeGroupLaw Q fX)
    (j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Q))
    (mark : pullback f j ≅ pullback fX b)
    (g : ℕ) (hg : 0 < g) (hx : topologicalKrullDim X = g)
    (p ℓ : ℕ) [CharP (IsLocalRing.ResidueField R) p] [Fact p.Prime] [Fact ℓ.Prime]
    (hpℓ : p ≠ ℓ)
    (bA : Module.Basis (Fin (2 * g)) ℤ_[ℓ] (TateModule ℓ A))
    (eFull : TateModule ℓ A ≃ₗ[ℤ_[ℓ]] TateModule ℓ
      (Additive (finiteFieldTestObj (IsLocalRing.ResidueField R) L ⟶
        ((Over.pullback (residueMap R)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc)).X)))
    {S D : Type} [Ring S] [DivisionRing D] [Algebra ℚ D]
    (a : S → End (geometricSpecial (RelativeNativeMarkDraft.nativeOfLaw LB hc)))
    (ha1 : a 1 = 1) (ham : ∀ x y, a (x * y) = a x * a y)
    (haa : ∀ x y, a (x + y) = nativeGroupEndProduct (a x) (a y))
    (eD : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g) :
    let G₀ := (Over.pullback (residueMap R)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc)
    ∃ (H₀ : MarkedChevalleyActionDraft.CG (IsLocalRing.ResidueField R)) (i₀ : H₀ ⟶ G₀),
      IsOpenImmersion i₀.hom.hom.hom.left ∧
      Set.range i₀.hom.hom.hom.left = connectedComponent (groupIdentityPoint G₀) ∧
      IsProper H₀.X.hom := by
  intro G₀
  let k := IsLocalRing.ResidueField R
  let Kbar := AlgebraicClosure k
  let Gbar := geometricSpecial (RelativeNativeMarkDraft.nativeOfLaw LB hc)
  let q := geometricResidueMap R
  let _ : CharP Kbar p := charP_of_injective_algebraMap (algebraMap k Kbar).injective p
  let _ : QuasiCompact G₀.X.hom :=
    inferInstanceAs (QuasiCompact (pullback.snd f (residueMap R)))
  let _ : LocallyOfFiniteType G₀.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (residueMap R)))
  obtain ⟨H₀, i₀, ho₀, hc₀, hs₀, hsep₀, hqc₀, hg₀, hr₀, ho, _, hr, hDim, hAlt⟩ :=
    exists_finite_marked_identity_with_geometric_chevalley LB hc LX j b mark g hx
  refine ⟨H₀, i₀, ho₀, hr₀, ?_⟩
  rcases hAlt with hp₀ | hE
  · exact hp₀
  · exfalso
    obtain ⟨E⟩ := hE
    let _ : IsOpenImmersion i₀.hom.hom.hom.left := ho₀
    let _ : IsClosedImmersion i₀.hom.hom.hom.left := hc₀
    let _ : Smooth H₀.X.hom := hs₀
    let _ : IsSeparated H₀.X.hom := hsep₀
    let _ : QuasiCompact H₀.X.hom := hqc₀
    let _ : GeometricallyConnected H₀.X.hom := hg₀
    let Hbar := (Over.pullback q).mapCommGrp.obj H₀
    let i : Hbar ⟶ Gbar := (Over.pullback q).mapCommGrp.map i₀
    let _ : IsOpenImmersion i.hom.hom.hom.left := ho
    obtain ⟨C⟩ := exists_actual_affine_coordinates E.affine E.affine_isAffine
    obtain ⟨m, hm⟩ := markedAffinePower_eq_unit_of_frozen_end_rank E C i hr a p
      ha1 ham haa eD hg hS hDim
    obtain ⟨P, u, v, hvu, hv, hp, hs, hgc, hPdim⟩ :=
      exists_proper_power_image_of_killed_affine (K := Kbar) H₀ E (p ^ m) hm
    let _ : IsClosedImmersion v.hom.hom.hom.left := hv
    let _ : IsProper P.X.hom := hp
    let _ : Smooth P.X.hom := hs
    let _ : GeometricallyConnected P.X.hom := hgc
    let y := groupIdentityPoint P
    let _ : Nonempty P.X.left := ⟨y⟩
    let _ : ConnectedSpace P.X.left :=
      GeometricallyConnected.connectedSpace_of_subsingleton (f := P.X.hom)
    obtain ⟨d, hd⟩ :=
      (relativeGroupLawOfBundledCommGrp P).exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
    let _ : SmoothOfRelativeDimension d P.X.hom := hd
    have hPd : topologicalKrullDim P.X.left = (d : WithBot ℕ∞) :=
      le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le P.X.hom d)
        (SmoothOfRelativeDimension.le_topologicalKrullDim P.X.hom d)
    have hsml : (d : WithBot ℕ∞) < (g : WithBot ℕ∞) := by
      rw [← hPd]
      exact hPdim.trans_lt (E.quotientDim_lt hDim)
    have hsml' : d < g := by exact_mod_cast hsml
    obtain ⟨ei, -, -⟩ := exists_finiteFieldIdentityTateEquiv (L := L) i₀ ℓ (AlgHom.id k L)
    exact no_strict_proper_native_power_image_of_full_specialization p ℓ m hpℓ u v hvu
      (eFull.trans ei.symm) bA hPd hsml' y

end
end DotTwoMerel.MarkedFullTateGoodDraft

end Src_DotTwoMarkedFullTateGoodDraft

section Src_DotTwoMarkedGlobalTateCoeffDraft

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
namespace DotTwoMerel.EngineAConditionalDraft
noncomputable section
section GlobalLocal
variable {K F C Ω R : Type} [Field K] [CharZero K] [Field F] [Field C] [IsAlgClosed C]
variable [Field Ω] [CommRing R] [Algebra K F] [Algebra K C] [Algebra K Ω] [Algebra F Ω]
variable [IsScalarTower K F Ω] [Algebra R F]
variable (X : Over (Spec (.of K))) [IsProper X.hom] [Smooth X.hom]
variable (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
variable {Y : Scheme} {f : Y ⟶ Spec (.of R)}
variable (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
variable (mark : (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn) ≅
  (Over.pullback (specGenericFibreInclusion R F)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc))
variable (ℓ : ℕ) [Fact ℓ.Prime] (ι : C →ₐ[K] Ω)

def markedGlobalTateEquiv : TateModule ℓ (RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) C) ≃ₗ[ℤ_[ℓ]] TateModule ℓ (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre F LB) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R F) hc) Ω) :=
  (geomTateCoeffEquiv (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) ℓ ι).trans
    (TateModule.congr ℓ ((furtherBaseChangeAlgPointsEquiv (F := F) (Ω := Ω) (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn)).symm.trans
      (markedModelAlgPointsEquiv (Ω := Ω) X J hn LB hc (specGenericFibreInclusion R F) (Spec.algebraMap K F) mark)))

theorem markedGlobalTateEquiv_intertwines (σ : C ≃ₐ[K] C) (g : Ω ≃ₐ[F] Ω)
    (hι : ι.comp σ.toAlgHom = (g.restrictScalars K).toAlgHom.comp ι) (x : TateModule ℓ (RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) C)) :
    markedGlobalTateEquiv X J hn LB hc mark ℓ ι (nativeTateAction ℓ (C ≃ₐ[K] C) (RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) C) σ x) =
      nativeTateAction ℓ (Ω ≃ₐ[F] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre F LB) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R F) hc) Ω) g (markedGlobalTateEquiv X J hn LB hc mark ℓ ι x) := by
  let a := furtherBaseChangeAlgPointsEquiv (F := F) (Ω := Ω) (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn)
  let m := markedModelAlgPointsEquiv (Ω := Ω) X J hn LB hc (specGenericFibreInclusion R F) (Spec.algebraMap K F) mark
  let Q := a.symm.trans m
  have h₁ (y : RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) Ω) :
      a.symm ((g.restrictScalars K) • y) = g • a.symm y := by
    apply a.injective
    change a (a.symm ((g.restrictScalars K) • y)) = a (g • a.symm y)
    rw [a.apply_symm_apply]
    have h := furtherBaseChangeAlgPointsEquiv_smul (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) g (a.symm y)
    change a (g • a.symm y) = (g.restrictScalars K) • a (a.symm y) at h
    rw [h, a.apply_symm_apply]
  have h₂ (y : RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) Ω) : Q ((g.restrictScalars K) • y) = g • Q y := by
    change m (a.symm ((g.restrictScalars K) • y)) = g • m (a.symm y)
    rw [h₁]
    exact markedModelAlgPointsEquiv_smul X J hn LB hc (specGenericFibreInclusion R F) (Spec.algebraMap K F) mark g (a.symm y)
  have h₀ (z : (RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) C)) : RelativeGroupLaw.AlgPoints.map ι (σ • z) =
      (g.restrictScalars K) • RelativeGroupLaw.AlgPoints.map ι z := by
    change ((RelativeGroupLaw.AlgPoints.map ι).comp
      (RelativeGroupLaw.AlgPoints.map σ.toAlgHom)) z =
      ((RelativeGroupLaw.AlgPoints.map (g.restrictScalars K).toAlgHom).comp
        (RelativeGroupLaw.AlgPoints.map ι)) z
    rw [← RelativeGroupLaw.AlgPoints.map_comp, ← RelativeGroupLaw.AlgPoints.map_comp, hι]
  apply Subtype.ext
  funext n
  change Q (RelativeGroupLaw.AlgPoints.map ι (σ • (x : ℕ → (RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) C)) n)) =
    g • Q (RelativeGroupLaw.AlgPoints.map ι ((x : ℕ → (RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) C)) n))
  exact (congrArg Q (h₀ _)).trans (h₂ _)

include mark in
theorem markedGlobalTate_det_eq_local (σ : C ≃ₐ[K] C) (g : Ω ≃ₐ[F] Ω)
    (hι : ι.comp σ.toAlgHom = (g.restrictScalars K).toAlgHom.comp ι) :
    LinearMap.det (nativeTateAction ℓ (C ≃ₐ[K] C) (RelativeGroupLaw.AlgPoints (overRelativeGroupLaw X J hn) (overRelativeGroupLaw_comm X J hn) C) σ) =
      LinearMap.det (nativeTateAction ℓ (Ω ≃ₐ[F] Ω) (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre F LB) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R F) hc) Ω) g) :=
  det_of_tate_intertwiner (markedGlobalTateEquiv X J hn LB hc mark ℓ ι) _ _
    (markedGlobalTateEquiv_intertwines X J hn LB hc mark ℓ ι σ g hι)
end GlobalLocal
end
end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoMarkedGlobalTateCoeffDraft

section Src_DotTwoMarkedModelTorsionRankDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
namespace DotTwoMerel.EngineAConditionalDraft

open DotTwoMerel.CharZeroRank

theorem markedNeron_natCard_generic_torsion
    {K R F Ω : Type} [Field K] [CharZero K] [CommRing R] [Field F] [Algebra R F]
    [Algebra K F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {X : Over (Spec (.of K))} [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    (J : ∀ T, AddCommGroup (T ⟶ X)) (hn : PointAdditionNatural X J)
    {g : ℕ} (hdim : topologicalKrullDim X.left = g)
    {Y : Scheme} {f : Y ⟶ Spec (.of R)}
    (LB : RelativeGroupLaw R f) (hc : LB.IsCommutative)
    (mark : (Over.pullback (Spec.algebraMap K F)).mapCommGrp.obj (nativeOfNaturalPointGroups X J hn) ≅
      (Over.pullback (specGenericFibreInclusion R F)).mapCommGrp.obj (RelativeNativeMarkDraft.nativeOfLaw LB hc))
    (n : ℕ) (hnz : n ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ ((LB.genericFibre F).AlgPoints
      (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion R F) hc) Ω) (n : ℤ)) =
      n ^ (2*g) := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let b := Spec.algebraMap K F
  let j := specGenericFibreInclusion R F
  let G := overRelativeGroupLaw X J hn
  let hcG : G.IsCommutative := overRelativeGroupLaw_comm X J hn
  obtain ⟨d, hd⟩ := model_field_baseChange_dimensions G
  let idK : Spec (.of K) ⟶ Spec (.of K) := 𝟙 _
  letI : IsIso idK := inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
  let e₀ : pullback X.hom idK ≅ X.left := asIso (pullback.fst X.hom idK)
  have h0 : topologicalKrullDim ↥(pullback X.hom idK : Scheme) = g :=
    (IsHomeomorph.topologicalKrullDim_eq _ e₀.hom.homeomorph.isHomeomorph).trans hdim
  have hF : topologicalKrullDim ↥(pullback X.hom b : Scheme) = g :=
    (hd F b).trans ((hd K idK).symm.trans h0)
  letI : IsProper (pullback.snd X.hom b) := inferInstance
  letI : Smooth (pullback.snd X.hom b) := inferInstance
  letI : GeometricallyConnected (pullback.snd X.hom b) := inferInstance
  have hSrc := charZero_natCard_native_torsion_of_isAlgClosure (Ω := Ω)
    (G.baseChange b) (RelativeGroupLaw.IsCommutative.baseChange b hcG) hF n
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hnz))
  let e := markedModelAlgPointsEquiv (Ω := Ω) X J hn LB hc j b mark
  exact (natCard_torsionBy_congr e n).symm.trans hSrc

end DotTwoMerel.EngineAConditionalDraft

end Src_DotTwoMarkedModelTorsionRankDraft

section Src_DotTwoNativeInertiaFixedIntegralSpecializationDraft

open AlgebraicGeometry CategoryTheory IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

universe u v

noncomputable section

theorem tateCongr_comp_map_of_square {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (ℓ : ℕ) [Fact ℓ.Prime] (p : A ≃+ B) (a : A →+ A) (b : B →+ B)
    (h : p.toAddMonoidHom.comp a = b.comp p.toAddMonoidHom) :
    (TateModule.congr ℓ p).toLinearMap.comp (TateModule.map ℓ a) =
      (TateModule.map ℓ b).comp (TateModule.congr ℓ p).toLinearMap := by
  apply LinearMap.ext
  exact tateMap_naturality_apply ℓ p.toAddMonoidHom a b h

section NativeFixedAction

variable {K Ω : Type u} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
variable (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
variable [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of v.valuationSubring)}
variable (L : RelativeGroupLaw v.valuationSubring f) (hc : L.IsCommutative)


theorem nativeGenericInertiaFixed_smul_mem (σ : Ω ≃ₐ[K] Ω) (x : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω)) (hx : x ∈ (nativeGenericInertiaFixedPointSubgroup v w L hc)) : σ • x ∈ (nativeGenericInertiaFixedPointSubgroup v w L hc) := by
  intro τ
  let δ := σ⁻¹ * τ.1 * σ
  have hδ : δ ∈ (MonoidHom.ker (henselianResidueAction v w)) := by
    have hτ := MonoidHom.mem_ker.mp τ.2
    apply MonoidHom.mem_ker.mpr
    simp [δ, hτ]
  have hfix : δ • x = x := hx ⟨δ, hδ⟩
  change τ.1 • (σ • x) = σ • x
  calc
    _ = (τ.1 * σ) • x := (mul_smul _ _ _).symm
    _ = (σ * δ) • x := by simp [δ, ← mul_assoc]
    _ = σ • (δ • x) := mul_smul _ _ _
    _ = _ := congrArg (fun y : (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) => σ • y) hfix

abbrev nativeGenericInertiaFixedPointAction (σ : Ω ≃ₐ[K] Ω) : (nativeGenericInertiaFixedPointSubgroup v w L hc) →+ (nativeGenericInertiaFixedPointSubgroup v w L hc) :=
  stablePointSubgroupEnd (nativeGenericInertiaFixedPointSubgroup v w L hc) (DistribSMul.toAddMonoidHom (RelativeGroupLaw.AlgPoints (RelativeGroupLaw.genericFibre K L) (RelativeGroupLaw.IsCommutative.baseChange (specGenericFibreInclusion v.valuationSubring K) hc) Ω) σ)
    (nativeGenericInertiaFixed_smul_mem v w L hc σ)

abbrev henselianGenericInertiaFixedPointAction (σ : Ω ≃ₐ[K] Ω) : (henselianInertiaFixedTestPoints v w L hc) →+ (henselianInertiaFixedTestPoints v w L hc) :=
  stablePointSubgroupEnd (henselianInertiaFixedTestPoints v w L hc) (henselianGenericTestAction v w L hc σ)
    (henselianGenericTestAction_maps_fixed v w L hc σ)

theorem nativeGenericInertiaFixedAddEquiv_action (σ : Ω ≃ₐ[K] Ω) :
    (nativeGenericInertiaFixedAddEquiv v w L hc).toAddMonoidHom.comp
        (nativeGenericInertiaFixedPointAction v w L hc σ) =
      (henselianGenericInertiaFixedPointAction v w L hc σ).comp
        (nativeGenericInertiaFixedAddEquiv v w L hc).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact nativeGenericTestPointAddEquiv_smul v w L hc σ x.1

end NativeFixedAction

theorem exists_nativeInertiaFixedTateSpecializationEquiv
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
    let r := Spec.map (CommRingCat.ofHom (residue w.valuationSubring))
    ∃ e : TateModule ℓ (nativeGenericInertiaFixedPointSubgroup v w L hc) ≃ₗ[ℤ_[ℓ]]
        TateModule ℓ (RelativeTestPoints L hc (r ≫ t)),
      ∀ σ : Ω ≃ₐ[K] Ω,
        e.toLinearMap.comp (TateModule.map ℓ (nativeGenericInertiaFixedPointAction v w L hc σ)) =
          (TateModule.map ℓ (henselianResidueTestAction v w L hc σ)).comp e.toLinearMap := by
  intro t r
  obtain ⟨e, _, he⟩ := exists_neronInertiaFixedTateSpecializationEquiv v w L hc hN ℓ hℓ
  let p := nativeGenericInertiaFixedAddEquiv v w L hc
  let q := TateModule.congr ℓ p
  refine ⟨q.trans e, ?_⟩
  intro σ
  let a := nativeGenericInertiaFixedPointAction v w L hc σ
  let b := henselianGenericInertiaFixedPointAction v w L hc σ
  let c := henselianResidueTestAction v w L hc σ
  have hab := tateCongr_comp_map_of_square ℓ p a b (nativeGenericInertiaFixedAddEquiv_action v w L hc σ)
  have hbc : e.toLinearMap.comp (TateModule.map ℓ b) = (TateModule.map ℓ c).comp e.toLinearMap := he σ
  apply LinearMap.ext
  intro x
  change e (q (TateModule.map ℓ a x)) = TateModule.map ℓ c (e (q x))
  calc
    _ = e (TateModule.map ℓ b (q x)) := congrArg e (DFunLike.congr_fun hab x)
    _ = _ := DFunLike.congr_fun hbc (q x)

end
end DotTwoMerel

end Src_DotTwoNativeInertiaFixedIntegralSpecializationDraft

section Src_DotTwoPeerMerelAssemblyAB

open NumberField

namespace MerelMaximalWeilProof

theorem engineB_of_engineA (hA : EngineA) : EngineB := by
  classical
  intro K _ _ g hg S O H m pt AV X G hX hdim q sub hsub E lin independent hind L hL B v hv h3 h5 p hp
  have : FiniteDimensional K L := hL
  have : NumberField L := NumberField.of_module_finite K L
  have hp2 : 2 ≤ p := by
    rcases hp with rfl | rfl <;> norm_num
  obtain ⟨P, hPmax, hpP⟩ := exists_maximal_over L p hp2
  have : P.IsMaximal := hPmax
  obtain ⟨hpos, hle⟩ := card_quot_bounds L p (by omega) P hpP
  have : Finite (𝓞 L ⧸ P) := Nat.finite_of_card_ne_zero hpos.ne'
  obtain ⟨Y, J, hY, hdY, ρ, hρ⟩ :=
    hA K g hg X G hX hdim hsub hind L hL v hv h3 h5 p hp P hpP
  let iF : Fintype (𝓞 L ⧸ P) := Fintype.ofFinite _
  refine ⟨𝓞 L ⧸ P, Ideal.Quotient.field P, iF, ?_, Y, J, hY, hdY, ρ, hρ⟩
  exact (Nat.card_eq_fintype_card (α := 𝓞 L ⧸ P)).symm.trans_le hle

end MerelMaximalWeilProof

end Src_DotTwoPeerMerelAssemblyAB

section Src_DotTwoPeerMerelAssemblyBC

open CategoryTheory AlgebraicGeometry

namespace MerelMaximalWeilProof

theorem levelCount_pos (p r : ℕ) (hp : 2 ≤ p) : 0 < ∏ j : Fin r, (p ^ r - p ^ j.val) :=
  Finset.prod_pos fun j _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp j.isLt)

theorem level_degree_le {K : Type} [Field K] [NumberField K] (d a b : ℕ)
    (L₃ L₅ : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L₃] [FiniteDimensional K L₅]
    (hK : Module.finrank ℚ K ≤ d) (h3 : Module.finrank K L₃ ≤ a)
    (h5 : Module.finrank K L₅ ≤ b) :
    Module.finrank ℚ ↥(L₃ ⊔ L₅) ≤ d * a * b := by
  have h1 : Module.finrank ℚ K * Module.finrank K ↥(L₃ ⊔ L₅) = Module.finrank ℚ ↥(L₃ ⊔ L₅) :=
    Module.finrank_mul_finrank ℚ K ↥(L₃ ⊔ L₅)
  have h2 : Module.finrank K ↥(L₃ ⊔ L₅) ≤ Module.finrank K L₃ * Module.finrank K L₅ :=
    IntermediateField.finrank_sup_le L₃ L₅
  rw [← h1]
  calc Module.finrank ℚ K * Module.finrank K ↥(L₃ ⊔ L₅)
      ≤ d * (a * b) := Nat.mul_le_mul hK (h2.trans (Nat.mul_le_mul h3 h5))
    _ = d * a * b := (Nat.mul_assoc d a b).symm

theorem fixes_of_le {K : Type} [Field K] (M L : IntermediateField K (AlgebraicClosure K))
    (hML : M ≤ L)
    (h : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
    (v : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (hv : v.left = Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))))
    (w : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))))
    (hw : w.left = Spec.map (CommRingCat.ofHom (algebraMap M (AlgebraicClosure K))))
    (hh : h ≫ v = v) : h ≫ w = w := by
  let ι : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K M))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hML).toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => rfl)))
  have hw' : w = v ≫ ι := by
    apply Over.OverMorphism.ext
    change w.left = v.left ≫ Spec.map _
    rw [hw, hv, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => rfl))
  rw [hw', ← Category.assoc, hh]

theorem restrict_specialization {A B C : Type} (iA : AddCommGroup A) (iB : AddCommGroup B)
    (iC : AddCommGroup C) (res : A →+ B) (hres : Function.Injective res) (ρ : B →+ C) (p : ℕ)
    (hρ : ∀ x : B, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ x = 0 → x = 0) :
    ∀ x : A, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → (ρ.comp res) x = 0 → x = 0 := by
  intro x hx hcop h0
  have h1 : IsOfFinAddOrder (res x) := res.isOfFinAddOrder hx
  have h2 : addOrderOf (res x) = addOrderOf x := addOrderOf_injective res hres x
  have h3 : res x = 0 := hρ (res x) h1 (by rw [h2]; exact hcop) h0
  exact hres (h3.trans (map_zero res).symm)

theorem engineC_of_engineB (hB : EngineB) : EngineC := by
  classical
  intro g d hg hd C D K _ _ hK S O H m pt AV X G hX hdim q sub hsub E lin independent hind p hp
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hft : LocallyOfFiniteType X.hom := by
    have : IsProper X.hom := hX.1
    infer_instance
  have t3 := Conjectures.Erdos.MerelGeometricTorsion K g 3 hg (by norm_num) X G hX hdim
  have t5 := Conjectures.Erdos.MerelGeometricTorsion K g 5 hg (by norm_num) X G hX hdim
  obtain ⟨L₃, hL₃, -, hdvd₃, v₃, hv₃, hfix₃⟩ :=
    Conjectures.Erdos.MerelPrimeLevel K X G hft hX.2.2.2 3 (2*g) (by omega) t3
  obtain ⟨L₅, hL₅, -, hdvd₅, v₅, hv₅, hfix₅⟩ :=
    Conjectures.Erdos.MerelPrimeLevel K X G hft hX.2.2.2 5 (2*g) (by omega) t5
  have : FiniteDimensional K L₃ := hL₃
  have : FiniteDimensional K L₅ := hL₅
  have h3le : Module.finrank K L₃ ≤ C 3 :=
    Nat.le_of_dvd (levelCount_pos 3 (2*g) (by norm_num)) hdvd₃
  have h5le : Module.finrank K L₅ ≤ C 5 :=
    Nat.le_of_dvd (levelCount_pos 5 (2*g) (by norm_num)) hdvd₅
  have hdeg : Module.finrank ℚ ↥(L₃ ⊔ L₅) ≤ D :=
    level_degree_le d (C 3) (C 5) L₃ L₅ hK h3le h5le
  have hLfin : FiniteDimensional K ↥(L₃ ⊔ L₅) := IntermediateField.finiteDimensional_sup L₃ L₅
  let B : O := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K ↥(L₃ ⊔ L₅))))
  let v : q ⟶ B :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap ↥(L₃ ⊔ L₅) (AlgebraicClosure K)))) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => rfl)))
  obtain ⟨k, fk, ft, hck, Y, J, hY, hdY, ρ, hρ⟩ :=
    hB K g hg X G hX hdim hsub hind (L₃ ⊔ L₅) hLfin v rfl
      (fun h hh x hx =>
        hfix₃ h (fixes_of_le L₃ (L₃ ⊔ L₅) le_sup_left h v rfl v₃ hv₃ hh) x hx)
      (fun h hh x hx =>
        hfix₅ h (fixes_of_le L₅ (L₃ ⊔ L₅) le_sup_right h v rfl v₅ hv₅ hh) x hx)
      p hp
  have hp1 : 1 ≤ p := by
    rcases hp with rfl | rfl <;> norm_num
  let π : B ⟶ pt := Over.homMk (B.hom : B.left ⟶ pt.left) (Category.comp_id _)
  let iP : AddCommGroup (pt ⟶ X) := G pt
  let iB : AddCommGroup (B ⟶ X) := G B
  let res : (pt ⟶ X) →+ (B ⟶ X) := AddMonoidHom.mk' (fun x => π ≫ x) (hX.2.2.2 B pt π)
  have res_inj : Function.Injective res := by
    intro x y hxy
    apply Over.OverMorphism.ext
    exact Conjectures.Erdos.MerelPointInjection K ↥(L₃ ⊔ L₅) X.left
      (congrArg (fun z : B ⟶ X => z.left) hxy)
  exact ⟨k, fk, ft, hck.trans (Nat.pow_le_pow_right hp1 hdeg), Y, J, hY, hdY, ρ.comp res,
    restrict_specialization (G pt) (G B) (J _) res res_inj ρ p hρ⟩

end MerelMaximalWeilProof

end Src_DotTwoPeerMerelAssemblyBC

section Src_DotTwoPeerMerelAssemblyC

namespace MerelMaximalWeilProof

theorem torsion_card_le {A B₂ B₃ : Type} (iA : AddCommGroup A) (i₂ : AddCommGroup B₂)
    (i₃ : AddCommGroup B₃) (ρ₂ : A →+ B₂) (ρ₃ : A →+ B₃) (N₂ N₃ : ℕ)
    (h₂ : Set.encard (Set.univ : Set B₂) = (N₂ : ENat))
    (h₃ : Set.encard (Set.univ : Set B₃) = (N₃ : ENat))
    (j₂ : ∀ x : A, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) 2 → ρ₂ x = 0 → x = 0)
    (j₃ : ∀ x : A, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) 3 → ρ₃ x = 0 → x = 0) :
    Set.encard {x : A | IsOfFinAddOrder x} ≤ ((N₂ * N₃ : ℕ) : ENat) := by
  have f₂ : Finite B₂ := Set.finite_univ_iff.mp (Set.finite_of_encard_eq_coe h₂)
  have f₃ : Finite B₃ := Set.finite_univ_iff.mp (Set.finite_of_encard_eq_coe h₃)
  have c₂ : Nat.card B₂ = N₂ := by
    rw [Set.encard_univ, ENat.card_eq_coe_natCard] at h₂
    exact_mod_cast h₂
  have c₃ : Nat.card B₃ = N₃ := by
    rw [Set.encard_univ, ENat.card_eq_coe_natCard] at h₃
    exact_mod_cast h₃
  have h := Conjectures.Erdos.MerelTwoReductions A B₂ B₃ ρ₂ ρ₃ j₂ j₃
  rwa [c₂, c₃] at h

theorem frozen_of_engineC (hC : EngineC) : (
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
) := by
  classical
  intro g d hg hd C D W K _ _ hK S O H m pt AV X G hX hdim q sub hsub E lin independent hind
  obtain ⟨k₂, fk₂, ft₂, hc₂, Y₂, J₂, hY₂, hd₂, ρ₂, hρ₂⟩ :=
    hC g d hg hd K hK X G hX hdim hsub hind 2 (Or.inl rfl)
  obtain ⟨k₃, fk₃, ft₃, hc₃, Y₃, J₃, hY₃, hd₃, ρ₃, hρ₃⟩ :=
    hC g d hg hd K hK X G hX hdim hsub hind 3 (Or.inr rfl)
  obtain ⟨N₂, hN₂, hb₂, -⟩ :=
    @Conjectures.Erdos.MerelWeilPoints k₂ fk₂ ft₂ g hg Y₂ J₂ hY₂ hd₂
  obtain ⟨N₃, hN₃, hb₃, -⟩ :=
    @Conjectures.Erdos.MerelWeilPoints k₃ fk₃ ft₃ g hg Y₃ J₃ hY₃ hd₃
  have hT := torsion_card_le (G pt) (J₂ _) (J₃ _) ρ₂ ρ₃ N₂ N₃ hN₂ hN₃ hρ₂ hρ₃
  have hW : N₂ * N₃ ≤ W :=
    weil_product_le g D (Fintype.card k₂) (Fintype.card k₃) N₂ N₃ hc₂ hc₃ hb₂ hb₃
  exact hT.trans (by exact_mod_cast hW)

end MerelMaximalWeilProof

end Src_DotTwoPeerMerelAssemblyC
