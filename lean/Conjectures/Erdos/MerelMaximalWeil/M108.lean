import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Choose
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M051
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M072
import Conjectures.Erdos.MerelMaximalWeil.M079
import Conjectures.Erdos.MerelMaximalWeil.M083
import Conjectures.Erdos.MerelMaximalWeil.M085
import Conjectures.Erdos.MerelMaximalWeil.M103
import Conjectures.Erdos.MerelMaximalWeil.M104
import Conjectures.Erdos.MerelMaximalWeil.M107

section Src_DotTwoHenselianFrobeniusTestSquaresDraft

open AlgebraicGeometry CategoryTheory IsLocalRing
open GoodReductionJacobian NeronModelInfra
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

universe u

theorem relativeTestRestriction_commute {R : Type u} [CommRing R]
    {X T U : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (t : T ⟶ Spec (CommRingCat.of R)) (s : U ⟶ Spec (CommRingCat.of R))
    (j : U ⟶ T) (hj : j ≫ t = s) (a : T ⟶ T) (ha : a ≫ t = t)
    (b : U ⟶ U) (hb : b ≫ s = s) (h : b ≫ j = j ≫ a) :
    (relativeTestRestriction L hc t s j hj).comp (relativeTestRestriction L hc t t a ha) =
      (relativeTestRestriction L hc s s b hb).comp (relativeTestRestriction L hc t s j hj) := by
  apply AddMonoidHom.ext
  intro x
  change (relativeTestToPoint (((relativeTestRestriction L hc t s j hj).comp
    (relativeTestRestriction L hc t t a ha)) x)) =
    (relativeTestToPoint (((relativeTestRestriction L hc s s b hb).comp
      (relativeTestRestriction L hc t s j hj)) x))
  apply Subtype.ext
  change j ≫ a ≫ (relativeTestToPoint x).1 = b ≫ j ≫ (relativeTestToPoint x).1
  calc
    _ = (j ≫ a) ≫ (relativeTestToPoint x).1 := (Category.assoc _ _ _).symm
    _ = (b ≫ j) ≫ (relativeTestToPoint x).1 := congrArg (fun k => k ≫ (relativeTestToPoint x).1) h.symm
    _ = _ := Category.assoc _ _ _

def henselianValuationActionHom
    {K Ω : Type u} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (F : Ω ≃ₐ[K] Ω) : w.valuationSubring →+* w.valuationSubring :=
  MulSemiringAction.toRingHom (decompositionGroup K w.valuationSubring) w.valuationSubring
    (henselianGalToDecomposition v w F)

section ActualSquares

variable {K Ω : Type u} {Γ Θ : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
variable (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
variable [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
variable (F : Ω ≃ₐ[K] Ω)

theorem henselianValuationAction_over_base :
    Spec.map (CommRingCat.ofHom (henselianValuationActionHom v w F)) ≫
      Spec.algebraMap v.valuationSubring w.valuationSubring =
        Spec.algebraMap v.valuationSubring w.valuationSubring := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h : v.valuationSubring →+* w.valuationSubring =>
    Spec.map (CommRingCat.ofHom h)) (RingHom.ext fun x => Subtype.ext (F.commutes (x : K)))

theorem henselianValuationAction_generic_square :
    Spec.map (CommRingCat.ofHom F.toRingHom) ≫ Spec.algebraMap w.valuationSubring Ω =
      Spec.algebraMap w.valuationSubring Ω ≫
        Spec.map (CommRingCat.ofHom (henselianValuationActionHom v w F)) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h : w.valuationSubring →+* Ω => Spec.map (CommRingCat.ofHom h))
    (RingHom.ext fun _ => rfl)

theorem henselianValuationAction_residue_square :
    Spec.map (CommRingCat.ofHom (henselianResidueAction v w F).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (residue w.valuationSubring)) =
    Spec.map (CommRingCat.ofHom (residue w.valuationSubring)) ≫
      Spec.map (CommRingCat.ofHom (henselianValuationActionHom v w F)) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h : w.valuationSubring →+* ResidueField w.valuationSubring =>
    Spec.map (CommRingCat.ofHom h)) (RingHom.ext (henselianResidueAction_residue v w F))

end ActualSquares

end DotTwoMerel

end Src_DotTwoHenselianFrobeniusTestSquaresDraft

section Src_DotTwoHenselianNormalizationInertiaMatchDraft

open IsLocalRing EtaleFundamentalGroups.Inertia
open RamificationTheory.HilbertRamification.ValuationSubring

namespace DotTwoMerel

universe u v

private noncomputable local instance s4NIIA {A K L : Type*}
    [CommRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra.IsAlgebraic K L] :
    MulSemiringAction (L ≃ₐ[K] L) (integralClosure A L) :=
  normalizationInertiaImageAction A K L

theorem exists_originalNormalizationPrime_of_henselianValuation
    {K Ω : Type u} {Γ Θ : Type v} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Θ]
    (v : Valuation K Γ) (w : Valuation Ω Θ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)] :
    ∃ Q : Ideal (integralClosure v.valuationSubring Ω),
      Q.IsMaximal ∧ Q.LiesOver (maximalIdeal v.valuationSubring) ∧
      Q.inertia (Ω ≃ₐ[K] Ω) = (henselianResidueAction v w).ker := by
  let R := v.valuationSubring
  let V := w.valuationSubring
  haveI : R.valuation.HasExtension V.valuation := by
    apply Valuation.HasExtension.ofComapInteger
    ext a
    change V.valuation (algebraMap K Ω a) ≤ 1 ↔ R.valuation a ≤ 1
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]
    exact Valuation.HasExtension.val_map_le_one_iff v w a
  have hv : V.toSubring = (integralClosure R Ω).toSubring := by
    simpa only [ValuationSubring.valuationSubring_valuation] using
      ValuationTheory.Henselian.valuationSubring_eq_integralClosure_of_henselianRing R V.valuation
  let e : integralClosure R Ω →ₐ[R] V := integralClosureToPointValuation V (AlgHom.id R Ω)
  have he : Function.Surjective e := by
    intro x
    have hx : (x : Ω) ∈ (integralClosure R Ω).toSubring := hv ▸ x.property
    exact ⟨⟨(x : Ω), hx⟩, Subtype.ext rfl⟩
  let Q := (maximalIdeal V).comap e.toRingHom
  have hQ : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective e.toRingHom he
  have hover : Q.under R = maximalIdeal R := by
    ext x
    change e (algebraMap R (integralClosure R Ω) x) ∈ maximalIdeal V ↔ x ∈ maximalIdeal R
    rw [e.commutes, ← residue_eq_zero_iff, ← residue_eq_zero_iff,
      ← Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap]
    exact map_eq_zero (algebraMap (ResidueField R) (ResidueField V))
  refine ⟨Q, hQ, ⟨hover.symm⟩, ?_⟩
  have hact (σ : Ω ≃ₐ[K] Ω) (x : integralClosure R Ω) :
      e (σ • x) = (henselianGalToDecomposition v w σ) • e x := by
    apply Subtype.ext
    have h := normalizationInertiaImageAction_comp_inclusion R K Ω σ
    exact (RingHom.congr_fun h x).symm
  ext σ
  rw [Ideal.mem_inertia, MonoidHom.mem_ker]
  constructor
  · intro h
    apply AlgEquiv.ext
    intro b
    obtain ⟨z, rfl⟩ := residue_surjective b
    obtain ⟨a, rfl⟩ := he z
    rw [henselianResidueAction_residue, ← hact]
    change residue V (e (σ • a)) = residue V (e a)
    have ha : e (σ • a - a) ∈ maximalIdeal V := h a
    simpa only [map_sub, sub_eq_zero] using (residue_eq_zero_iff _).mpr ha
  · intro h a
    change e (σ • a - a) ∈ maximalIdeal V
    have ha := congrArg (fun g : ResidueField V ≃ₐ[ResidueField R] ResidueField V =>
      g (residue V (e a))) h
    rw [henselianResidueAction_residue, ← hact] at ha
    apply (residue_eq_zero_iff _).mp
    simpa only [map_sub, sub_eq_zero, AlgEquiv.one_apply] using ha

end DotTwoMerel

end Src_DotTwoHenselianNormalizationInertiaMatchDraft

section Src_DotTwoMarkedAffineRankDraft

open AlgebraicGeometry CategoryTheory WithConv
open scoped CategoryTheory.MonObj TensorProduct

namespace DotTwoMerel.MarkedAffineTorsionDraft
noncomputable section
universe u

open MarkedChevalleyActionDraft ActualAffineCoordinatesDraft MarkedAffineCharacterDraft

private theorem coordinateConnected {k : Type u} [Field k]
    {G : MarkedChevalleyActionDraft.CG k} (E : ActualChevalley G)
    (C : ActualAffineCoordinates E.affine) : ConnectedSpace (PrimeSpectrum C.C) := by
  let F := affineFrobeniusCommGrp k C.C
  let eX : F.X.left ≅ E.affine.X.left :=
    ((CommGrp.forget (Over (Spec (CommRingCat.of k))) ⋙ Over.forget _).mapIso C.iso)
  let _ : ConnectedSpace E.affine.X.left := E.affine_connected
  exact Function.Surjective.connectedSpace eX.inv.surjective eX.inv.continuous

private theorem coordinateRelativeDim {k : Type u} [Field k]
    {G : MarkedChevalleyActionDraft.CG k} (E : ActualChevalley G)
    (C : ActualAffineCoordinates E.affine) :
    SmoothOfRelativeDimension E.h (Spec.map (CommRingCat.ofHom (algebraMap k C.C))) := by
  let F := affineFrobeniusCommGrp k C.C
  let eX : F.X.left ≅ E.affine.X.left :=
    ((CommGrp.forget (Over (Spec (CommRingCat.of k))) ⋙ Over.forget _).mapIso C.iso)
  let _ : SmoothOfRelativeDimension E.h E.affine.X.hom := E.affine_dim
  change SmoothOfRelativeDimension E.h F.X.hom
  let _ : SmoothOfRelativeDimension 0 eX.hom := inferInstance
  have hs : SmoothOfRelativeDimension (0 + E.h) (eX.hom ≫ E.affine.X.hom) := inferInstance
  have he : eX.hom ≫ E.affine.X.hom = F.X.hom := Over.w C.iso.hom.hom.hom.hom
  simpa only [Nat.zero_add, he] using hs

theorem coordinateAlgebraSmooth {k : Type u} [Field k]
    {G : MarkedChevalleyActionDraft.CG k} (E : ActualChevalley G)
    (C : ActualAffineCoordinates E.affine) : Algebra.Smooth k C.C := by
  let _ : SmoothOfRelativeDimension E.h (Spec.map (CommRingCat.ofHom (algebraMap k C.C))) :=
    coordinateRelativeDim E C
  exact RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (SmoothOfRelativeDimension.smooth E.h (Spec.map (CommRingCat.ofHom (algebraMap k C.C)))))

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {G Gbar : MarkedChevalleyActionDraft.CG k} (E : ActualChevalley G)
variable (C : ActualAffineCoordinates E.affine)
variable (i : G ⟶ Gbar) [IsOpenImmersion i.hom.hom.hom.left]
variable (hi : Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint Gbar))
variable {S D : Type u} [Ring S] [DivisionRing D] [Algebra ℚ D] (b : S → End Gbar)
variable (p : ℕ) [CharP k p] [Fact p.Prime]

include i hi p in

theorem markedAffine_character_rank_zero
    (hb1 : b 1 = 1) (hbm : ∀ x y, b (x * y) = b x * b y)
    (hba : ∀ x y, b (x + y) = nativeGroupEndProduct (b x) (b y))
    (e : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) {g : ℕ} (hg : 0 < g)
    (hS : Module.finrank ℚ (ℚ ⊗[ℤ] S) = 2 * g)
    (hG : topologicalKrullDim G.X.left ≤ (g : WithBot ℕ∞)) :
    Module.finrank ℤ (AffineCharacter k C.C) = 0 ∧ ∀ x : GroupLike k C.C, x = 1 := by
  let _ : ConnectedSpace (PrimeSpectrum C.C) := coordinateConnected E C
  let _ : SmoothOfRelativeDimension E.h (Spec.map (CommRingCat.ofHom (algebraMap k C.C))) :=
    coordinateRelativeDim E C
  let F : S → (C.C →ₐc[k] C.C) := markedCoordinateEnd E C i hi b p
  have hFone : F 1 = BialgHom.id k C.C := markedCoordinateEnd_one E C i hi b p hb1
  have hFmul (x y : S) : F (x * y) = (F y).comp (F x) :=
    markedCoordinateEnd_mul E C i hi b p hbm x y
  have hFadd (x y : S) : affineHopfEndUnderlying (F (x + y)) =
      affineHopfEndUnderlying (F x) * affineHopfEndUnderlying (F y) :=
    markedCoordinateEnd_add_over E C i hi b p hba x y
  exact affineActualDimension_character_rank_zero (k := k) (H := C.C) (h := E.h)
    F hFone hFmul hFadd e hg hS (E.kernelDim_le hG)

end
end DotTwoMerel.MarkedAffineTorsionDraft

end Src_DotTwoMarkedAffineRankDraft

section Src_DotTwoNeronPort307

section

namespace NeronModelInfra.Existence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace SmoothModelFamilies

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)}

noncomputable abbrev gfMap {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    pullback (u ≫ f) (specGenericFibreInclusion R K) ⟶ pullback f (specGenericFibreInclusion R
      K) :=
  pullback.map (u ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) u
    (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem gfMap_snd {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    gfMap K f u ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd (u ≫ f) (specGenericFibreInclusion R K) := by
  rw [pullback.lift_snd, Category.comp_id]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem gfMap_snd_assoc {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) {Z : _} (h : _ ⟶ Z) :
    gfMap K f u ≫ pullback.snd f (specGenericFibreInclusion R K) ≫ h =
      pullback.snd (u ≫ f) (specGenericFibreInclusion R K) ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply gfMap_snd
  all_goals assumption


omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem gfMap_fst {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) :
    gfMap K f u ≫ pullback.fst f (specGenericFibreInclusion R K) =
      pullback.fst (u ≫ f) (specGenericFibreInclusion R K) ≫ u :=
  pullback.lift_fst _ _ _

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem gfMap_fst_assoc {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : X' ⟶ X) {Z : _} (h : _ ⟶ Z) :
    gfMap K f u ≫ pullback.fst f (specGenericFibreInclusion R K) ≫ h =
      pullback.fst (u ≫ f) (specGenericFibreInclusion R K) ≫ u ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply gfMap_fst
  all_goals assumption


theorem exists_smooth_modelFamily [Smooth gK]
    (M₀ : ModelFamily R K gK) (hfin : Finite M₀.ι)
    (hM₀ : ∀ i, IsSeparated (M₀.str i) ∧ LocallyOfFiniteType (M₀.str i) ∧ QuasiCompact (M₀.str i))
    (hpts : M₀.CatchesIndexOnePoints) :
    ∃ M : ModelFamily R K gK, Finite M.ι ∧
      (∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
        QuasiCompact (M.str i)) ∧
      M.CatchesIndexOnePoints := by
  classical
  have hK : ∀ i, Smooth (pullback.snd (M₀.str i) (specGenericFibreInclusion R K)) := fun i => by
    rw [← (M₀.chart i).2]
    infer_instance
  have H : ∀ i, ∃ (X' : Scheme.{u}) (u : X' ⟶ M₀.X i),
      Smooth (u ≫ M₀.str i) ∧ QuasiCompact (u ≫ M₀.str i) ∧ IsSeparated u ∧
      IsIso (gfMap K (M₀.str i) u) ∧
      ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')], IsIndexOneExtension R R' →
        ∀ x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (M₀.str i),
          ∃ x' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (u ≫ M₀.str i),
            x'.1 ≫ u = x.1 := fun i => by
    have : LocallyOfFiniteType (M₀.str i) := (hM₀ i).2.1
    have : QuasiCompact (M₀.str i) := (hM₀ i).2.2
    exact NeronModelInfra.exists_smooth_hom_isIso_genericFibre_lift_of_isIndexOneExtension K
      (M₀.str i) (hK i)
  choose X' u hsm hqc hsep hiso hlift using H
  let M : ModelFamily R K gK :=
    { ι := M₀.ι
      X := X'
      str := fun i => u i ≫ M₀.str i
      chart := fun i => NeronModelInfra.schemeHomOverComp ⟨gfMap K (M₀.str i) (u i), gfMap_snd K
        (M₀.str i) (u i)⟩ (M₀.chart i)
      isOpenImmersion_chart := fun i => by
        have : IsIso (gfMap K (M₀.str i) (u i)) := hiso i
        change IsOpenImmersion (gfMap K (M₀.str i) (u i) ≫ (M₀.chart i).1)
        infer_instance }
  refine ⟨M, hfin, fun i => ?_, ?_⟩
  · have : Smooth (u i ≫ M₀.str i) := hsm i
    have : QuasiCompact (u i ≫ M₀.str i) := hqc i
    have : IsSeparated (u i) := hsep i
    have : IsSeparated (M₀.str i) := (hM₀ i).1
    refine ⟨hsm i, ?_, ?_, hqc i⟩
    · change IsSeparated (u i ≫ M₀.str i); infer_instance
    · change LocallyOfFiniteType (u i ≫ M₀.str i); infer_instance
  · intro R' _ _ _ _ _ K' _ _ _ _ _ _ _ hidx a
    obtain ⟨i, x, hx⟩ := hpts R' K' hidx a
    obtain ⟨x', hx'⟩ := hlift i R' hidx x
    refine ⟨i, x', ?_⟩
    rw [← hx]
    apply Subtype.ext
    change (pointGenericFibre (K := K) (K' := K') x').1 ≫ gfMap K (M₀.str i) (u i) ≫ (M₀.chart
      i).1 =
      (pointGenericFibre (K := K) (K' := K') x).1 ≫ (M₀.chart i).1
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, gfMap_fst, ← Category.assoc, pointGenericFibre_coe_comp_fst,
      Category.assoc, hx',
        pointGenericFibre_coe_comp_fst]
    · rw [Category.assoc, gfMap_snd, pointGenericFibre_coe_comp_snd,
      pointGenericFibre_coe_comp_snd]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem isCommutative_genericFibre
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g) (LAK :
      RelativeGroupLaw K gK)
    (hc : LAK.IsCommutative)
    (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (hemul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
        (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
      NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
        LAK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y
          e)) :
    (LB.genericFibre K).IsCommutative := by
  intro T t x y
  have h := hemul t x y
  rw [hc, ← hemul t y x] at h
  apply Subtype.ext
  rw [← cancel_mono e.1]
  exact congrArg (fun s => s.1) h

end SmoothModelFamilies

end NeronModelInfra.Existence

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open GoodReductionJacobian

universe u

open NeronModelInfra.Existence.SmoothModelFamilies in
theorem exists_neronModel_of_abelian_variety
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {AK : Scheme.{u}} {gK : AK ⟶ Spec (CommRingCat.of K)} (LAK : RelativeGroupLaw K gK)
    (hAK : AbelianSchemePropertyBundle K gK) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK),
      NeronModelPropertyBundle R K g ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g),
        LB.mul t x y = LB.mul t y x) ∧
      IsIso e.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
          LAK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y
            e)) := by
  have : IsProper gK := hAK.proper
  have : Smooth gK := hAK.smooth
  have : GeometricallyIntegral gK := hAK.geometricallyIntegral
  have hc : LAK.IsCommutative :=
    GoodReductionJacobian.RelativeGroupLaw.isCommutative_of_isProper_of_geometricallyIntegral LAK
  obtain ⟨M₀, hfin₀, hM₀, hpts₀⟩ :=
    NeronModelInfra.exists_modelFamily_finite_catchesIndexOnePoints_of_isProper (R := R) K gK
  obtain ⟨M, hfin, hM, hpts⟩ := exists_smooth_modelFamily K M₀ hfin₀
    (fun i => ⟨(hM₀ i).2.1, (hM₀ i).2.2.2.1, (hM₀ i).2.2.2.2⟩) hpts₀
  obtain ⟨B, g, LB, e, hsm, hsep, hloft, hqc, he, hemul, htw⟩ :=
    NeronModelInfra.exists_groupLaw_with_translation_extensions
      (R := R) K LAK hc M hfin hM hpts
  have : Smooth g := hsm
  have : IsSeparated g := hsep
  have : LocallyOfFiniteType g := hloft
  have : QuasiCompact g := hqc
  have : IsIso e.1 := he
  refine ⟨B, g, LB, e, ?_, ?_, he, hemul⟩
  · exact NeronModelInfra.neronModelPropertyBundle_of_forall_nhds_twist_extension K LB htw
  · have hgen : (LB.genericFibre K).IsCommutative := isCommutative_genericFibre K LB LAK hc e hemul
    have hLB : LB.IsCommutative :=
      GoodReductionJacobian.RelativeGroupLaw.isCommutative_of_isCommutative_genericFibre K LB hgen
    intro T t x y
    exact hLB t x y

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoNeronPort307

section Src_DotTwoTamePort096

namespace RamificationTheory.HilbertRamification.ValuationSubring

open IsLocalRing

variable {K L Ω Γ Δ Θ : Type*} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
  [IsGalois K L] [IsGalois K Ω]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
  [LinearOrderedCommGroupWithZero Θ]
  (v : Valuation K Γ) (w : Valuation L Δ) (z : Valuation Ω Θ)
  [v.HasExtension w] [w.HasExtension z] [v.HasExtension z]
  [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]

theorem henselianResidueAction_restrictNormal_eq_one
    (σ : Gal(Ω/K)) (hσ : henselianResidueAction v z σ = 1) :
    henselianResidueAction v w (σ.restrictNormal L) = 1 := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨a, rfl⟩ := residue_surjective x
  rw [henselianResidueAction_residue]
  change residue w.valuationSubring
      ((henselianGalToDecomposition v w (σ.restrictNormal L)) • a) =
    residue w.valuationSubring a
  apply (ValuationTheory.DiscreteValuationField.Valuation.residue_algebraMap_eq_iff_of_hasExtension
    w z _ a).mp
  have heq : algebraMap w.valuationSubring z.valuationSubring
      ((henselianGalToDecomposition v w (σ.restrictNormal L)) • a) =
      (henselianGalToDecomposition v z σ) •
        algebraMap w.valuationSubring z.valuationSubring a := by
    apply Subtype.ext
    exact σ.restrictNormal_commutes L (a : L)
  rw [heq]
  have h := congrArg (fun τ => τ (residue z.valuationSubring
    (algebraMap w.valuationSubring z.valuationSubring a))) hσ
  exact h

end RamificationTheory.HilbertRamification.ValuationSubring

end Src_DotTwoTamePort096
