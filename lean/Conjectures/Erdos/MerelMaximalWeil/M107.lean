import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.NoetherianSpace
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M058
import Conjectures.Erdos.MerelMaximalWeil.M068
import Conjectures.Erdos.MerelMaximalWeil.M071
import Conjectures.Erdos.MerelMaximalWeil.M077
import Conjectures.Erdos.MerelMaximalWeil.M095
import Conjectures.Erdos.MerelMaximalWeil.M102
import Conjectures.Erdos.MerelMaximalWeil.M105
import Conjectures.Erdos.MerelMaximalWeil.M106

section Src_DotTwoMarkedAffineCharacterDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite WithConv
open scoped CategoryTheory.MonObj TensorProduct

namespace DotTwoMerel.MarkedAffineCharacterDraft
noncomputable section
universe u

open MarkedChevalleyActionDraft ActualAffineCoordinatesDraft

private def hopfEndOfNative {k C : Type u} [Field k] [CommRing C]
    [HopfAlgebra k C] [Coalgebra.IsCocomm k C]
    (f : affineFrobeniusCommGrp k C ⟶ affineFrobeniusCommGrp k C) : C →ₐc[k] C :=
  ((hopfSpec.fullyFaithful (R := CommRingCat.of k)).preimage f.hom).unop.hom

private theorem hopfEndOfNative_id {k C : Type u} [Field k] [CommRing C]
    [HopfAlgebra k C] [Coalgebra.IsCocomm k C] :
    hopfEndOfNative (𝟙 (affineFrobeniusCommGrp k C)) = BialgHom.id k C := by
  change ((hopfSpec.fullyFaithful (R := CommRingCat.of k)).preimage
    (𝟙 ((hopfSpec (CommRingCat.of k)).obj (op (CommHopfAlgCat.of k C))))).unop.hom = _
  rw [Functor.FullyFaithful.preimage_id]
  rfl

private theorem hopfEndOfNative_comp {k C : Type u} [Field k] [CommRing C]
    [HopfAlgebra k C] [Coalgebra.IsCocomm k C]
    (f g : affineFrobeniusCommGrp k C ⟶ affineFrobeniusCommGrp k C) :
    hopfEndOfNative (f ≫ g) = (hopfEndOfNative f).comp (hopfEndOfNative g) := by
  let F := hopfSpec (CommRingCat.of k)
  let HF : F.FullyFaithful := hopfSpec.fullyFaithful
  let X := op (CommHopfAlgCat.of k C)
  let f' : F.obj X ⟶ F.obj X := f.hom
  let g' : F.obj X ⟶ F.obj X := g.hom
  have hp : HF.preimage (f' ≫ g') = HF.preimage f' ≫ HF.preimage g' :=
    HF.preimage_comp f' g'
  change (HF.preimage (f' ≫ g')).unop.hom =
    (HF.preimage f').unop.hom.comp (HF.preimage g').unop.hom
  exact congrArg (fun h : X ⟶ X => h.unop.hom) hp

private theorem hopfEndOfNative_over {k C : Type u} [Field k] [CommRing C]
    [HopfAlgebra k C] [Coalgebra.IsCocomm k C]
    (f : affineFrobeniusCommGrp k C ⟶ affineFrobeniusCommGrp k C) :
    affineHopfEndUnderlying (hopfEndOfNative f) = f.hom.hom.hom := by
  let F := hopfSpec (CommRingCat.of k)
  let HF : F.FullyFaithful := hopfSpec.fullyFaithful
  let p := HF.preimage f.hom
  have h := HF.map_preimage f.hom
  have hp : (CommHopfAlgCat.ofHom (hopfEndOfNative f)).op = p := by
    change (CommHopfAlgCat.ofHom p.unop.hom).op = p
    rw [CommHopfAlgCat.ofHom_hom, Quiver.Hom.op_unop]
  apply Over.OverMorphism.ext
  calc
    _ = (F.map (CommHopfAlgCat.ofHom (hopfEndOfNative f)).op).hom.hom.left := rfl
    _ = (F.map p).hom.hom.left := by rw [hp]
    _ = _ := congrArg (fun q => q.hom.hom.left) h

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {G Gbar : MarkedChevalleyActionDraft.CG k} (E : ActualChevalley G)
variable (C : ActualAffineCoordinates E.affine)
variable (i : G ⟶ Gbar) [IsOpenImmersion i.hom.hom.hom.left]
variable (hi : Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint Gbar))
variable {S : Type*} [Ring S] (b : S → End Gbar)
variable (p : ℕ) [CharP k p] [Fact p.Prime]

private def markedCoordinateEndNative (x : S) :
    affineFrobeniusCommGrp k C.C ⟶ affineFrobeniusCommGrp k C.C :=
  C.iso.hom ≫ markedAffineEnd E C.iso i hi b p x ≫ C.iso.inv

def markedCoordinateEnd (x : S) : C.C →ₐc[k] C.C :=
  hopfEndOfNative (markedCoordinateEndNative E C i hi b p x)

theorem markedCoordinateEnd_one (hb : b 1 = 1) :
    markedCoordinateEnd E C i hi b p 1 = BialgHom.id k C.C := by
  unfold markedCoordinateEnd markedCoordinateEndNative
  rw [markedAffineEnd_one E C.iso i hi b p hb, Category.id_comp, C.iso.hom_inv_id,
    hopfEndOfNative_id]

theorem markedCoordinateEnd_mul (hb : ∀ x y, b (x * y) = b x * b y) (x y : S) :
    markedCoordinateEnd E C i hi b p (x * y) =
      (markedCoordinateEnd E C i hi b p y).comp (markedCoordinateEnd E C i hi b p x) := by
  unfold markedCoordinateEnd
  rw [← hopfEndOfNative_comp]
  congr 1
  unfold markedCoordinateEndNative
  rw [markedAffineEnd_mul E C.iso i hi b p hb]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem markedCoordinateEnd_add_over
    (hb : ∀ x y, b (x + y) = nativeGroupEndProduct (b x) (b y)) (x y : S) :
    affineHopfEndUnderlying (markedCoordinateEnd E C i hi b p (x + y)) =
      affineHopfEndUnderlying (markedCoordinateEnd E C i hi b p x) *
        affineHopfEndUnderlying (markedCoordinateEnd E C i hi b p y) := by
  unfold markedCoordinateEnd
  rw [hopfEndOfNative_over, hopfEndOfNative_over, hopfEndOfNative_over]
  unfold markedCoordinateEndNative
  rw [markedAffineEnd_add E C.iso i hi b p hb]
  change C.iso.hom.hom.hom.hom ≫
      (pointwiseTorusProduct (markedAffineEnd E C.iso i hi b p x)
        (markedAffineEnd E C.iso i hi b p y)).hom.hom.hom ≫ C.iso.inv.hom.hom.hom =
    (C.iso.hom.hom.hom.hom ≫ (markedAffineEnd E C.iso i hi b p x).hom.hom.hom ≫
      C.iso.inv.hom.hom.hom) *
    (C.iso.hom.hom.hom.hom ≫ (markedAffineEnd E C.iso i hi b p y).hom.hom.hom ≫
      C.iso.inv.hom.hom.hom)
  rw [pointwiseTorusProduct_hom, MonObj.mul_comp, MonObj.comp_mul]

end
end DotTwoMerel.MarkedAffineCharacterDraft

end Src_DotTwoMarkedAffineCharacterDraft

section Src_DotTwoNeronPort289

section

namespace AbelianVarieties.NOSProofs.AssociativityRestriction

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace PartialMultiplication

open NeronModelInfra.DenseSliceLocus (exists_maximal_specializes exists_fibre_maximal)

section MaxPtsOuter

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

section MaxPts

variable {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R))

def spFib : Set P := {x | p.base x = IsLocalRing.closedPoint R}

theorem isClosed_spFib : IsClosed (spFib p) :=
  (IsLocalRing.isClosed_singleton_closedPoint R).preimage p.base.hom.continuous

theorem IsMaxSp.isGenericPoint {x : P} (hx : IsMaxSp p x) {Z : Set P} (hZ : IsIrreducible Z)
    (hZs : Z ⊆ spFib p) (hxZ : x ∈ Z) : IsGenericPoint x (closure Z) := by
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hZ.closure isClosed_closure
  have hζx : ζ ⤳ x := hζ.specializes (subset_closure hxZ)
  have hζs : p.base ζ = IsLocalRing.closedPoint R := by
    have : ζ ∈ closure Z := hζ.mem
    exact (closure_minimal hZs (isClosed_spFib p)) this
  rwa [← hx.2 ζ hζx hζs]

theorem image_subset_spFib (Z : Set {x : P // p.base x = IsLocalRing.closedPoint R}) :
    Subtype.val '' Z ⊆ spFib p := by
  rintro _ ⟨z, -, rfl⟩; exact z.2

open Classical in
theorem finite_isMaxSp [IsLocallyNoetherian P] [CompactSpace P] : {x : P | IsMaxSp p x}.Finite := by
  have : IsNoetherian P := {}
  have : TopologicalSpace.NoetherianSpace {x : P // p.base x = IsLocalRing.closedPoint R} :=
    TopologicalSpace.NoetherianSpace.set (spFib p)
  let c : P → Set {x : P // p.base x = IsLocalRing.closedPoint R} := fun x =>
    if hx : p.base x = IsLocalRing.closedPoint R then
      irreducibleComponent (⟨x, hx⟩ : {x : P // p.base x = IsLocalRing.closedPoint R}) else ∅
  refine Set.Finite.of_finite_image (f := c) ?_ ?_
  · refine (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      (α := {x : P // p.base x = IsLocalRing.closedPoint R})).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [c, dite_eq_left hx.1]
    exact irreducibleComponent_mem_irreducibleComponents _
  · intro x hx y hy hxy
    have hx' : IsMaxSp p x := hx
    have hy' : IsMaxSp p y := hy
    simp only [c, dite_eq_left hx'.1, dite_eq_left hy'.1] at hxy
    have h1 := hx'.isGenericPoint p
      ((irreducibleComponent_mem_irreducibleComponents
        (⟨x, hx'.1⟩ : {x : P // p.base x = IsLocalRing.closedPoint R})).1.image _
        continuous_subtype_val.continuousOn) (image_subset_spFib p _) ⟨_, mem_irreducibleComponent,
          rfl⟩
    have h2 := hy'.isGenericPoint p
      ((irreducibleComponent_mem_irreducibleComponents
        (⟨y, hy'.1⟩ : {x : P // p.base x = IsLocalRing.closedPoint R})).1.image _
        continuous_subtype_val.continuousOn) (image_subset_spFib p _) ⟨_, mem_irreducibleComponent,
          rfl⟩
    rw [hxy] at h1
    exact h1.eq h2

theorem IsMaxSp.mem_of_forall_irreducibleComponents {x : P} (hx : IsMaxSp p x) (V : P.Opens)
    (hV : ∀ Z ∈ irreducibleComponents {x : P // p.base x = IsLocalRing.closedPoint R}, ∃ y ∈ Z, y.1
      ∈ V) :
    x ∈ V := by
  obtain ⟨y, hyZ, hyV⟩ := hV _ (irreducibleComponent_mem_irreducibleComponents
    (⟨x, hx.1⟩ : {x : P // p.base x = IsLocalRing.closedPoint R}))
  have hgen := hx.isGenericPoint p
    ((irreducibleComponent_mem_irreducibleComponents
      (⟨x, hx.1⟩ : {x : P // p.base x = IsLocalRing.closedPoint R})).1.image _
      continuous_subtype_val.continuousOn)
    (image_subset_spFib p _) ⟨_, mem_irreducibleComponent, rfl⟩
  have hxy : x ⤳ y.1 := hgen.specializes (subset_closure ⟨y, hyZ, rfl⟩)
  exact hxy.mem_open V.2 hyV

variable {p}

end MaxPts

end MaxPtsOuter

section Pieces

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)

variable {K LXK f e}
variable [IsIso e.1]

omit [IsDiscreteValuationRing R] in
theorem restrict_eq_restrict [IsSeparated f] [Flat f] {U U₁ U₂ : (pullback f f).Opens} (h₁ : U ≤
    U₁) (h₂ : U ≤ U₂)
    (τ₁ : SchemeHomOver (U₁.ι ≫ pullback.fst f f ≫ f) f) (τ₂ : SchemeHomOver (U₂.ι ≫ pullback.fst f
      f ≫ f) f)
    (r₁ : MulRel K LXK f e (NeronModelInfra.schemeHomOverComp (incl f U₁) (prj₁ f))
      (NeronModelInfra.schemeHomOverComp (incl f U₁) (prj₂ f)) τ₁)
    (r₂ : MulRel K LXK f e (NeronModelInfra.schemeHomOverComp (incl f U₂) (prj₁ f))
      (NeronModelInfra.schemeHomOverComp (incl f U₂) (prj₂ f)) τ₂) :
    (pullback f f).homOfLE h₁ ≫ τ₁.1 = (pullback f f).homOfLE h₂ ≫ τ₂.1 := by
  let l₁ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) (U₁.ι ≫ pullback.fst f f ≫ f) :=
    ⟨(pullback f f).homOfLE h₁, by rw [Scheme.homOfLE_ι_assoc]⟩
  let l₂ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) (U₂.ι ≫ pullback.fst f f ≫ f) :=
    ⟨(pullback f f).homOfLE h₂, by rw [Scheme.homOfLE_ι_assoc]⟩
  have e₁ : NeronModelInfra.schemeHomOverComp l₁ (incl f U₁) = incl f U := Subtype.ext ((pullback
    f f).homOfLE_ι h₁)
  have e₂ : NeronModelInfra.schemeHomOverComp l₂ (incl f U₂) = incl f U := Subtype.ext ((pullback
    f f).homOfLE_ι h₂)
  have r₁' := r₁.comp l₁
  have r₂' := r₂.comp l₂
  rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, e₁] at r₁'
  rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, e₂] at r₂'
  have h := NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R K f
    (U.ι ≫ pullback.fst f f ≫ f) (r₁'.gfr_eq r₂')
  exact congrArg Subtype.val h

omit [IsFractionRing R K] [IsIso e.1] in
theorem exists_sigma_of_right
    (hR : ∀ η : ↑(pullback f f), IsMaxSp (pullback.fst f f ≫ f) η →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        IsOpenImmersion (pullback.lift (f := f) (g := f) (U.ι ≫ pullback.fst f f) τ.1
          ((Category.assoc _ _ _).trans τ.2.symm)) ∧
        MulRel K LXK f e (NeronModelInfra.schemeHomOverComp (incl f U) (prj₂ f))
          (NeronModelInfra.schemeHomOverComp (incl f U) (prj₁ f)) τ)
    (η : ↑(pullback f f)) (hη : IsMaxSp (pullback.fst f f ≫ f) η) :
    ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (σ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
      IsOpenImmersion (pullback.lift (f := f) (g := f) σ.1 (U.ι ≫ pullback.snd f f)
        (σ.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      MulRel K LXK f e (NeronModelInfra.schemeHomOverComp (incl f U) (prj₁ f))
        (NeronModelInfra.schemeHomOverComp (incl f U) (prj₂ f)) σ := by
  let s : pullback f f ⟶ pullback f f := (pullbackSymmetry f f).hom
  have hs : s ≫ pullback.fst f f ≫ f = pullback.fst f f ≫ f := by
    rw [pullbackSymmetry_hom_comp_fst_assoc, pullback.condition]
  have hsη : IsMaxSp (pullback.fst f f ≫ f) (s.base η) := by
    rw [← isMaxSp_comp_iff s η, hs]; exact hη
  obtain ⟨U', hηU', τ', oi', rel'⟩ := hR _ hsη
  refine ⟨s ⁻¹ᵁ U', hηU', ?_⟩
  let ψ : SchemeHomOver ((s ⁻¹ᵁ U').ι ≫ pullback.fst f f ≫ f) (U'.ι ≫ pullback.fst f f ≫ f) :=
    ⟨s ∣_ U', by rw [morphismRestrict_ι_assoc, hs]⟩
  refine ⟨NeronModelInfra.schemeHomOverComp ψ τ', ?_, ?_⟩
  · have heq : pullback.lift (f := f) (g := f) (NeronModelInfra.schemeHomOverComp ψ τ').1
        ((s ⁻¹ᵁ U').ι ≫ pullback.snd f f)
        ((NeronModelInfra.schemeHomOverComp ψ τ').2.trans
          (by rw [Category.assoc, pullback.condition])) =
        (s ∣_ U') ≫ pullback.lift (f := f) (g := f) (U'.ι ≫ pullback.fst f f) τ'.1
          ((Category.assoc _ _ _).trans τ'.2.symm) ≫ s := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst,
          pullback.lift_snd]
        rfl
      · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd,
          pullback.lift_fst, morphismRestrict_ι_assoc, pullbackSymmetry_hom_comp_fst]
    rw [heq]
    infer_instance
  · have h1 : NeronModelInfra.schemeHomOverComp ψ (NeronModelInfra.schemeHomOverComp (incl f U')
      (prj₂ f)) =
        NeronModelInfra.schemeHomOverComp (incl f (s ⁻¹ᵁ U')) (prj₁ f) := by
      apply Subtype.ext
      change (s ∣_ U') ≫ U'.ι ≫ pullback.snd f f = (s ⁻¹ᵁ U').ι ≫ pullback.fst f f
      rw [morphismRestrict_ι_assoc, pullbackSymmetry_hom_comp_snd]
    have h2 : NeronModelInfra.schemeHomOverComp ψ (NeronModelInfra.schemeHomOverComp (incl f U')
      (prj₁ f)) =
        NeronModelInfra.schemeHomOverComp (incl f (s ⁻¹ᵁ U')) (prj₂ f) := by
      apply Subtype.ext
      change (s ∣_ U') ≫ U'.ι ≫ pullback.fst f f = (s ⁻¹ᵁ U').ι ≫ pullback.snd f f
      rw [morphismRestrict_ι_assoc, pullbackSymmetry_hom_comp_fst]
    have r := rel'.comp ψ
    rw [h1, h2] at r
    exact r

omit [IsDomain R] [IsDiscreteValuationRing R] [IsIso e.1] in
theorem injective_of_local {Y : Scheme.{u}} (Φ' : Y ⟶ pullback f f)
    (hcov : ∀ y : Y, ∃ (U : Scheme.{u}) (i : U ⟶ Y) (_ : IsOpenImmersion i), y ∈ i.opensRange ∧
      IsOpenImmersion (i ≫ Φ'))
    (hagree : ∀ (O : (pullback f f).Opens) (b b' : (O : Scheme.{u}) ⟶ Y), b ≫ Φ' = O.ι → b' ≫ Φ' =
      O.ι → b = b') :
    Function.Injective Φ'.base := by
  intro y y' hyy'
  obtain ⟨U, i, hi, ⟨u, rfl⟩, hio⟩ := hcov y
  obtain ⟨U', i', hi', ⟨u', rfl⟩, hio'⟩ := hcov y'
  let O : (pullback f f).Opens := (i ≫ Φ').opensRange ⊓ (i' ≫ Φ').opensRange
  have hO : Set.range O.ι.base ⊆ Set.range (i ≫ Φ').base := by
    rw [Scheme.Opens.range_ι]; exact fun _ hx => hx.1
  have hO' : Set.range O.ι.base ⊆ Set.range (i' ≫ Φ').base := by
    rw [Scheme.Opens.range_ι]; exact fun _ hx => hx.2
  let b : (O : Scheme.{u}) ⟶ Y := IsOpenImmersion.lift (i ≫ Φ') O.ι hO ≫ i
  let b' : (O : Scheme.{u}) ⟶ Y := IsOpenImmersion.lift (i' ≫ Φ') O.ι hO' ≫ i'
  have hb : b ≫ Φ' = O.ι := by rw [Category.assoc, IsOpenImmersion.lift_fac]
  have hb' : b' ≫ Φ' = O.ι := by rw [Category.assoc, IsOpenImmersion.lift_fac]
  have hbb' := hagree O b b' hb hb'
  have hq : Φ'.base (i.base u) ∈ O := ⟨⟨u, rfl⟩, ⟨u',
    by simpa only [Scheme.Hom.comp_apply] using hyy'.symm⟩⟩
  have h1 : b.base ⟨_, hq⟩ = i.base u := by
    change i.base ((IsOpenImmersion.lift (i ≫ Φ') O.ι hO).base ⟨_, hq⟩) = i.base u
    congr 1
    apply (i ≫ Φ').isOpenEmbedding.injective
    change ((IsOpenImmersion.lift (i ≫ Φ') O.ι hO) ≫ i ≫ Φ').base _ = _
    rw [IsOpenImmersion.lift_fac]
    rfl
  have h2 : b'.base ⟨_, hq⟩ = i'.base u' := by
    change i'.base ((IsOpenImmersion.lift (i' ≫ Φ') O.ι hO').base ⟨_, hq⟩) = i'.base u'
    congr 1
    apply (i' ≫ Φ').isOpenEmbedding.injective
    change ((IsOpenImmersion.lift (i' ≫ Φ') O.ι hO') ≫ i' ≫ Φ').base _ = _
    rw [IsOpenImmersion.lift_fac]
    exact hyy'
  rw [← h1, ← h2, hbb']

omit [IsIso e.1] in
theorem maximal_mem_range [IsLocallyNoetherian (pullback f f)] [CompactSpace ↑(pullback f f)]
    (W : (pullback f f).Opens) (Φ' : (W : Scheme.{u}) ⟶ pullback f f)
    [IsOpenImmersion Φ'] (hover : Φ' ≫ pullback.fst f f ≫ f = W.ι ≫ pullback.fst f f ≫ f)
    (hW : ∀ x, IsMaxSp (pullback.fst f f ≫ f) x → x ∈ W)
    (y : ↑(pullback f f)) (hy : IsMaxSp (pullback.fst f f ≫ f) y) : y ∈ Set.range Φ'.base := by
  have : Finite {x : ↑(pullback f f) // IsMaxSp (pullback.fst f f ≫ f) x} :=
    (finite_isMaxSp (pullback.fst f f ≫ f)).to_subtype
  let g : {x : ↑(pullback f f) // IsMaxSp (pullback.fst f f ≫ f) x} →
      {x : ↑(pullback f f) // IsMaxSp (pullback.fst f f ≫ f) x} := fun x =>
    let w : (W : Scheme.{u}) := ⟨x.1, hW x.1 x.2⟩
    ⟨Φ'.base w, by
      apply (isMaxSp_comp_iff (p := pullback.fst f f ≫ f) Φ' w).mp
      rw [hover]
      exact (isMaxSp_comp_iff W.ι w).mpr x.2⟩
  have hg : Function.Injective g := by
    intro x x' h
    have h' := Φ'.isOpenEmbedding.injective (congrArg Subtype.val h)
    have h'' := Subtype.ext_iff.mp h'
    exact Subtype.ext h''
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hg ⟨y, hy⟩
  exact ⟨_, congrArg Subtype.val hx⟩

end Pieces

section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem extendMultiplication
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (hL : ∀ (η : ↑(pullback f f)), (pullback.fst f f ≫ f).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ η → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = η) →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        IsOpenImmersion
          (pullback.lift (f := f) (g := f) (U.ι ≫ pullback.fst f f) τ.1
            ((Category.assoc _ _ _).trans τ.2.symm)) ∧
        (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U.ι ≫ pullback.fst f f ≫ f) τ) e).1 =
          pullback.map (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
              (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst f f ≫ f)
                  ⟨pullback.snd f f, pullback.condition.symm⟩) e)).1)
    (hR : ∀ (η : ↑(pullback f f)), (pullback.fst f f ≫ f).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ η → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = η) →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        IsOpenImmersion
          (pullback.lift (f := f) (g := f) (U.ι ≫ pullback.fst f f) τ.1
            ((Category.assoc _ _ _).trans τ.2.symm)) ∧
        (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U.ι ≫ pullback.fst f f ≫ f) τ) e).1 =
          pullback.map (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
              (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst f f ≫ f)
                  ⟨pullback.snd f f, pullback.condition.symm⟩) e)
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)).1) :
    ∃ (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f),
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W) ∧
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R →
          y = p) →
        p ∈ W) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).1 =
        pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
            (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst f f ≫ f)
                ⟨pullback.snd f f, pullback.condition.symm⟩) e)).1 ∧
      IsOpenImmersion
        (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
          ((Category.assoc _ _ _).trans m.2.symm)) ∧
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R →
          y = p) →
        p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
          ((Category.assoc _ _ _).trans m.2.symm)).base) ∧
      IsOpenImmersion
        (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
          (m.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R →
          y = p) →
        p ∈ Set.range (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
          (m.2.trans (by rw [Category.assoc, pullback.condition]))).base) := by
  have : IsLocallyNoetherian (pullback f f) := LocallyOfFiniteType.isLocallyNoetherian
    (pullback.fst f f ≫ f)
  have : CompactSpace ↑(pullback f f) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f
    f ≫ f)
  have hL' : ∀ η : ↑(pullback f f), IsMaxSp (pullback.fst f f ≫ f) η →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        IsOpenImmersion (pullback.lift (f := f) (g := f) (U.ι ≫ pullback.fst f f) τ.1
          ((Category.assoc _ _ _).trans τ.2.symm)) ∧
        MulRel K LXK f e (NeronModelInfra.schemeHomOverComp (incl f U) (prj₁ f))
          (NeronModelInfra.schemeHomOverComp (incl f U) (prj₂ f)) τ := by
    intro η hη
    obtain ⟨U, hηU, τ, oi, hτ⟩ := hL η hη.1 hη.2
    exact ⟨U, hηU, τ, oi, (mulRel_iff_display U τ (prj₁ f) (prj₂ f)).mpr hτ⟩
  have hR' : ∀ η : ↑(pullback f f), IsMaxSp (pullback.fst f f ≫ f) η →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        IsOpenImmersion (pullback.lift (f := f) (g := f) (U.ι ≫ pullback.fst f f) τ.1
          ((Category.assoc _ _ _).trans τ.2.symm)) ∧
        MulRel K LXK f e (NeronModelInfra.schemeHomOverComp (incl f U) (prj₂ f))
          (NeronModelInfra.schemeHomOverComp (incl f U) (prj₁ f)) τ := by
    intro η hη
    obtain ⟨U, hηU, τ, oi, hτ⟩ := hR η hη.1 hη.2
    exact ⟨U, hηU, τ, oi, (mulRel_iff_display U τ (prj₂ f) (prj₁ f)).mpr hτ⟩
  have hσ := exists_sigma_of_right hR'
  have hloc : ∀ η : ↑(pullback f f), (pullback.fst f f ≫ f).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ η → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = η) →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        (genericFibreRestrict R K f (U.ι ≫ pullback.fst f f ≫ f) g).1 =
          pullback.map (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K) (pullback.fst f
            f ≫ f)
            (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ (muK K
              LXK f e).1 := by
    intro η h1 h2
    obtain ⟨U, hηU, τ, -, rel⟩ := hL' η ⟨h1, h2⟩
    refine ⟨U, hηU, τ, ?_⟩
    rw [(mulRel_iff_eq_comp_muK (incl f U) τ).mp rel, NeronModelInfra.schemeHomOverComp_coe,
      genericFibreRestrict_coe_eq_pullbackMap _ _ (incl f U) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)]
  obtain ⟨V, v, hV₁, hV₂, hvK⟩ :=
    NeronModelInfra.exists_opens_extension_of_forall_nhds_extension R K f (pullback.fst f f ≫ f)
      (muK K LXK f e)
      hloc
  have relv : MulRel K LXK f e (NeronModelInfra.schemeHomOverComp (incl f V) (prj₁ f))
      (NeronModelInfra.schemeHomOverComp (incl f V) (prj₂ f)) v := by
    rw [mulRel_iff_eq_comp_muK]
    apply Subtype.ext
    rw [hvK, NeronModelInfra.schemeHomOverComp_coe, genericFibreRestrict_coe_eq_pullbackMap _ _
      (incl f V)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)]
  have hVmax : ∀ x, IsMaxSp (pullback.fst f f ≫ f) x → x ∈ V := fun x hx =>
    hx.mem_of_forall_irreducibleComponents _ V hV₂
  choose UL hUL τL oiL relL using hL'
  choose UR hUR σR oiR relR using hσ
  let jP := pullback.fst (pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
  let Wη : ∀ η : ↑(pullback f f), IsMaxSp (pullback.fst f f ≫ f) η → (pullback f f).Opens :=
    fun η h => V ⊓ UL η h ⊓ UR η h
  let W : (pullback f f).Opens :=
    (V ⊓ jP.opensRange) ⊔ ⨆ (η : ↑(pullback f f)) (h : IsMaxSp (pullback.fst f f ≫ f) η), Wη η h
  have hWV : W ≤ V := sup_le inf_le_left (iSup₂_le fun η h => inf_le_left.trans inf_le_left)
  have hWηW : ∀ η h, Wη η h ≤ W := fun η h =>
    (le_iSup₂ (f := fun η (h : IsMaxSp (pullback.fst f f ≫ f) η) => Wη η h) η h).trans le_sup_right
  have hWηL : ∀ η h, Wη η h ≤ UL η h := fun η h => inf_le_left.trans inf_le_right
  have hWηR : ∀ η h, Wη η h ≤ UR η h := fun η h => inf_le_right
  let lWV : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) (V.ι ≫ pullback.fst f f ≫ f) :=
    ⟨(pullback f f).homOfLE hWV, by rw [Scheme.homOfLE_ι_assoc]⟩
  let m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f := NeronModelInfra.schemeHomOverComp lWV v
  have relm : MulRel K LXK f e (NeronModelInfra.schemeHomOverComp (incl f W) (prj₁ f))
      (NeronModelInfra.schemeHomOverComp (incl f W) (prj₂ f)) m := by
    have h := relv.comp lWV
    have e₁ : NeronModelInfra.schemeHomOverComp lWV (incl f V) = incl f W :=
      Subtype.ext ((pullback f f).homOfLE_ι hWV)
    rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, e₁] at h
    exact h
  have hW₁ : ∀ x : ↑(pullback f f), (pullback.fst f f ≫ f).base x ≠ IsLocalRing.closedPoint R → x
    ∈ W := by
    intro x hx
    apply TopologicalSpace.Opens.mem_sup.mpr
    left
    have hx' : x ∈ Set.range jP.base := by rw [range_fst_specGenericFibreInclusion]; exact hx
    exact TopologicalSpace.Opens.mem_inf.mpr ⟨hV₁ x hx, hx'⟩
  have hW₂ : ∀ x : ↑(pullback f f), IsMaxSp (pullback.fst f f ≫ f) x → x ∈ W := fun x hx =>
    hWηW x hx (TopologicalSpace.Opens.mem_inf.mpr
      ⟨TopologicalSpace.Opens.mem_inf.mpr ⟨hVmax x hx, hUL x hx⟩, hUR x hx⟩)
  let Φ := pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1 ((Category.assoc _ _
    _).trans m.2.symm)
  let Ψ := pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
    (m.2.trans (by rw [Category.assoc, pullback.condition]))
  have hΦloc : ∀ η h, IsOpenImmersion ((pullback f f).homOfLE (hWηW η h) ≫ Φ) := by
    intro η h
    have heq : (pullback f f).homOfLE (hWηW η h) ≫ Φ =
        (pullback f f).homOfLE (hWηL η h) ≫ pullback.lift (f := f) (g := f) ((UL η h).ι ≫
          pullback.fst f f)
          (τL η h).1 ((Category.assoc _ _ _).trans (τL η h).2.symm) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
          Scheme.homOfLE_ι_assoc,
          Scheme.homOfLE_ι_assoc]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
        exact restrict_eq_restrict (hWηW η h) (hWηL η h) m (τL η h) relm (relL η h)
    rw [heq]
    have : IsOpenImmersion (pullback.lift (f := f) (g := f)
        ((UL η h).ι ≫ pullback.fst f f) (τL η h).1
        ((Category.assoc _ _ _).trans (τL η h).2.symm)) := oiL η h
    infer_instance
  have hΨloc : ∀ η h, IsOpenImmersion ((pullback f f).homOfLE (hWηW η h) ≫ Ψ) := by
    intro η h
    have heq : (pullback f f).homOfLE (hWηW η h) ≫ Ψ =
        (pullback f f).homOfLE (hWηR η h) ≫ pullback.lift (f := f) (g := f) (σR η h).1
          ((UR η h).ι ≫ pullback.snd f f) ((σR η h).2.trans
            (by rw [Category.assoc, pullback.condition])) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
        exact restrict_eq_restrict (hWηW η h) (hWηR η h) m (σR η h) relm (relR η h)
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
          Scheme.homOfLE_ι_assoc,
          Scheme.homOfLE_ι_assoc]
    rw [heq]
    have : IsOpenImmersion (pullback.lift (f := f) (g := f)
        (σR η h).1 ((UR η h).ι ≫ pullback.snd f f)
        ((σR η h).2.trans (by rw [Category.assoc, pullback.condition]))) := oiR η h
    infer_instance
  let jW := pullback.fst (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
  have hgfW : IsOpenImmersion (genericFibreRestrict R K _ _ (incl f W)).1 := by
    rw [genericFibreRestrict_coe_eq_pullbackMap _ _ (incl f W) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)]
    exact MorphismProperty.pullbackMap (P := @IsOpenImmersion) (inferInstanceAs (IsOpenImmersion
      W.ι))
      (inferInstanceAs (IsOpenImmersion (𝟙 _))) rfl (Category.id_comp _).symm
  have hgm : genericFibreRestrict R K f _ m =
      NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K _ _ (incl f W)) (muK K LXK f e) :=
    (mulRel_iff_eq_comp_muK (incl f W) m).mp relm
  have hjWm : jW ≫ m.1 = (genericFibreRestrict R K _ _ (incl f W)).1 ≫ (muK K LXK f e).1 ≫
      pullback.fst f (specGenericFibreInclusion R K) := by
    rw [← genericFibreRestrict_coe_comp_fst R K f _ m, hgm, NeronModelInfra.schemeHomOverComp_coe,
      Category.assoc]
  have hjWι : jW ≫ W.ι = (genericFibreRestrict R K _ _ (incl f W)).1 ≫ jP :=
    (genericFibreRestrict_coe_comp_fst R K _ _ (incl f W)).symm
  have hΦgen : jW ≫ Φ = (genericFibreRestrict R K _ _ (incl f W)).1 ≫ (shL K f LXK e).1 ≫ jP := by
    apply pullback.hom_ext
    · have hra103 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hjWι; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra103); rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, ← fstK_coe, fstK_shL,
        genericFibreRestrict_coe_comp_fst, hra103]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, ← sndK_coe, sndK_shL,
        hjWm]
      rfl
  have hΨgen : jW ≫ Ψ = (genericFibreRestrict R K _ _ (incl f W)).1 ≫ (shR K f LXK e).1 ≫ jP := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, ← fstK_coe, fstK_shR,
        hjWm]
      rfl
    · have hra104 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hjWι; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra104); rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, ← sndK_coe, sndK_shR,
        genericFibreRestrict_coe_comp_fst, hra104]
  have hΦgen' : IsOpenImmersion (jW ≫ Φ) := by rw [hΦgen]; infer_instance
  have hΨgen' : IsOpenImmersion (jW ≫ Ψ) := by rw [hΨgen]; infer_instance
  have hcov : ∀ (Θ : (W : Scheme.{u}) ⟶ pullback f f), IsOpenImmersion (jW ≫ Θ) →
      (∀ η h, IsOpenImmersion ((pullback f f).homOfLE (hWηW η h) ≫ Θ)) →
      ∀ y : ↑W, ∃ (U : Scheme.{u}) (i : U ⟶ W) (_ : IsOpenImmersion i), y ∈ i.opensRange ∧
        IsOpenImmersion (i ≫ Θ) := by
    intro Θ hgen hloc' y
    rcases TopologicalSpace.Opens.mem_sup.mp y.2 with hy | hy
    · refine ⟨_, jW, inferInstance, ?_, hgen⟩
      change y ∈ Set.range jW.base
      rw [range_fst_specGenericFibreInclusion]
      have hy2 : y.1 ∈ Set.range jP.base := (TopologicalSpace.Opens.mem_inf.mp hy).2
      rw [range_fst_specGenericFibreInclusion] at hy2
      exact hy2
    · obtain ⟨η, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
      obtain ⟨hη, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
      refine ⟨_, (pullback f f).homOfLE (hWηW η hη), inferInstance, ?_, hloc' η hη⟩
      exact ⟨⟨y.1, hy⟩, by rw [Scheme.homOfLE_apply']; exact Subtype.ext rfl⟩
  have hagreeΦ : ∀ (O : (pullback f f).Opens) (b b' : (O : Scheme.{u}) ⟶ W), b ≫ Φ = O.ι → b' ≫ Φ
    = O.ι →
      b = b' := by
    intro O b b' hb hb'
    have hbf : ∀ {b : (O : Scheme.{u}) ⟶ W}, b ≫ Φ = O.ι → (b ≫ W.ι) ≫ pullback.fst f f = O.ι ≫
      pullback.fst f f :=
      fun {b} hb => by rw [← hb, Category.assoc, Category.assoc, pullback.lift_fst]
    have hbm : ∀ {b : (O : Scheme.{u}) ⟶ W}, b ≫ Φ = O.ι → b ≫ m.1 = O.ι ≫ pullback.snd f f :=
      fun {b} hb => by rw [← hb, Category.assoc, pullback.lift_snd]
    have key : ∀ (b : (O : Scheme.{u}) ⟶ W) (hb : b ≫ Φ = O.ι),
        MulRel K LXK f e (NeronModelInfra.schemeHomOverComp (incl f O) (prj₁ f))
          (NeronModelInfra.schemeHomOverComp (⟨b ≫ W.ι,
            by have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (hbf hb); (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra4); rw [Category.assoc, hra4]⟩ :
            SchemeHomOver (O.ι ≫ pullback.fst f f ≫ f) (pullback.fst f f ≫ f)) (prj₂ f))
          (NeronModelInfra.schemeHomOverComp (incl f O) (prj₂ f)) := by
      intro b hb
      let bO : SchemeHomOver (O.ι ≫ pullback.fst f f ≫ f) (W.ι ≫ pullback.fst f f ≫ f) :=
        ⟨b, by have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (hbf hb); (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra5); rw [hra5]⟩
      have h := relm.comp bO
      have e₁ : NeronModelInfra.schemeHomOverComp bO (NeronModelInfra.schemeHomOverComp (incl f W)
        (prj₁ f)) =
          NeronModelInfra.schemeHomOverComp (incl f O) (prj₁ f) := Subtype.ext
            (by
              change b ≫ (W.ι ≫ pullback.fst f f) =
                O.ι ≫ pullback.fst f f
              simpa only [Category.assoc] using hbf hb)
      have e₂ : NeronModelInfra.schemeHomOverComp bO m = NeronModelInfra.schemeHomOverComp (incl f
        O) (prj₂ f) :=
        Subtype.ext (hbm hb)
      rw [e₁, e₂, ← schemeHomOverComp_assoc] at h
      exact h
    have hτ := (key b hb).gfr_snd_eq (key b' hb') rfl rfl
    have h2 := congrArg Subtype.val
      (NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R K f (O.ι ≫
        pullback.fst f f ≫ f) hτ)
    simp only [NeronModelInfra.schemeHomOverComp_coe] at h2
    rw [← cancel_mono W.ι]
    apply pullback.hom_ext
    · rw [hbf hb, hbf hb']
    · simpa only [Category.assoc] using h2
  have hagreeΨ : ∀ (O : (pullback f f).Opens) (b b' : (O : Scheme.{u}) ⟶ W), b ≫ Ψ = O.ι → b' ≫ Ψ
    = O.ι →
      b = b' := by
    intro O b b' hb hb'
    have hbs : ∀ {b : (O : Scheme.{u}) ⟶ W}, b ≫ Ψ = O.ι → (b ≫ W.ι) ≫ pullback.snd f f = O.ι ≫
      pullback.snd f f :=
      fun {b} hb => by rw [← hb, Category.assoc, Category.assoc, pullback.lift_snd]
    have hbm : ∀ {b : (O : Scheme.{u}) ⟶ W}, b ≫ Ψ = O.ι → b ≫ m.1 = O.ι ≫ pullback.fst f f :=
      fun {b} hb => by rw [← hb, Category.assoc, pullback.lift_fst]
    have hover : ∀ {b : (O : Scheme.{u}) ⟶ W}, b ≫ Ψ = O.ι →
        (b ≫ W.ι) ≫ pullback.fst f f ≫ f = O.ι ≫ pullback.fst f f ≫ f := fun {b} hb => by
      have hra6 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (hbs hb); (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra6); rw [pullback.condition, Category.assoc, hra6]
    have key : ∀ (b : (O : Scheme.{u}) ⟶ W) (hb : b ≫ Ψ = O.ι),
        MulRel K LXK f e
          (NeronModelInfra.schemeHomOverComp (⟨b ≫ W.ι, hover hb⟩ :
            SchemeHomOver (O.ι ≫ pullback.fst f f ≫ f) (pullback.fst f f ≫ f)) (prj₁ f))
          (NeronModelInfra.schemeHomOverComp (incl f O) (prj₂ f))
          (NeronModelInfra.schemeHomOverComp (incl f O) (prj₁ f)) := by
      intro b hb
      let bO : SchemeHomOver (O.ι ≫ pullback.fst f f ≫ f) (W.ι ≫ pullback.fst f f ≫ f) :=
        ⟨b, by rw [← Category.assoc]; exact hover hb⟩
      have h := relm.comp bO
      have e₁ : NeronModelInfra.schemeHomOverComp bO (NeronModelInfra.schemeHomOverComp (incl f W)
        (prj₂ f)) =
          NeronModelInfra.schemeHomOverComp (incl f O) (prj₂ f) := Subtype.ext
            (by
              change b ≫ (W.ι ≫ pullback.snd f f) =
                O.ι ≫ pullback.snd f f
              simpa only [Category.assoc] using hbs hb)
      have e₂ : NeronModelInfra.schemeHomOverComp bO m = NeronModelInfra.schemeHomOverComp (incl f
        O) (prj₁ f) :=
        Subtype.ext (hbm hb)
      rw [e₁, e₂, ← schemeHomOverComp_assoc] at h
      exact h
    have hτ := (key b hb).gfr_fst_eq (key b' hb') rfl rfl
    have h2 := congrArg Subtype.val
      (NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R K f (O.ι ≫
        pullback.fst f f ≫ f) hτ)
    simp only [NeronModelInfra.schemeHomOverComp_coe] at h2
    rw [← cancel_mono W.ι]
    apply pullback.hom_ext
    · simpa only [Category.assoc] using h2
    · rw [hbs hb, hbs hb']
  have hΦ : IsOpenImmersion Φ :=
    IsOpenImmersion.of_forall_source_exists Φ (injective_of_local Φ (hcov Φ hΦgen' hΦloc) hagreeΦ)
      (hcov Φ hΦgen' hΦloc)
  have hΨ : IsOpenImmersion Ψ :=
    IsOpenImmersion.of_forall_source_exists Ψ (injective_of_local Ψ (hcov Ψ hΨgen' hΨloc) hagreeΨ)
      (hcov Ψ hΨgen' hΨloc)
  refine ⟨W, m, hW₁, fun x h1 h2 => hW₂ x ⟨h1, h2⟩, (mulRel_iff_display W m (prj₁ f) (prj₂ f)).mp
    relm, hΦ,
    fun y h1 h2 => ?_, hΨ, fun y h1 h2 => ?_⟩
  · exact maximal_mem_range W Φ (by rw [pullback.lift_fst_assoc, Category.assoc]) hW₂ y ⟨h1, h2⟩
  · exact maximal_mem_range W Ψ (by rw [pullback.lift_fst_assoc, m.2]) hW₂ y ⟨h1, h2⟩

end Main

end PartialMultiplication

end
end AbelianVarieties.NOSProofs.AssociativityRestriction

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology

universe u

noncomputable section

open AbelianVarieties.NOSProofs.AssociativityRestriction

theorem exists_partial_multiplication_of_translation_charts
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (hL : ∀ (η : ↑(pullback f f)), (pullback.fst f f ≫ f).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ η → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = η) →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        IsOpenImmersion
          (pullback.lift (f := f) (g := f) (U.ι ≫ pullback.fst f f) τ.1
            ((Category.assoc _ _ _).trans τ.2.symm)) ∧
        (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U.ι ≫ pullback.fst f f ≫ f) τ) e).1 =
          pullback.map (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
              (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst f f ≫ f)
                  ⟨pullback.snd f f, pullback.condition.symm⟩) e)).1)
    (hR : ∀ (η : ↑(pullback f f)), (pullback.fst f f ≫ f).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ η → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = η) →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        IsOpenImmersion
          (pullback.lift (f := f) (g := f) (U.ι ≫ pullback.fst f f) τ.1
            ((Category.assoc _ _ _).trans τ.2.symm)) ∧
        (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U.ι ≫ pullback.fst f f ≫ f) τ) e).1 =
          pullback.map (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
              (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst f f ≫ f)
                  ⟨pullback.snd f f, pullback.condition.symm⟩) e)
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)).1) :
    ∃ (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f),
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W) ∧
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R →
          y = p) →
        p ∈ W) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).1 =
        pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
            (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst f f ≫ f)
                ⟨pullback.snd f f, pullback.condition.symm⟩) e)).1 ∧
      IsOpenImmersion
        (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
          ((Category.assoc _ _ _).trans m.2.symm)) ∧
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R →
          y = p) →
        p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
          ((Category.assoc _ _ _).trans m.2.symm)).base) ∧
      IsOpenImmersion
        (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
          (m.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R →
          y = p) →
        p ∈ Set.range (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
          (m.2.trans (by rw [Category.assoc, pullback.condition]))).base) :=
  PartialMultiplication.extendMultiplication K LXK f e hL hR

end
end NeronModelInfra
end

section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem exists_groupLaw_of_partial_multiplication
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hXk : ∃ x : X, f.base x = IsLocalRing.closedPoint R)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (hW₁ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W)
    (hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ W)
    (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).1 =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).1)
    (hΦ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)).base)
    (hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))).base) :
    ∃ (X' : X.Opens) (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (jY : SchemeHomOver (X'.ι ≫ f) g) (e' : SchemeHomOver (pullback.snd g
        (specGenericFibreInclusion R K)) gK),
      (∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X') ∧
      (∀ x : X, f.base x = IsLocalRing.closedPoint R →
        (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X') ∧
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
      IsOpenImmersion jY.1 ∧
      (∀ b : B, g.base b ≠ IsLocalRing.closedPoint R → b ∈ Set.range jY.1.base) ∧
      (∀ b : B, g.base b = IsLocalRing.closedPoint R →
        (∀ y : B, y ⤳ b → g.base y = IsLocalRing.closedPoint R → y = b) → b ∈ Set.range jY.1.base) ∧
      IsIso e'.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e' =
          LXK.mul t (NeronModelInfra.schemeHomOverComp x e') (NeronModelInfra.schemeHomOverComp y
            e')) ∧
      NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K g (X'.ι ≫ f) jY) e' =
        NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩) e :=
          by
  obtain ⟨X', U, hUW, hX'₁, hX'₂, hU₁, hU₂, hU₃⟩ :=
    NeronModelInfra.exists_opens_forall_dense_preimage_fibre_of_isOpenImmersion_lift_mul
      K LXK f e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂
  obtain ⟨B, g, LB, jY, e', hg₁, hg₂, hg₃, hg₄, hjY, hjY₁, hjY₂, he', hhom, hcompat, -⟩ :=
    NeronModelInfra.exists_groupLaw_of_dense_fibres
      K LXK f hXk e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂ X' U hUW hX'₁ hX'₂ hU₁ hU₂ hU₃
  exact ⟨X', B, g, LB, jY, e', hX'₁, hX'₂, hg₁, hg₂, hg₃, hg₄, hjY, hjY₁, hjY₂, he', hhom, hcompat⟩

end NeronModelInfra
end

section

namespace AbelianVarieties.NOSProofs.TranslationGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace TranslationExtension

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

noncomputable def prodMap {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g) :
    pullback z f ⟶ pullback z g :=
  pullback.map z f z g (𝟙 Z) j.1 (𝟙 _) ((Category.comp_id _).trans (Category.id_comp z).symm)
    ((Category.comp_id _).trans j.2.symm)

omit [IsDomain R] [IsDiscreteValuationRing R] in
@[simp]
theorem prodMap_fst {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g) :
    prodMap z f g j ≫ pullback.fst z g = pullback.fst z f := by
  rw [prodMap, pullback.map, pullback.lift_fst, Category.comp_id]

omit [IsDomain R] [IsDiscreteValuationRing R] in
@[simp] theorem prodMap_fst_assoc {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g) {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    prodMap z f g j ≫ pullback.fst z g ≫ hassoc = pullback.fst z f ≫ hassoc := by
  have hreassoc : prodMap z f g j ≫ pullback.fst z g = pullback.fst z f := by first | exact prodMap_fst .. | (apply prodMap_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

omit [IsDomain R] [IsDiscreteValuationRing R] in
@[simp]
theorem prodMap_snd {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g) :
    prodMap z f g j ≫ pullback.snd z g = pullback.snd z f ≫ j.1 := by
  rw [prodMap, pullback.map, pullback.lift_snd]

omit [IsDomain R] [IsDiscreteValuationRing R] in
@[simp] theorem prodMap_snd_assoc {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g) {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    prodMap z f g j ≫ pullback.snd z g ≫ hassoc = pullback.snd z f ≫ j.1 ≫ hassoc := by
  have hreassoc : prodMap z f g j ≫ pullback.snd z g = pullback.snd z f ≫ j.1 := by first | exact prodMap_snd .. | (apply prodMap_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem isOpenImmersion_prodMap {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g)
    [IsOpenImmersion j.1] : IsOpenImmersion (prodMap z f g j) :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) (IsOpenImmersion.of_isIso (𝟙 Z)) ‹_›
    (Category.id_comp z).symm j.2.symm

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem range_prodMap {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g) :
    Set.range (prodMap z f g j).base = (pullback.snd z g).base ⁻¹' Set.range j.1.base := by
  have h := Scheme.Pullback.range_map z f z g (𝟙 Z) j.1 (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp z).symm) ((Category.comp_id _).trans j.2.symm)
  change Set.range (prodMap z f g j).base = _ at h
  rw [h]
  have hid : Set.range (𝟙 Z) = Set.univ :=
    Set.range_eq_univ.mpr fun x => ⟨x, rfl⟩
  rw [hid, Set.preimage_univ, Set.univ_inter]

theorem exists_preimage_maximal {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z]
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g)
    [IsOpenImmersion j.1]
    (hj₂ : ∀ b : B, g.base b = IsLocalRing.closedPoint R →
      (∀ y : B, y ⤳ b → g.base y = IsLocalRing.closedPoint R → y = b) → b ∈ Set.range j.1.base)
    (η' : ↑(pullback z g)) (hη' : (pullback.fst z g ≫ z).base η' = IsLocalRing.closedPoint R)
    (hmax' : ∀ y : ↑(pullback z g), y ⤳ η' → (pullback.fst z g ≫ z).base y =
      IsLocalRing.closedPoint R →
      y = η') :
    ∃ η : ↑(pullback z f), (prodMap z f g j).base η = η' ∧
      (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R ∧
      (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y
        = η) := by
  have : IsOpenImmersion (prodMap z f g j) := isOpenImmersion_prodMap z f g j
  have hb : g.base ((pullback.snd z g).base η') = IsLocalRing.closedPoint R := by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition]; exact hη'
  have hbmax : ∀ y : B, y ⤳ (pullback.snd z g).base η' → g.base y = IsLocalRing.closedPoint R →
      y = (pullback.snd z g).base η' := by
    intro y hy hys
    obtain ⟨x, hx, hxy⟩ := Flat.generalizingMap (pullback.snd z g) hy
    have hxs : (pullback.fst z g ≫ z).base x = IsLocalRing.closedPoint R := by
      rw [pullback.condition, Scheme.Hom.comp_apply, hxy]; exact hys
    rw [← hxy, hmax' x hx hxs]
  have hmem : η' ∈ Set.range (prodMap z f g j).base := by
    rw [range_prodMap]
    exact hj₂ _ hb hbmax
  obtain ⟨η, hη⟩ := hmem
  refine ⟨η, hη, ?_, ?_⟩
  · rw [← prodMap_fst z f g j, Category.assoc, Scheme.Hom.comp_apply, hη]; exact hη'
  · intro y hy hys
    apply (prodMap z f g j).isOpenEmbedding.injective
    rw [hη]
    apply hmax' _ ((hy.map (prodMap z f g j).base.hom.continuous).trans (hη ▸ specializes_rfl))
    rw [← prodMap_fst z f g j, Category.assoc, Scheme.Hom.comp_apply] at hys
    exact hys

noncomputable def prodMapOver {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g) :
    SchemeHomOver (pullback.fst z f ≫ z) (pullback.fst z g ≫ z) :=
  ⟨prodMap z f g j, by rw [prodMap_fst_assoc]⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
@[local simp]
theorem prodMapOver_coe {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R)) (j : SchemeHomOver f g) :
    (prodMapOver z f g j).1 = prodMap z f g j :=
  rfl

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem transport_twistK
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (LB : RelativeGroupLaw R g) (j : SchemeHomOver f g)
    (e' : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
    (hhom : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
        (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
      NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e' =
        LXK.mul t (NeronModelInfra.schemeHomOverComp x e') (NeronModelInfra.schemeHomOverComp y e'))
    (hcompat : NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K g f j) e' = e)
    (uK' : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
      (pullback.snd g (specGenericFibreInclusion R K))) :
    NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K (pullback.fst z g ≫ z) (pullback.fst z f ≫ z) (prodMapOver z f g
          j))
        (NeronModelInfra.schemeHomOverComp
          ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z) (specGenericFibreInclusion
            R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK')
            (genericFibreRestrict R K g (pullback.fst z g ≫ z)
              ⟨pullback.snd z g, pullback.condition.symm⟩)) e') =
      LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩)
          (NeronModelInfra.schemeHomOverComp uK' e'))
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (pullback.fst z f ≫ z) ⟨pullback.snd z f,
            pullback.condition.symm⟩)
          e) := by
  have h1 : NeronModelInfra.schemeHomOverComp (prodMapOver z f g j)
      (⟨pullback.fst z g, rfl⟩ : SchemeHomOver (pullback.fst z g ≫ z) z) =
        (⟨pullback.fst z f, rfl⟩ : SchemeHomOver (pullback.fst z f ≫ z) z) :=
    Subtype.ext (prodMap_fst z f g j)
  have h2 : NeronModelInfra.schemeHomOverComp (prodMapOver z f g j)
      (⟨pullback.snd z g, pullback.condition.symm⟩ : SchemeHomOver (pullback.fst z g ≫ z) g) =
        NeronModelInfra.schemeHomOverComp
          (⟨pullback.snd z f, pullback.condition.symm⟩ : SchemeHomOver (pullback.fst z f ≫ z) f) j
            :=
    Subtype.ext (prodMap_snd z f g j)
  rw [hhom]
  have hnat : ∀ (a b : SchemeHomOver (pullback.snd (pullback.fst z g ≫ z)
    (specGenericFibreInclusion R K)) gK),
      NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K (pullback.fst z g ≫ z) (pullback.fst z f ≫ z) (prodMapOver z f g
          j))
        (LXK.mul _ a b) =
      LXK.mul _
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K (pullback.fst z g ≫ z) (pullback.fst z f ≫ z) (prodMapOver z f
            g j)) a)
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K (pullback.fst z g ≫ z) (pullback.fst z f ≫ z) (prodMapOver z f
            g j)) b) := by
    intro a b
    exact LXK.mul_natural _ _ _
      (genericFibreRestrict R K (pullback.fst z g ≫ z) (pullback.fst z f ≫ z) (prodMapOver z f g
        j)).2 a b
  rw [hnat]
  congr 1
  · rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, ←
      genericFibreRestrict_schemeHomOverComp, h1,
      schemeHomOverComp_assoc]
  · rw [← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp, h2,
      genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc, hcompat]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem genericFibreRestrict_fst_assoc {P Q W : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R))
    (q : Q ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver q p) (h : P ⟶ W) :
    (genericFibreRestrict R K p q φ).1 ≫ pullback.fst p (specGenericFibreInclusion R K) ≫ h =
      pullback.fst q (specGenericFibreInclusion R K) ≫ φ.1 ≫ h := by
  rw [← Category.assoc, genericFibreRestrict_coe_comp_fst, Category.assoc]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem restrict_comp_genericFibre {P P' : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R))
    (p' : P' ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver p p') (U : P.Opens) (U' : P'.Opens)
    (ψ : SchemeHomOver (U'.ι ≫ p') (U.ι ≫ p)) (hψ : ψ.1 ≫ U.ι ≫ φ.1 = U'.ι) :
    (genericFibreRestrict R K (U.ι ≫ p) (U'.ι ≫ p') ψ).1 ≫
      pullback.map (U.ι ≫ p) (specGenericFibreInclusion R K) p (specGenericFibreInclusion R K) U.ι
        (𝟙 _)
        (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
      (genericFibreRestrict R K p' p φ).1 =
    pullback.map (U'.ι ≫ p') (specGenericFibreInclusion R K) p' (specGenericFibreInclusion R K)
      U'.ι (𝟙 _)
        (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      genericFibreRestrict_coe_comp_fst,
      genericFibreRestrict_fst_assoc, hψ]
  · simp only [Category.assoc, pullback.lift_snd, genericFibreRestrict_coe_comp_snd,
      Category.comp_id]

omit [IsFractionRing R K] in
theorem twist
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {Z X B : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z]
    (f : X ⟶ Spec (CommRingCat.of R)) (g : B ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (LB : RelativeGroupLaw R g) (j : SchemeHomOver f g) [IsOpenImmersion j.1]
    (hj₂ : ∀ b : B, g.base b = IsLocalRing.closedPoint R →
      (∀ y : B, y ⤳ b → g.base y = IsLocalRing.closedPoint R → y = b) → b ∈ Set.range j.1.base)
    (e' : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK) [IsIso e'.1]
    (hhom : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
        (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
      NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e' =
        LXK.mul t (NeronModelInfra.schemeHomOverComp x e') (NeronModelInfra.schemeHomOverComp y e'))
    (hcompat : NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K g f j) e' = e)
    (hL : ∀ (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
      (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y
        = η) →
      ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
        (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
          pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                  ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (uK' : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
      (pullback.snd g (specGenericFibreInclusion R K)))
    (η' : ↑(pullback z g)) (hη' : (pullback.fst z g ≫ z).base η' = IsLocalRing.closedPoint R)
    (hmax' : ∀ y : ↑(pullback z g), y ⤳ η' → (pullback.fst z g ≫ z).base y =
      IsLocalRing.closedPoint R →
      y = η') :
    ∃ (U' : (pullback z g).Opens) (_ : η' ∈ U') (τ' : SchemeHomOver (U'.ι ≫ pullback.fst z g ≫ z)
      g),
      (genericFibreRestrict R K g (U'.ι ≫ pullback.fst z g ≫ z) τ').1 =
        pullback.map (U'.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U'.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z) (specGenericFibreInclusion
            R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK')
            (genericFibreRestrict R K g (pullback.fst z g ≫ z)
              ⟨pullback.snd z g, pullback.condition.symm⟩)).1 := by
  have : IsOpenImmersion (prodMap z f g j) := isOpenImmersion_prodMap z f g j
  obtain ⟨η, hη, hηs, hηmax⟩ := exists_preimage_maximal z f g j hj₂ η' hη' hmax'
  obtain ⟨U, hηU, τ, hτK⟩ := hL (NeronModelInfra.schemeHomOverComp uK' e') η hηs hηmax
  have hinv : ((prodMap z f g j).isoImage U).inv ≫ U.ι ≫ prodMap z f g j = ((prodMap z f g j) ''ᵁ
    U).ι :=
    (prodMap z f g j).isoImage_inv_ι U
  let ψ : SchemeHomOver (((prodMap z f g j) ''ᵁ U).ι ≫ pullback.fst z g ≫ z) (U.ι ≫ pullback.fst z
    f ≫ z) :=
    ⟨((prodMap z f g j).isoImage U).inv,
      by rw [← hinv, Category.assoc, Category.assoc, prodMap_fst_assoc]⟩
  refine ⟨(prodMap z f g j) ''ᵁ U, ?_,
    NeronModelInfra.schemeHomOverComp ψ (NeronModelInfra.schemeHomOverComp τ j), ?_⟩
  · rw [← hη]; exact ⟨η, hηU, rfl⟩
  rw [← cancel_mono e'.1]
  have hgen : genericFibreRestrict R K g _
      (NeronModelInfra.schemeHomOverComp ψ (NeronModelInfra.schemeHomOverComp τ j)) =
      NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K _ _ ψ)
        (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f _ τ)
          (genericFibreRestrict R K g f j)) := by
    rw [genericFibreRestrict_schemeHomOverComp, genericFibreRestrict_schemeHomOverComp]
  have hτK' := hτK
  rw [NeronModelInfra.schemeHomOverComp_coe,
    show e.1 = (genericFibreRestrict R K g f j).1 ≫ e'.1 by
      rw [← hcompat, NeronModelInfra.schemeHomOverComp_coe]] at hτK'
  have htr := congrArg Subtype.val (transport_twistK K LXK z f g e LB j e' hhom hcompat uK')
  simp only [NeronModelInfra.schemeHomOverComp_coe] at htr
  rw [hgen]
  simp only [NeronModelInfra.schemeHomOverComp_coe, Category.assoc]
  rw [hτK', ← htr,
    ← restrict_comp_genericFibre K (pullback.fst z f ≫ z) (pullback.fst z g ≫ z) (prodMapOver z f g
      j) U _ ψ
      hinv]
  simp only [Category.assoc]

end TranslationExtension

namespace TranslationExtension

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem map_maximal {P Q : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R)) (q : Q ⟶ Spec
    (CommRingCat.of R))
    (φ : SchemeHomOver p q) [IsOpenImmersion φ.1] (η : P) (hη : p.base η = IsLocalRing.closedPoint
      R)
    (hmax : ∀ y : P, y ⤳ η → p.base y = IsLocalRing.closedPoint R → y = η) :
    q.base (φ.1.base η) = IsLocalRing.closedPoint R ∧
      ∀ y : Q, y ⤳ φ.1.base η → q.base y = IsLocalRing.closedPoint R → y = φ.1.base η := by
  refine ⟨by rw [← Scheme.Hom.comp_apply, φ.2]; exact hη, fun y hy hys => ?_⟩
  obtain ⟨y₁, rfl⟩ : y ∈ Set.range φ.1.base := hy.mem_open (IsOpenImmersion.isOpen_range φ.1) ⟨η,
    rfl⟩
  rw [hmax y₁ ((φ.1.isOpenEmbedding.isInducing.specializes_iff).1 hy)
    (by rw [← φ.2, Scheme.Hom.comp_apply]; exact hys)]

theorem maximal_of_opens {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R)) (U : P.Opens) (η : P)
    (hηU : η ∈ U)
    (hmax : ∀ y : P, y ⤳ η → p.base y = IsLocalRing.closedPoint R → y = η) :
    ∀ y : ↑U, y ⤳ (⟨η, hηU⟩ : ↑U) → (U.ι ≫ p).base y = IsLocalRing.closedPoint R → y = ⟨η, hηU⟩ :=
      by
  intro y hy hys
  apply U.ι.isOpenEmbedding.injective
  have h := hmax (U.ι.base y) (hy.map U.ι.base.hom.continuous)
    (by rw [← Scheme.Hom.comp_apply]; exact hys)
  exact h

theorem snd_maximal {Z X : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z]
    (f : X ⟶ Spec (CommRingCat.of R)) (θ : ↑(pullback z f))
    (hθ : (pullback.fst z f ≫ z).base θ = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ θ → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint
      R → y = θ) :
    f.base ((pullback.snd z f).base θ) = IsLocalRing.closedPoint R ∧
      ∀ y : X, y ⤳ (pullback.snd z f).base θ → f.base y = IsLocalRing.closedPoint R →
        y = (pullback.snd z f).base θ := by
  refine ⟨by rw [← Scheme.Hom.comp_apply, ← pullback.condition]; exact hθ, fun y hy hys => ?_⟩
  obtain ⟨x, hx, hxy⟩ := Flat.generalizingMap (pullback.snd z f) hy
  have hxs : (pullback.fst z f ≫ z).base x = IsLocalRing.closedPoint R := by
    rw [pullback.condition, Scheme.Hom.comp_apply, hxy]; exact hys
  rw [← hxy, hmax x hx hxs]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem genericFibre_comp_restrict {P P' : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R))
    (p' : P' ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver p' p) (U : P.Opens) (U' : P'.Opens)
    (ψ : SchemeHomOver (U'.ι ≫ p') (U.ι ≫ p)) (hψ : ψ.1 ≫ U.ι = U'.ι ≫ φ.1) :
    (genericFibreRestrict R K (U.ι ≫ p) (U'.ι ≫ p') ψ).1 ≫
      pullback.map (U.ι ≫ p) (specGenericFibreInclusion R K) p (specGenericFibreInclusion R K) U.ι
        (𝟙 _)
        (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) =
    pullback.map (U'.ι ≫ p') (specGenericFibreInclusion R K) p' (specGenericFibreInclusion R K)
      U'.ι (𝟙 _)
        (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
      (genericFibreRestrict R K p p' φ).1 := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, genericFibreRestrict_coe_comp_fst,
      genericFibreRestrict_fst_assoc, pullback.lift_fst_assoc, hψ]
  · simp only [Category.assoc, pullback.lift_snd, genericFibreRestrict_coe_comp_snd,
      Category.comp_id]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
theorem transport_mulK
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {Z X : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) (X' : X.Opens)
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK) :
    NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K (pullback.fst z f ≫ z) (pullback.fst z (X'.ι ≫ f) ≫ z)
          (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩))
        (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst z f ≫ z) ⟨pullback.snd z f,
              pullback.condition.symm⟩)
            e)) =
      LXK.mul (pullback.snd (pullback.fst z (X'.ι ≫ f) ≫ z) (specGenericFibreInclusion R K))
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K z (pullback.fst z (X'.ι ≫ f) ≫ z) ⟨pullback.fst z (X'.ι ≫ f),
            rfl⟩) uK)
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K (X'.ι ≫ f) (pullback.fst z (X'.ι ≫ f) ≫ z)
            ⟨pullback.snd z (X'.ι ≫ f), pullback.condition.symm⟩)
          (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩)
            e)) := by
  have h1 : NeronModelInfra.schemeHomOverComp (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩)
      (⟨pullback.fst z f, rfl⟩ : SchemeHomOver (pullback.fst z f ≫ z) z) =
        (⟨pullback.fst z (X'.ι ≫ f), rfl⟩ : SchemeHomOver (pullback.fst z (X'.ι ≫ f) ≫ z) z) :=
    Subtype.ext (prodMap_fst z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩)
  have h2 : NeronModelInfra.schemeHomOverComp (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩)
      (⟨pullback.snd z f, pullback.condition.symm⟩ : SchemeHomOver (pullback.fst z f ≫ z) f) =
        NeronModelInfra.schemeHomOverComp
          (⟨pullback.snd z (X'.ι ≫ f), pullback.condition.symm⟩ :
            SchemeHomOver (pullback.fst z (X'.ι ≫ f) ≫ z) (X'.ι ≫ f))
          (⟨X'.ι, rfl⟩ : SchemeHomOver (X'.ι ≫ f) f) :=
    Subtype.ext (prodMap_snd z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩)
  have hnat : ∀ (a b : SchemeHomOver (pullback.snd (pullback.fst z f ≫ z)
    (specGenericFibreInclusion R K)) gK),
      NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K (pullback.fst z f ≫ z) (pullback.fst z (X'.ι ≫ f) ≫ z)
          (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩))
        (LXK.mul _ a b) =
      LXK.mul _
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K (pullback.fst z f ≫ z) (pullback.fst z (X'.ι ≫ f) ≫ z)
            (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩)) a)
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K (pullback.fst z f ≫ z) (pullback.fst z (X'.ι ≫ f) ≫ z)
            (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩)) b) := by
    intro a b
    exact LXK.mul_natural _ _ _
      (genericFibreRestrict R K (pullback.fst z f ≫ z) (pullback.fst z (X'.ι ≫ f) ≫ z)
        (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩)).2 a b
  rw [hnat]
  congr 1
  · rw [← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp, h1]
  · rw [← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp, h2,
      genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc]

omit [IsFractionRing R K] in
theorem restrict_translation
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {Z X : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z]
    (f : X ⟶ Spec (CommRingCat.of R)) (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion
      R K)) gK)
    (X' : X.Opens)
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hL : ∀ (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
      (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y
        = η) →
      ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
        IsOpenImmersion
          (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
            ((Category.assoc _ _ _).trans τ.2.symm)) ∧
        (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
          pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
              (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
              (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
            (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
              (NeronModelInfra.schemeHomOverComp
                (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                  ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η₁ : ↑(pullback z (X'.ι ≫ f)))
    (hη₁ : (pullback.fst z (X'.ι ≫ f) ≫ z).base η₁ = IsLocalRing.closedPoint R)
    (hmax₁ : ∀ y : ↑(pullback z (X'.ι ≫ f)), y ⤳ η₁ →
      (pullback.fst z (X'.ι ≫ f) ≫ z).base y = IsLocalRing.closedPoint R → y = η₁) :
    ∃ (U₁ : (pullback z (X'.ι ≫ f)).Opens) (_ : η₁ ∈ U₁)
      (τ₁ : SchemeHomOver (U₁.ι ≫ pullback.fst z (X'.ι ≫ f) ≫ z) (X'.ι ≫ f)),
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K (X'.ι ≫ f) (U₁.ι ≫ pullback.fst z (X'.ι ≫ f) ≫ z) τ₁)
          (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩)
            e)).1 =
        pullback.map (U₁.ι ≫ pullback.fst z (X'.ι ≫ f) ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z (X'.ι ≫ f) ≫ z) (specGenericFibreInclusion R K) U₁.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst z (X'.ι ≫ f) ≫ z) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z (X'.ι ≫ f) ≫ z) ⟨pullback.fst z (X'.ι ≫
                f), rfl⟩) uK)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K (X'.ι ≫ f) (pullback.fst z (X'.ι ≫ f) ≫ z)
                ⟨pullback.snd z (X'.ι ≫ f), pullback.condition.symm⟩)
              (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι,
                rfl⟩) e))).1 := by
  have hQ : IsOpenImmersion (prodMap z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩) := isOpenImmersion_prodMap z
    (X'.ι ≫ f) f _
  have hQ' : IsOpenImmersion (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩).1 := hQ
  obtain ⟨hη, hmax⟩ := map_maximal (pullback.fst z (X'.ι ≫ f) ≫ z) (pullback.fst z f ≫ z)
    (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩) η₁ hη₁ hmax₁
  simp only [prodMapOver_coe] at hη hmax
  obtain ⟨U, hηU, τ, hoi, hτK⟩ := hL uK _ hη hmax
  let u : (U : Scheme.{u}) := ⟨(prodMap z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩).base η₁, hηU⟩
  have hτη : τ.1.base u ∈ X' := by
    let Φ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) (pullback.fst z f ≫ z) :=
      ⟨pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1 ((Category.assoc _ _ _).trans
        τ.2.symm),
        by rw [pullback.lift_fst_assoc, Category.assoc]⟩
    have : IsOpenImmersion Φ.1 := hoi
    have hu : (U.ι ≫ pullback.fst z f ≫ z).base u = IsLocalRing.closedPoint R := hη
    obtain ⟨hθ, hθmax⟩ := map_maximal (U.ι ≫ pullback.fst z f ≫ z)
      (pullback.fst z f ≫ z) Φ u hu
      (maximal_of_opens (pullback.fst z f ≫ z) U _ hηU hmax)
    obtain ⟨hs, hsmax⟩ := snd_maximal z f _ hθ hθmax
    have hΦsnd : Φ.1 ≫ pullback.snd z f = τ.1 := pullback.lift_snd _ _ _
    have hsnd : (pullback.snd z f).base (Φ.1.base u) = τ.1.base u :=
      congrArg (fun h : (U : Scheme.{u}) ⟶ X => h.base u) hΦsnd
    rw [hsnd] at hs hsmax
    exact hX'₂ _ hs hsmax
  let V : (↑U : Scheme.{u}).Opens := τ.1 ⁻¹ᵁ X'
  let U₀ : (pullback z f).Opens := U.ι ''ᵁ V
  let U₁ : (pullback z (X'.ι ≫ f)).Opens := (prodMap z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩) ⁻¹ᵁ U₀
  have hη₁U₁ : η₁ ∈ U₁ := by
    change (prodMap z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩).base η₁ ∈ U.ι ''ᵁ V
    exact ⟨⟨_, hηU⟩, hτη, rfl⟩
  have hr₁ : Set.range (U₁.ι ≫ prodMap z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩).base ⊆ Set.range U.ι.base := by
    rintro _ ⟨u₁, rfl⟩
    obtain ⟨v, -, hv⟩ : (prodMap z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩).base (U₁.ι.base u₁) ∈ (U₀ : Set _) :=
      u₁.2
    exact ⟨v, by rw [Scheme.Hom.comp_apply]; exact hv⟩
  let l₁ : (↑U₁ : Scheme.{u}) ⟶ ↑U := IsOpenImmersion.lift U.ι (U₁.ι ≫ prodMap z (X'.ι ≫ f) f
    ⟨X'.ι, rfl⟩) hr₁
  have hl₁ : l₁ ≫ U.ι = U₁.ι ≫ prodMap z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩ := IsOpenImmersion.lift_fac _ _ _
  have hl₁V : ∀ u₁ : ↑U₁, l₁.base u₁ ∈ V := by
    intro u₁
    obtain ⟨v, hvV, hv⟩ : (prodMap z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩).base (U₁.ι.base u₁) ∈ (U₀ : Set _)
      := u₁.2
    have : v = l₁.base u₁ := by
      apply U.ι.isOpenEmbedding.injective
      have h' : U.ι.base (l₁.base u₁) = (prodMap z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩).base (U₁.ι.base u₁)
        := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hl₁]
      exact hv.trans h'.symm
    exact this ▸ hvV
  have hr₂ : Set.range (l₁ ≫ τ.1).base ⊆ Set.range X'.ι.base := by
    rintro _ ⟨u₁, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hl₁V u₁
  let τv : (↑U₁ : Scheme.{u}) ⟶ ↑X' := IsOpenImmersion.lift X'.ι (l₁ ≫ τ.1) hr₂
  have hτv : τv ≫ X'.ι = l₁ ≫ τ.1 := IsOpenImmersion.lift_fac _ _ _
  let lam : SchemeHomOver (U₁.ι ≫ pullback.fst z (X'.ι ≫ f) ≫ z) (U.ι ≫ pullback.fst z f ≫ z) :=
    ⟨l₁, by have hra7 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hl₁; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra7); rw [hra7, prodMap_fst_assoc]⟩
  let τ₁ : SchemeHomOver (U₁.ι ≫ pullback.fst z (X'.ι ≫ f) ≫ z) (X'.ι ≫ f) :=
    ⟨τv, by have hra8 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hτv; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra8); have hra9 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hl₁; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra9); rw [hra8, τ.2, hra9, prodMap_fst_assoc]⟩
  have hτ₁ : NeronModelInfra.schemeHomOverComp τ₁ (⟨X'.ι, rfl⟩ : SchemeHomOver (X'.ι ≫ f) f) =
      NeronModelInfra.schemeHomOverComp lam τ :=
    Subtype.ext hτv
  refine ⟨U₁, hη₁U₁, τ₁, ?_⟩
  have htr := congrArg Subtype.val (transport_mulK K LXK z f e X' uK)
  simp only [NeronModelInfra.schemeHomOverComp_coe] at htr
  have hra105 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _
    (genericFibre_comp_restrict K (pullback.fst z f ≫ z) (pullback.fst z (X'.ι ≫ f) ≫ z) (prodMapOver z (X'.ι ≫ f) f ⟨X'.ι, rfl⟩) U U₁ lam hl₁)
  (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra105)
  rw [← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp, hτ₁,
    genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc,
      NeronModelInfra.schemeHomOverComp_coe, hτK,
    hra105, htr]

theorem main [HenselianLocalRing R]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK) (hcomm : LXK.IsCommutative)
    (M : ModelFamily R K gK) (hfin : Finite M.ι)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
      IsIso e.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
          LXK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y
            e)) ∧
      (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
          (pullback.snd g (specGenericFibreInclusion R K)))
        (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R →
          y = η) →
        ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
          (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).1 =
            pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z)
                (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
                (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                  ⟨pullback.snd z g, pullback.condition.symm⟩)).1) := by
  obtain ⟨X, f, e, hsm, hsep, hloft, hqc, hXk, he, hL, hR⟩ :=
    NeronModelInfra.exists_model_with_translation_charts
      K LXK hcomm M hfin hM hpts
  have : Smooth f := hsm
  have : IsSeparated f := hsep
  have : LocallyOfFiniteType f := hloft
  have : QuasiCompact f := hqc
  have : IsIso e.1 := he
  obtain ⟨W, m, hW₁, hW₂, hmK, hΦ, hΦ₂, hΨ, hΨ₂⟩ :=
    NeronModelInfra.exists_partial_multiplication_of_translation_charts
      K LXK f e (hL X f e) (hR X f e)
  obtain ⟨X', B, g, LB, jY, e', -, hX'₂, hg₁, hg₂, hg₃, hg₄, hjY, -, hjY₂, he', hhom, hcompat⟩ :=
    NeronModelInfra.exists_groupLaw_of_partial_multiplication
      K LXK f hXk e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂
  have : IsOpenImmersion jY.1 := hjY
  have : IsIso e'.1 := he'
  refine ⟨B, g, LB, e', hg₁, hg₂, hg₃, hg₄, he', hhom, ?_⟩
  intro Z z _ _ uK' η' hη' hmax'
  exact twist K LXK z (X'.ι ≫ f) g
    (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩) e) LB jY
      hjY₂ e'
    hhom hcompat (restrict_translation K LXK z f e X' hX'₂ (fun uK η hηs hηmax => hL Z z uK η hηs
      hηmax))
    uK' η' hη' hmax'

end TranslationExtension

end AbelianVarieties.NOSProofs.TranslationGroupLaw

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology

universe u

noncomputable section

open AbelianVarieties.NOSProofs.TranslationGroupLaw

theorem exists_groupLaw_with_translation_extensions
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK) (hcomm : LXK.IsCommutative)
    (M : ModelFamily R K gK) (hfin : Finite M.ι)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
      IsIso e.1 ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
          LXK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y
            e)) ∧
      (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
          (pullback.snd g (specGenericFibreInclusion R K)))
        (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R →
          y = η) →
        ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
          (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).1 =
            pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z)
                (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
                (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                  ⟨pullback.snd z g, pullback.condition.symm⟩)).1) :=
  TranslationExtension.main K LXK hcomm M hfin hM hpts

end
end NeronModelInfra
end

end Src_DotTwoNeronPort289

section Src_DotTwoTamePort095

noncomputable section

namespace RamificationTheory.HilbertRamification.ValuationSubring

open IsLocalRing

variable {K L Γ Δ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
  (v : Valuation K Γ) (w : Valuation L Δ) [v.HasExtension w]
  [IsGalois K L]
  [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]

omit [IsGalois K L] [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)] in
private theorem canonical_hasExtension :
    v.valuationSubring.valuation.HasExtension w.valuationSubring.valuation := by
  apply Valuation.HasExtension.ofComapInteger
  ext a
  change w.valuationSubring.valuation (algebraMap K L a) ≤ 1 ↔
    v.valuationSubring.valuation a ≤ 1
  rw [ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff]
  exact Valuation.HasExtension.val_map_le_one_iff v w a

def henselianGalToDecomposition : Gal(L/K) →* decompositionGroup K w.valuationSubring where
  toFun σ := ⟨σ, by
    have := canonical_hasExtension v w
    rw [decompositionGroup_eq_top_of_henselianRing v.valuationSubring w.valuationSubring]
    exact Subgroup.mem_top σ⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def henselianResidueAction : Gal(L/K) →*
    Gal(ResidueField w.valuationSubring / ResidueField v.valuationSubring) where
  toFun σ :=
    { residueAction K w.valuationSubring (henselianGalToDecomposition v w σ) with
      commutes' := by
        intro z
        obtain ⟨a, rfl⟩ := residue_surjective z
        rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap]
        change residue w.valuationSubring
          ((henselianGalToDecomposition v w σ) •
            algebraMap v.valuationSubring w.valuationSubring a) =
          residue w.valuationSubring (algebraMap v.valuationSubring w.valuationSubring a)
        apply congrArg (residue w.valuationSubring)
        apply Subtype.ext
        exact σ.commutes (a : K) }
  map_one' := by
    apply AlgEquiv.ext
    intro z
    exact congrArg
      (fun f : ResidueField w.valuationSubring ≃+* ResidueField w.valuationSubring => f z)
      ((residueAction K w.valuationSubring).map_one)
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro z
    exact congrArg
      (fun f : ResidueField w.valuationSubring ≃+* ResidueField w.valuationSubring => f z)
      ((residueAction K w.valuationSubring).map_mul
        (henselianGalToDecomposition v w σ) (henselianGalToDecomposition v w τ))

@[simp] theorem henselianResidueAction_residue (σ : Gal(L/K)) (x : w.valuationSubring) :
    henselianResidueAction v w σ (residue w.valuationSubring x) =
      residue w.valuationSubring ((henselianGalToDecomposition v w σ) • x) := rfl

private theorem decompositionResidue_scalar_range_subset_base :
    Set.range (algebraMap (decompositionResidueField K w.valuationSubring)
      (ResidueField w.valuationSubring)) ⊆
      Set.range
        (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hfixed : ∀ σ : Gal(L/K), σ ((a : w.valuationSubring) : L) =
      ((a : w.valuationSubring) : L) := by
    intro σ
    exact congrArg (fun b : w.valuationSubring => (b : L))
      (a.property (henselianGalToDecomposition v w σ))
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := K) ((a : w.valuationSubring) : L)).mpr hfixed
  have hbinteger : b ∈ v.valuationSubring := by
    apply (Valuation.HasExtension.val_map_le_one_iff v w b).mp
    rw [hb]
    exact (a : w.valuationSubring).property
  refine ⟨residue v.valuationSubring ⟨b, hbinteger⟩, ?_⟩
  rw [Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap]
  change residue w.valuationSubring (algebraMap v.valuationSubring w.valuationSubring
    ⟨b, hbinteger⟩) = residue w.valuationSubring (a : w.valuationSubring)
  apply congrArg (residue w.valuationSubring)
  exact Subtype.ext hb

theorem henselianResidueAction_surjective : Function.Surjective (henselianResidueAction v w) := by
  intro τ
  let e : Gal(ResidueField w.valuationSubring / decompositionResidueField K w.valuationSubring) :=
    { τ.toRingEquiv with
      commutes' := by
        intro z
        obtain ⟨x, hx⟩ := decompositionResidue_scalar_range_subset_base v w
          (Set.mem_range_self z)
        rw [← hx]
        exact τ.commutes x }
  obtain ⟨σ, hσ⟩ := decompositionGroupResidueAction_surjective (K := K) w.valuationSubring e
  refine ⟨σ.val, ?_⟩
  apply AlgEquiv.ext
  intro z
  exact congrArg (fun f : Gal(ResidueField w.valuationSubring /
    decompositionResidueField K w.valuationSubring) => f z) hσ

theorem henselianResidueExtension_isIntegral :
    Algebra.IsIntegral (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) := by
  have := canonical_hasExtension v w
  have hring : w.valuationSubring.toSubring =
      (integralClosure v.valuationSubring L).toSubring := by
    simpa only [ValuationSubring.valuationSubring_valuation] using
      ValuationTheory.Henselian.valuationSubring_eq_integralClosure_of_henselianRing
        v.valuationSubring w.valuationSubring.valuation
  have : IsScalarTower v.valuationSubring (ResidueField v.valuationSubring)
      (ResidueField w.valuationSubring) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  constructor
  intro z
  obtain ⟨a, rfl⟩ := residue_surjective z
  have ha : IsIntegral v.valuationSubring (a : L) := by
    apply (mem_integralClosure_iff v.valuationSubring L).mp
    change (a : L) ∈ (integralClosure v.valuationSubring L).toSubring
    rw [← hring]
    exact a.property
  have ha' : IsIntegral v.valuationSubring a :=
    IsIntegral.tower_bot (show Function.Injective
      (algebraMap w.valuationSubring L) from Subtype.val_injective) ha
  have hr : IsIntegral v.valuationSubring (residue w.valuationSubring a) :=
    ha'.map (IsScalarTower.toAlgHom v.valuationSubring w.valuationSubring
      (ResidueField w.valuationSubring))
  exact hr.tower_top

theorem henselianResidueExtension_isAlgClosure [IsAlgClosed L] :
    IsAlgClosure (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) := by
  have := henselianResidueExtension_isIntegral v w
  exact ⟨ValuationSubring.isAlgClosed_residueField w.valuationSubring, inferInstance⟩

set_option synthInstance.maxHeartbeats 120000 in
theorem henselianResidueAction_continuous : Continuous (henselianResidueAction v w) := by
  classical
  apply continuous_of_tendsto_nhds_one (henselianResidueAction v w)
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff
    (ResidueField v.valuationSubring) (ResidueField w.valuationSubring) U).mp hU
  have : FiniteDimensional (ResidueField v.valuationSubring) E := hE
  let b := Module.finBasis (ResidueField v.valuationSubring) E
  choose a ha using fun i => residue_surjective (R := w.valuationSubring)
    ((b i : E) : ResidueField w.valuationSubring)
  let S : Set L := Set.range (fun i => (a i : L))
  have : Finite S := (Set.finite_range (fun i => (a i : L))).to_subtype
  let B : IntermediateField K L := IntermediateField.adjoin K S
  have : FiniteDimensional K B := IntermediateField.finiteDimensional_adjoin
    (fun x _hx => Algebra.IsIntegral.isIntegral x)
  apply (krullTopology_mem_nhds_one_iff K L ((henselianResidueAction v w) ⁻¹' U)).mpr
  refine ⟨B, inferInstance, ?_⟩
  intro σ hσ
  apply hEU
  apply (IntermediateField.mem_fixingSubgroup_iff E (henselianResidueAction v w σ)).mpr
  intro z hz
  have hlin : (henselianResidueAction v w σ).toLinearMap.comp E.val.toLinearMap =
      E.val.toLinearMap := by
    apply b.ext
    intro i
    change henselianResidueAction v w σ ((b i : E) : ResidueField w.valuationSubring) =
      ((b i : E) : ResidueField w.valuationSubring)
    rw [← ha i, henselianResidueAction_residue]
    apply congrArg (residue w.valuationSubring)
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff B σ).mp hσ (a i : L)
      (IntermediateField.subset_adjoin K S (Set.mem_range_self i))
  exact LinearMap.congr_fun hlin ⟨z, hz⟩

def henselianResidueContinuousHom : Gal(L/K) →ₜ*
    Gal(ResidueField w.valuationSubring / ResidueField v.valuationSubring) :=
  ⟨henselianResidueAction v w, henselianResidueAction_continuous v w⟩

theorem henselianResidueAction_ker :
    (henselianResidueAction v w).ker =
      (inertiaGroup K w.valuationSubring).comap (henselianGalToDecomposition v w) := by
  ext σ
  change henselianResidueAction v w σ = 1 ↔
    residueAction K w.valuationSubring (henselianGalToDecomposition v w σ) = 1
  constructor
  · intro h
    exact congrArg AlgEquiv.toRingEquiv h
  · intro h
    apply AlgEquiv.ext
    intro z
    exact congrArg (fun f : ResidueField w.valuationSubring ≃+*
      ResidueField w.valuationSubring => f z) h

theorem henselianResidueAction_isOpenQuotientMap :
    IsOpenQuotientMap (henselianResidueAction v w) := by
  have := henselianResidueExtension_isIntegral v w
  have : T2Space Gal(ResidueField w.valuationSubring / ResidueField v.valuationSubring) :=
    krullTopology_t2
  exact MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (Topology.IsQuotientMap.of_surjective_continuous
      (henselianResidueAction_surjective v w) (henselianResidueAction_continuous v w))

end RamificationTheory.HilbertRamification.ValuationSubring

end

end Src_DotTwoTamePort095
