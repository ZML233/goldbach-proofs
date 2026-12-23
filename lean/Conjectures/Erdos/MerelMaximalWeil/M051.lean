import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.NoetherianSpace
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M049

section Src_DotTwoNeronPort119

section

namespace AbelianVarieties
namespace NOSProofs
namespace GluingFibreDensity

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
    TopologicalSpace Topology

universe u

namespace TranslationCharts

section Topology

theorem mem_of_dense_of_forall_specializes {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [NoetherianSpace X] {W : Set X} (hWo : IsOpen W) (hWd : Dense W) (x : X)
    (hx : ∀ x' : X, x' ⤳ x → x' = x) : x ∈ W := by
  set C := irreducibleComponent x with hC
  have hCmem : C ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  have hCirr : IsIrreducible C := isIrreducible_irreducibleComponent
  have hCcl : IsClosed C := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hCirr hCcl
  have hηx : η ⤳ x := by
    rw [specializes_iff_mem_closure, hη.def]
    exact mem_irreducibleComponent
  have hηeq : η = x := hx η hηx
  obtain ⟨o, ho, hone, hoC⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C
    hCmem
  obtain ⟨z, hzo, hzW⟩ := hWd.inter_open_nonempty o ho hone
  have hz : η ⤳ z := by
    rw [specializes_iff_mem_closure, hη.def]
    exact hoC hzo
  rw [← hηeq]
  exact hz.mem_open hWo hzW

theorem dense_of_forall_maximal_mem {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X]
    [NoetherianSpace X] {W : Set X} (hW : ∀ x : X, (∀ x' : X, x' ⤳ x → x' = x) → x ∈ W) :
    Dense W := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨o, ho⟩
  set C := irreducibleComponent o with hC
  have hCmem : C ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents o
  obtain ⟨η, hη⟩ := QuasiSober.sober hCmem.1 (isClosed_of_mem_irreducibleComponents C hCmem)
  have hηo : η ⤳ o := by
    rw [specializes_iff_mem_closure, hη.def]
    exact mem_irreducibleComponent
  have hηmax : ∀ x' : X, x' ⤳ η → x' = η := by
    intro x' hx'
    have h1 : C ⊆ closure {x'} := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hx'))
        isClosed_closure
    have h2 : closure {x'} ⊆ C := hCmem.2 isIrreducible_singleton.closure h1
    have hx'gen : IsGenericPoint x' C := h2.antisymm h1
    exact hx'gen.eq hη
  exact ⟨η, hηo.mem_open hO ho, hW η hηmax⟩

theorem dense_fibre_image_of_homeomorph {X Z : Type*} [TopologicalSpace X] (e : X ≃ₜ X) (p p' : X →
    Z)
    (he : ∀ q, p (e q) = p' q) {S : Set X} (x : Z)
    (h : Dense ((Subtype.val : {q : X // p' q = x} → X) ⁻¹' S)) :
    Dense ((Subtype.val : {q : X // p q = x} → X) ⁻¹' (e '' S)) := by
  let e' : {q : X // p' q = x} ≃ₜ {q : X // p q = x} := e.subtype (fun q => by rw [he])
  have hS : (Subtype.val : {q : X // p q = x} → X) ⁻¹' (e '' S) =
      e'.symm ⁻¹' ((Subtype.val : {q : X // p' q = x} → X) ⁻¹' S) := by
    ext ⟨q, hq⟩
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨q₀, hq₀, rfl⟩
      have : (e'.symm ⟨e q₀, hq⟩).1 = q₀ := by
        have h1 : e' ⟨q₀, by rw [← he]; exact hq⟩ = ⟨e q₀, hq⟩ := rfl
        rw [← h1, Homeomorph.symm_apply_apply]
      rw [this]; exact hq₀
    · intro hq'
      refine ⟨(e'.symm ⟨q, hq⟩).1, hq', ?_⟩
      have h1 : e ((e'.symm ⟨q, hq⟩).1) = (e' (e'.symm ⟨q, hq⟩)).1 := rfl
      rw [h1, Homeomorph.apply_symm_apply]
  rw [hS]
  exact h.preimage e'.symm.isOpenMap

theorem dense_subtype_fibre_of_dense_fiber {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) (T : Set X)
    (h : Dense ((f.fiberι y).base ⁻¹' T)) :
    Dense ((Subtype.val : {x : ↑X // f.base x = y} → ↑X) ⁻¹' T) := by
  let φ : ↑(f.fiber y) → {x : ↑X // f.base x = y} := fun ξ => ⟨(f.fiberι y).base ξ, by
    have : (f.fiberι y).base ξ ∈ f.base ⁻¹' {y} := f.range_fiberι y ▸ ⟨ξ, rfl⟩
    exact this⟩
  have hφc : Continuous φ := (f.fiberι y).base.hom.continuous.subtype_mk _
  have hφs : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨ξ, hξ⟩ : x ∈ Set.range (f.fiberι y).base := by rw [f.range_fiberι y]; exact hx
    exact ⟨ξ, Subtype.ext hξ⟩
  have h1 : Dense (φ '' ((f.fiberι y).base ⁻¹' T)) := hφs.denseRange.dense_image hφc h
  refine h1.mono ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact hξ

end Topology

section Engine

variable {S Y Z : Scheme.{u}} (y : Y ⟶ S) (z : Z ⟶ S) (x : Z)

def toFiber : ((pullback.fst z y).fiber x : Scheme.{u}) ⟶ y.fiber (z.base x) :=
  pullback.lift ((pullback.fst z y).fiberι x ≫ pullback.snd z y)
    ((pullback.fst z y).fiberToSpecResidueField x ≫ Spec.map (z.residueFieldMap x))
    (by
      rw [Category.assoc, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
        ← pullback.condition, ← Category.assoc, ← Category.assoc]
      congr 1
      exact pullback.condition (f := pullback.fst z y) (g := Z.fromSpecResidueField x))

theorem toFiber_fiberι : toFiber y z x ≫ y.fiberι (z.base x) = (pullback.fst z y).fiberι x ≫
    pullback.snd z y :=
  pullback.lift_fst _ _ _

theorem flat_toFiber : Flat (toFiber y z x) := by
  have big : IsPullback ((pullback.fst z y).fiberToSpecResidueField x)
      ((pullback.fst z y).fiberι x ≫ pullback.snd z y) (Z.fromSpecResidueField x ≫ z) y :=
    (IsPullback.of_hasPullback (pullback.fst z y) (Z.fromSpecResidueField x)).flip.paste_vert
      (IsPullback.of_hasPullback z y)
  have s : IsPullback (toFiber y z x ≫ y.fiberι (z.base x)) ((pullback.fst z
    y).fiberToSpecResidueField x) y
      (Spec.map (z.residueFieldMap x) ≫ S.fromSpecResidueField (z.base x)) := by
    rw [toFiber_fiberι, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact big.flip
  have sq : IsPullback (toFiber y z x) ((pullback.fst z y).fiberToSpecResidueField x)
      (y.fiberToSpecResidueField (z.base x)) (Spec.map (z.residueFieldMap x)) :=
    s.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback y (S.fromSpecResidueField
      (z.base x)))
  have : Flat (Spec.map (z.residueFieldMap x)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let : Algebra (S.residueField (z.base x)) (Z.residueField x) :=
      (z.residueFieldMap x).hom.toAlgebra
    exact Module.Flat.of_free
  rw [← sq.isoPullback_hom_fst]
  infer_instance

theorem maximal_image_of_maximal (ζ : ↑((pullback.fst z y).fiber x))
    (hζ : ∀ ζ' : ↑((pullback.fst z y).fiber x), ζ' ⤳ ζ → ζ' = ζ) :
    ∀ p' : Y, p' ⤳ ((pullback.fst z y).fiberι x ≫ pullback.snd z y).base ζ →
      y.base p' = y.base (((pullback.fst z y).fiberι x ≫ pullback.snd z y).base ζ) →
      p' = ((pullback.fst z y).fiberι x ≫ pullback.snd z y).base ζ := by
  set s := z.base x
  set e := y.fiberι s
  set g := toFiber y z x
  have hge : ((pullback.fst z y).fiberι x ≫ pullback.snd z y) = g ≫ e := (toFiber_fiberι y z x).symm
  have hs : y.base ((g ≫ e).base ζ) = s := by
    have : (g ≫ e).base ζ ∈ y.base ⁻¹' {s} := by
      rw [← y.range_fiberι s, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    exact this
  rw [hge]
  intro p' hp' hyp'
  obtain ⟨η', rfl⟩ : p' ∈ Set.range e.base := by
    rw [y.range_fiberι s]
    change y.base p' = s
    rw [hyp', hs]
  have : Flat (toFiber y z x) := flat_toFiber y z x
  have hgen : GeneralizingMap g.base := Flat.generalizingMap g
  have h1 : η' ⤳ g.base ζ := by
    rw [Scheme.Hom.comp_apply] at hp'
    exact (e.isEmbedding.isInducing.specializes_iff).mp hp'
  obtain ⟨ζ', hζ', hζ'η⟩ := hgen h1
  have := hζ ζ' hζ'
  subst this
  rw [Scheme.Hom.comp_apply, hζ'η]

theorem dense_fibre_fst_of_rdense [LocallyOfFiniteType y] [QuasiCompact y]
    (W : Set Y) (hW : ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ W) :
    Dense ((Subtype.val : {q : ↑(pullback z y) // (pullback.fst z y).base q = x} → ↑(pullback z y))
      ⁻¹'
      ((pullback.snd z y).base ⁻¹' W)) := by
  apply dense_subtype_fibre_of_dense_fiber
  set F := (pullback.fst z y).fiber x
  have : LocallyOfFiniteType ((pullback.fst z y).fiberToSpecResidueField x) :=
    MorphismProperty.of_isPullback
      (P := (@LocallyOfFiniteType : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback (pullback.fst z y) (Z.fromSpecResidueField x)) inferInstance
  have : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian ((pullback.fst z
    y).fiberToSpecResidueField x)
  have : IsNoetherian F := {}
  apply dense_of_forall_maximal_mem
  intro ζ hζ
  change ((pullback.fst z y).fiberι x ≫ pullback.snd z y).base ζ ∈ W
  exact hW _ (maximal_image_of_maximal y z x ζ hζ)

end Engine

theorem dense_fibre_snd_of_rdense {S Y : Scheme.{u}} (y : Y ⟶ S) [LocallyOfFiniteType y]
    [QuasiCompact y]
    (x : Y) (W : Set Y) (hW : ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ W) :
    Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y))
      ⁻¹'
      ((pullback.fst y y).base ⁻¹' W)) := by
  have h1 := dense_fibre_fst_of_rdense y y x W hW
  let esym : ↑(pullback y y) ≃ₜ ↑(pullback y y) := Scheme.homeoOfIso (pullbackSymmetry y y)
  have hsym : ∀ q : ↑(pullback y y), (pullback.snd y y).base (esym q) = (pullback.fst y y).base q :=
    by
    intro q
    change (pullback.snd y y).base ((pullbackSymmetry y y).hom.base q) = _
    rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_snd]
  have hsym' : ∀ q : ↑(pullback y y), (pullback.fst y y).base (esym q) = (pullback.snd y y).base q
    := by
    intro q
    change (pullback.fst y y).base ((pullbackSymmetry y y).hom.base q) = _
    rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_fst]
  have h2 := dense_fibre_image_of_homeomorph esym (fun q => (pullback.snd y y).base q)
    (fun q => (pullback.fst y y).base q) hsym x h1
  have hset : esym '' ((pullback.snd y y).base ⁻¹' W) = (pullback.fst y y).base ⁻¹' W := by
    ext q
    constructor
    · rintro ⟨q₀, hq₀, rfl⟩
      change (pullback.fst y y).base (esym q₀) ∈ W
      rw [hsym']; exact hq₀
    · intro hq
      refine ⟨esym.symm q, ?_, esym.apply_symm_apply q⟩
      change (pullback.snd y y).base (esym.symm q) ∈ W
      rw [← hsym', esym.apply_symm_apply]; exact hq
  rw [hset] at h2
  exact h2

section Setup

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

theorem fst_y : pullback.fst y y ≫ y = pullback.snd y y ≫ y := pullback.condition

theorem fst_y_assoc {Zra : _} (hra : _ ⟶ Zra) :
    pullback.fst y y ≫ y ≫ hra = pullback.snd y y ≫ y ≫ hra := by
  have w : pullback.fst y y ≫ y = pullback.snd y y ≫ y := by apply fst_y <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem m_y : m.1 ≫ y = U.ι ≫ pullback.fst y y ≫ y := m.2

theorem m_eq_Phi_snd : m.1 = firstMultiplicationChart y U m ≫ pullback.snd y y :=
    (pullback.lift_snd _ _ _).symm

theorem universallyOpen_m [Smooth y] [IsOpenImmersion (firstMultiplicationChart y U m)]
    : UniversallyOpen m.1 := by
  rw [m_eq_Phi_snd y U m]; infer_instance

variable (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

def jA : Y ⟶ pullback y y :=
  pullback.lift (y ≫ a) (𝟙 Y) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])

def kA : Y ⟶ pullback y y :=
  pullback.lift (𝟙 Y) (y ≫ a) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])

@[simp]
theorem jA_fst : jA y a ha ≫ pullback.fst y y = y ≫ a := pullback.lift_fst _ _ _

@[simp]
theorem jA_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    jA y a ha ≫ pullback.fst y y ≫ hra = y ≫ a ≫ hra := by
  have w : jA y a ha ≫ pullback.fst y y = y ≫ a := by apply jA_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem jA_snd : jA y a ha ≫ pullback.snd y y = 𝟙 Y := pullback.lift_snd _ _ _

@[simp]
theorem jA_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    jA y a ha ≫ pullback.snd y y ≫ hra = hra := by
  have w : jA y a ha ≫ pullback.snd y y = 𝟙 Y := by apply jA_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem kA_fst : kA y a ha ≫ pullback.fst y y = 𝟙 Y := pullback.lift_fst _ _ _

@[simp]
theorem kA_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    kA y a ha ≫ pullback.fst y y ≫ hra = hra := by
  have w : kA y a ha ≫ pullback.fst y y = 𝟙 Y := by apply kA_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem kA_snd : kA y a ha ≫ pullback.snd y y = y ≫ a := pullback.lift_snd _ _ _

@[simp]
theorem kA_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    kA y a ha ≫ pullback.snd y y ≫ hra = y ≫ a ≫ hra := by
  have w : kA y a ha ≫ pullback.snd y y = y ≫ a := by apply kA_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem isPullback_jA : IsPullback (jA y a ha) y (pullback.fst y y) a := by
  refine IsPullback.of_right (h₁₂ := pullback.snd y y) (v₁₃ := y) (h₂₂ := y) ?_ (jA_fst y a ha)
    (IsPullback.of_hasPullback y y).flip
  rw [jA_snd, ha]
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

theorem isPullback_kA : IsPullback (kA y a ha) y (pullback.snd y y) a := by
  refine IsPullback.of_right (h₁₂ := pullback.fst y y) (v₁₃ := y) (h₂₂ := y) ?_ (kA_snd y a ha)
    (IsPullback.of_hasPullback y y)
  rw [kA_fst, ha]
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

scoped instance isClosedImmersion_jA [IsSeparated y] : IsClosedImmersion (jA y a ha) := by
  have : IsClosedImmersion (jA y a ha ≫ pullback.snd y y) := by rw [jA_snd]; infer_instance
  exact IsClosedImmersion.of_comp (jA y a ha) (pullback.snd y y)

scoped instance isClosedImmersion_kA [IsSeparated y] : IsClosedImmersion (kA y a ha) := by
  have : IsClosedImmersion (kA y a ha ≫ pullback.fst y y) := by rw [kA_fst]; infer_instance
  exact IsClosedImmersion.of_comp (kA y a ha) (pullback.fst y y)

def Ub : Y.Opens := jA y a ha ⁻¹ᵁ U

def Ua : Y.Opens := kA y a ha ⁻¹ᵁ U

def la : (Ua y U a ha : Scheme.{u}) ⟶ U := kA y a ha ∣_ U

theorem la_ι : la y U a ha ≫ U.ι = (Ua y U a ha).ι ≫ kA y a ha := morphismRestrict_ι _ _

theorem la_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    la y U a ha ≫ U.ι ≫ hra = (Ua y U a ha).ι ≫ kA y a ha ≫ hra := by
  have w : la y U a ha ≫ U.ι = (Ua y U a ha).ι ≫ kA y a ha := by apply la_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

def rho : (Ua y U a ha : Scheme.{u}) ⟶ Y := la y U a ha ≫ m.1

theorem rho_y : rho y U m a ha ≫ y = (Ua y U a ha).ι ≫ y := by
  rw [rho, Category.assoc, m.2, la_ι_assoc, kA_fst_assoc]

theorem rho_y_assoc {Zra : _} (hra : _ ⟶ Zra) :
    rho y U m a ha ≫ y ≫ hra = (Ua y U a ha).ι ≫ y ≫ hra := by
  have w : rho y U m a ha ≫ y = (Ua y U a ha).ι ≫ y := by apply rho_y <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem rho_kA : rho y U m a ha ≫ kA y a ha = la y U a ha ≫ secondMultiplicationChart y U m := by
  apply pullback.hom_ext
  · rw [Category.assoc, kA_fst, Category.comp_id, Category.assoc, pullback.lift_fst, rho]
  · rw [Category.assoc, kA_snd, rho_y_assoc, Category.assoc, pullback.lift_snd, la_ι_assoc, kA_snd]

theorem isPullback_rho : IsPullback (rho y U m a ha) (la y U a ha) (kA y a ha)
    (secondMultiplicationChart y U m) := by
  refine IsPullback.of_right (h₁₂ := y) (v₁₃ := a) (h₂₂ := pullback.snd y y) ?_ (rho_kA y U m a ha)
    (isPullback_kA y a ha).flip
  rw [rho_y, pullback.lift_snd]
  exact ((isPullback_morphismRestrict (kA y a ha) U).paste_vert (isPullback_kA y a ha)).flip

theorem isOpenImmersion_rho [IsOpenImmersion (secondMultiplicationChart y U m)]
    : IsOpenImmersion (rho y U m a ha) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_rho y U m a ha).flip
    inferInstance

def Ya : (pullback y y).Opens := pullback.fst y y ⁻¹ᵁ Ua y U a ha

def bY : (Ya y U a ha : Scheme.{u}) ⟶ Ua y U a ha := pullback.fst y y ∣_ Ua y U a ha

theorem bY_ι : bY y U a ha ≫ (Ua y U a ha).ι = (Ya y U a ha).ι ≫ pullback.fst y y :=
  morphismRestrict_ι _ _

theorem bY_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    bY y U a ha ≫ (Ua y U a ha).ι ≫ hra = (Ya y U a ha).ι ≫ pullback.fst y y ≫ hra := by
  have w : bY y U a ha ≫ (Ua y U a ha).ι = (Ya y U a ha).ι ≫ pullback.fst y y := by apply bY_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

def Θ : (Ya y U a ha : Scheme.{u}) ⟶ pullback y y :=
  pullback.lift (bY y U a ha ≫ rho y U m a ha) ((Ya y U a ha).ι ≫ pullback.snd y y)
    (by rw [Category.assoc, rho_y, bY_ι_assoc, Category.assoc, pullback.condition])

@[simp]
theorem Θ_fst : Θ y U m a ha ≫ pullback.fst y y = bY y U a ha ≫ rho y U m a ha := pullback.lift_fst
    _ _ _

@[simp]
theorem Θ_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    Θ y U m a ha ≫ pullback.fst y y ≫ hra = bY y U a ha ≫ rho y U m a ha ≫ hra := by
  have w : Θ y U m a ha ≫ pullback.fst y y = bY y U a ha ≫ rho y U m a ha := by apply Θ_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem Θ_snd : Θ y U m a ha ≫ pullback.snd y y = (Ya y U a ha).ι ≫ pullback.snd y y :=
  pullback.lift_snd _ _ _

@[simp]
theorem Θ_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    Θ y U m a ha ≫ pullback.snd y y ≫ hra = (Ya y U a ha).ι ≫ pullback.snd y y ≫ hra := by
  have w : Θ y U m a ha ≫ pullback.snd y y = (Ya y U a ha).ι ≫ pullback.snd y y := by apply Θ_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem Θ_fst_y : Θ y U m a ha ≫ pullback.fst y y ≫ y = (Ya y U a ha).ι ≫ pullback.fst y y ≫ y := by
  rw [Θ_fst_assoc, rho_y, bY_ι_assoc]

theorem isPullback_Θ : IsPullback (Θ y U m a ha) (bY y U a ha) (pullback.fst y y) (rho y U m a ha)
    := by
  refine IsPullback.of_right (h₁₂ := pullback.snd y y) (v₁₃ := y) (h₂₂ := y) ?_ (Θ_fst y U m a ha)
    (IsPullback.of_hasPullback y y).flip
  rw [Θ_snd, rho_y]
  exact (isPullback_morphismRestrict (pullback.fst y y) (Ua y U a ha)).flip.paste_horiz
    (IsPullback.of_hasPullback y y).flip

theorem isOpenImmersion_Θ [IsOpenImmersion (secondMultiplicationChart y U m)]
    : IsOpenImmersion (Θ y U m a ha) :=
  have : IsOpenImmersion (rho y U m a ha) := isOpenImmersion_rho y U m a ha
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_Θ y U m a ha).flip
    inferInstance

def V2 : (Ya y U a ha : Scheme.{u}).Opens := Θ y U m a ha ⁻¹ᵁ U

def U2 : (pullback y y).Opens := (Ya y U a ha).ι ''ᵁ V2 y U m a ha

def θ : (V2 y U m a ha : Scheme.{u}) ⟶ U := Θ y U m a ha ∣_ U

theorem θ_ι : θ y U m a ha ≫ U.ι = (V2 y U m a ha).ι ≫ Θ y U m a ha := morphismRestrict_ι _ _

theorem θ_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    θ y U m a ha ≫ U.ι ≫ hra = (V2 y U m a ha).ι ≫ Θ y U m a ha ≫ hra := by
  have w : θ y U m a ha ≫ U.ι = (V2 y U m a ha).ι ≫ Θ y U m a ha := by apply θ_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

def eV : (V2 y U m a ha : Scheme.{u}) ≅ (U2 y U m a ha : Scheme.{u}) := (Ya y U a ha).ι.isoImage _

theorem eV_hom_ι : (eV y U m a ha).hom ≫ (U2 y U m a ha).ι = (V2 y U m a ha).ι ≫ (Ya y U a ha).ι :=
  Scheme.Hom.isoImage_hom_ι _ _

theorem eV_hom_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    (eV y U m a ha).hom ≫ (U2 y U m a ha).ι ≫ hra = (V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ hra := by
  have w : (eV y U m a ha).hom ≫ (U2 y U m a ha).ι = (V2 y U m a ha).ι ≫ (Ya y U a ha).ι := by apply eV_hom_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem eV_inv_ι : (eV y U m a ha).inv ≫ (V2 y U m a ha).ι ≫ (Ya y U a ha).ι = (U2 y U m a ha).ι :=
  Scheme.Hom.isoImage_inv_ι _ _

theorem eV_inv_ι_assoc {Zra : _} (hra : _ ⟶ Zra) :
    (eV y U m a ha).inv ≫ (V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ hra = (U2 y U m a ha).ι ≫ hra := by
  have w : (eV y U m a ha).inv ≫ (V2 y U m a ha).ι ≫ (Ya y U a ha).ι = (U2 y U m a ha).ι := by apply eV_inv_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

end Setup

section Charts

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R)) (i₁ i₂ : SchemeHomOver y y')

def ch : pullback y y ⟶ pullback y' y' :=
  pullback.map y y y' y' i₁.1 i₂.1 (𝟙 _) (by rw [Category.comp_id, i₁.2]) (by rw [Category.comp_id,
    i₂.2])

@[simp]
theorem ch_fst : ch y y' i₁ i₂ ≫ pullback.fst y' y' = pullback.fst y y ≫ i₁.1 := pullback.lift_fst _
    _ _

@[simp]
theorem ch_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    ch y y' i₁ i₂ ≫ pullback.fst y' y' ≫ hra = pullback.fst y y ≫ i₁.1 ≫ hra := by
  have w : ch y y' i₁ i₂ ≫ pullback.fst y' y' = pullback.fst y y ≫ i₁.1 := by apply ch_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem ch_snd : ch y y' i₁ i₂ ≫ pullback.snd y' y' = pullback.snd y y ≫ i₂.1 := pullback.lift_snd _
    _ _

@[simp]
theorem ch_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    ch y y' i₁ i₂ ≫ pullback.snd y' y' ≫ hra = pullback.snd y y ≫ i₂.1 ≫ hra := by
  have w : ch y y' i₁ i₂ ≫ pullback.snd y' y' = pullback.snd y y ≫ i₂.1 := by apply ch_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

scoped instance isOpenImmersion_ch [IsOpenImmersion i₁.1] [IsOpenImmersion i₂.1] :
    IsOpenImmersion (ch y y' i₁ i₂) := by
  unfold ch; infer_instance

theorem range_ch [IsOpenImmersion i₁.1] [IsOpenImmersion i₂.1] :
    Set.range (ch y y' i₁ i₂) =
      (pullback.fst y' y') ⁻¹' Set.range i₁.1 ∩ (pullback.snd y' y') ⁻¹' Set.range i₂.1 :=
by
  unfold ch; exact Scheme.Pullback.range_map y y y' y' i₁.1 i₂.1 (𝟙 _) _ _

theorem ch_fst_y' : ch y y' i₁ i₂ ≫ pullback.fst y' y' ≫ y' = pullback.fst y y ≫ y := by
  rw [ch_fst_assoc, i₁.2]

end Charts

section Sections

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
  (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

theorem dense_fibre_kA [IsSeparated y] (S : Set ↑(pullback y y)) (s : Spec (CommRingCat.of R))
    (hS : Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = a.base s} →
      ↑(pullback y y)) ⁻¹' S)) :
    Dense ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' ((kA y a ha).base ⁻¹' S)) := by
  have hainj : Function.Injective a.base := by
    intro s₁ s₂ h
    have := congrArg y.base h
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha] at this
  let φ : {b : ↑Y // y.base b = s} → {q : ↑(pullback y y) // (pullback.snd y y).base q = a.base s}
    :=
    fun b => ⟨(kA y a ha).base b.1, by rw [← Scheme.Hom.comp_apply, kA_snd, Scheme.Hom.comp_apply,
      b.2]⟩
  have hφc : Continuous φ := ((kA y a ha).base.hom.continuous.comp
    continuous_subtype_val).subtype_mk _
  have hφi : Topology.IsInducing φ := by
    refine Topology.IsInducing.of_comp hφc continuous_subtype_val ?_
    exact (kA y a ha).isClosedEmbedding.isInducing.comp
      (Topology.IsInducing.subtypeVal (t := {b | y.base b = s}))
  have hE : pullback.fst (pullback.snd y y) a =
      (pullback.fst (pullback.snd y y) a ≫ pullback.fst y y) ≫ kA y a ha := by
    apply pullback.hom_ext
    · rw [Category.assoc, kA_fst, Category.comp_id]
    · have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (pullback.condition (f := pullback.snd y y) (g := a)); (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ ha; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); rw [Category.assoc, kA_snd, pullback.condition, Category.assoc, pullback.condition_assoc,
        hra1, hra2]
  have hφs : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    obtain ⟨w, hw⟩ : q ∈ Set.range (pullback.fst (pullback.snd y y) a).base := by
      rw [Scheme.Pullback.range_fst]; exact ⟨s, hq.symm⟩
    refine ⟨⟨(pullback.fst y y).base q, hainj ?_⟩, ?_⟩
    · congr 1
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hq, ←
        Scheme.Hom.comp_apply, ha]
      rfl
    · apply Subtype.ext
      change (kA y a ha).base ((pullback.fst y y).base q) = q
      conv_rhs => rw [← hw, hE]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw]
  have hpre : ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' ((kA y a ha).base ⁻¹' S)) =
      φ ⁻¹' ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = a.base s} →
        ↑(pullback y y)) ⁻¹' S) :=
    rfl
  rw [hpre, hφi.dense_iff]
  intro b
  rw [Set.image_preimage_eq _ hφs, hS.closure_eq]
  exact Set.mem_univ _

theorem mem_of_dense_fibre [NoetherianSpace Y] (W : Set Y) (hW : IsOpen W)
    (hd : ∀ s, Dense ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' W))
    (x : Y) (hmax : ∀ x' : Y, x' ⤳ x → y.base x' = y.base x → x' = x) : x ∈ W := by
  set s := y.base x
  set e := y.fiberι s with he
  have hemb : Topology.IsEmbedding e.base := e.isEmbedding
  have hrange : Set.range e.base = y.base ⁻¹' {s} := y.range_fiberι s
  obtain ⟨ξ, hξ⟩ : x ∈ Set.range e.base := by rw [hrange]; rfl
  have : NoetherianSpace ↑(y.fiber s) := hemb.isInducing.noetherianSpace
  have hd' : Dense (e.base ⁻¹' W) := by
    rw [hemb.isInducing.dense_iff]
    intro ζ
    have hζ : e.base ζ ∈ y.base ⁻¹' {s} := hrange ▸ ⟨ζ, rfl⟩
    have h1 : (⟨e.base ζ, hζ⟩ : {b : ↑Y // y.base b = s}) ∈
        closure ((Subtype.val : {b : ↑Y // y.base b = s} → ↑Y) ⁻¹' W) := hd s _
    rw [closure_subtype] at h1
    refine closure_mono ?_ h1
    rintro _ ⟨⟨b, hb⟩, hbW, rfl⟩
    obtain ⟨ζ', rfl⟩ : b ∈ Set.range e.base := by rw [hrange]; exact hb
    exact ⟨ζ', hbW, rfl⟩
  have hmax' : ∀ ξ' : ↑(y.fiber s), ξ' ⤳ ξ → ξ' = ξ := by
    intro ξ' hξ'
    apply hemb.injective
    rw [hξ]
    refine hmax _ (hξ ▸ hξ'.map e.base.hom.continuous) ?_
    have h1 : e.base ξ' ∈ y.base ⁻¹' {s} := hrange ▸ ⟨ξ', rfl⟩
    rw [h1]
  have := mem_of_dense_of_forall_specializes (e.base.hom.continuous.isOpen_preimage W hW) hd' ξ
    hmax'
  rwa [Set.mem_preimage, hξ] at this

theorem rdense_Ua [IsSeparated y] [NoetherianSpace Y]
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y)))) :
    ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ ((Ua y U a ha : Y.Opens) : Set
      Y) :=
  mem_of_dense_fibre y _ (Ua y U a ha).isOpen (fun s => dense_fibre_kA y a ha _ s (hU₂ _))

theorem range_comp_of_surjective {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (hf :
    Function.Surjective f.base) :
    Set.range (f ≫ g).base = Set.range g.base := by
  ext z; constructor
  · rintro ⟨x, rfl⟩; exact ⟨f.base x, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨w, rfl⟩; obtain ⟨x, rfl⟩ := hf w; exact ⟨x, Scheme.Hom.comp_apply _ _ _⟩

theorem range_rho : Set.range (rho y U m a ha).base
    = (kA y a ha).base ⁻¹' Set.range (secondMultiplicationChart y U
    m).base := by
  have h := isPullback_rho y U m a ha
  rw [← h.isoPullback_hom_fst, range_comp_of_surjective _ _ h.isoPullback.hom.surjective,
    Scheme.Pullback.range_fst]

theorem range_Θ : Set.range (Θ y U m a ha).base = (pullback.fst y y).base ⁻¹' Set.range (rho y U m a
    ha).base := by
  have h := isPullback_Θ y U m a ha
  rw [← h.isoPullback_hom_fst, range_comp_of_surjective _ _ h.isoPullback.hom.surjective,
    Scheme.Pullback.range_fst]

theorem rdense_range_rho [IsSeparated y] [NoetherianSpace Y]
    [IsOpenImmersion (secondMultiplicationChart y U m)]
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          Set.range (secondMultiplicationChart y U m).base)) :
    ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ Set.range (rho y U m a
      ha).base := by
  have : IsOpenImmersion (rho y U m a ha) := isOpenImmersion_rho y U m a ha
  refine mem_of_dense_fibre y _ (rho y U m a ha).isOpenEmbedding.isOpen_range (fun s => ?_)
  rw [range_rho]
  exact dense_fibre_kA y a ha _ s (hΨ₂ _)

end Sections

section Transfer

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R)) (i₁ i₂ : SchemeHomOver y y')
  [IsOpenImmersion i₁.1] [IsOpenImmersion i₂.1]

theorem dense_fibre_fst_image (b : Y) (S : Set ↑(pullback y y))
    (hS : Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = b} → ↑(pullback
      y y)) ⁻¹' S))
    (hO : Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = i₁.1.base b}
      →
      ↑(pullback y' y')) ⁻¹' ((pullback.snd y' y').base ⁻¹' Set.range i₂.1.base))) :
    Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = i₁.1.base b} →
      ↑(pullback y' y')) ⁻¹' ((ch y y' i₁ i₂).base '' S)) := by
  let φ : {q : ↑(pullback y y) // (pullback.fst y y).base q = b} →
      {q : ↑(pullback y' y') // (pullback.fst y' y').base q = i₁.1.base b} :=
    fun q => ⟨(ch y y' i₁ i₂).base q.1, by rw [← Scheme.Hom.comp_apply, ch_fst,
      Scheme.Hom.comp_apply, q.2]⟩
  have hφc : Continuous φ := ((ch y y' i₁ i₂).continuous.comp continuous_subtype_val).subtype_mk _
  have hφr : Set.range φ = (Subtype.val ⁻¹' ((pullback.snd y' y').base ⁻¹' Set.range i₂.1.base)) :=
    by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(pullback.snd y y).base q.1, ?_⟩
      change i₂.1.base _ = (pullback.snd y' y').base ((ch y y' i₁ i₂).base q.1)
      rw [← Scheme.Hom.comp_apply (pullback.snd y y) i₂.1, ← ch_snd y y' i₁ i₂,
        Scheme.Hom.comp_apply]
    · rintro ⟨c, hc⟩
      obtain ⟨q, hq⟩ : z.1 ∈ Set.range (ch y y' i₁ i₂).base := by
        rw [range_ch]; exact ⟨⟨b, z.2.symm⟩, ⟨c, hc⟩⟩
      refine ⟨⟨q, i₁.1.isOpenEmbedding.injective ?_⟩, Subtype.ext hq⟩
      rw [← Scheme.Hom.comp_apply (pullback.fst y y) i₁.1, ← ch_fst y y' i₁ i₂,
        Scheme.Hom.comp_apply, hq, z.2]
  have hφd : DenseRange φ := by rw [DenseRange, hφr]; exact hO
  refine (hφd.dense_image hφc hS).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q.1, hq, rfl⟩

theorem dense_fibre_snd_image (c : Y) (S : Set ↑(pullback y y))
    (hS : Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = c} → ↑(pullback
      y y)) ⁻¹' S))
    (hO : Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = i₂.1.base c}
      →
      ↑(pullback y' y')) ⁻¹' ((pullback.fst y' y').base ⁻¹' Set.range i₁.1.base))) :
    Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = i₂.1.base c} →
      ↑(pullback y' y')) ⁻¹' ((ch y y' i₁ i₂).base '' S)) := by
  let φ : {q : ↑(pullback y y) // (pullback.snd y y).base q = c} →
      {q : ↑(pullback y' y') // (pullback.snd y' y').base q = i₂.1.base c} :=
    fun q => ⟨(ch y y' i₁ i₂).base q.1, by rw [← Scheme.Hom.comp_apply, ch_snd,
      Scheme.Hom.comp_apply, q.2]⟩
  have hφc : Continuous φ := ((ch y y' i₁ i₂).continuous.comp continuous_subtype_val).subtype_mk _
  have hφr : Set.range φ = (Subtype.val ⁻¹' ((pullback.fst y' y').base ⁻¹' Set.range i₁.1.base)) :=
    by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(pullback.fst y y).base q.1, ?_⟩
      change i₁.1.base _ = (pullback.fst y' y').base ((ch y y' i₁ i₂).base q.1)
      rw [← Scheme.Hom.comp_apply (pullback.fst y y) i₁.1, ← ch_fst y y' i₁ i₂,
        Scheme.Hom.comp_apply]
    · rintro ⟨b, hb⟩
      obtain ⟨q, hq⟩ : z.1 ∈ Set.range (ch y y' i₁ i₂).base := by
        rw [range_ch]; exact ⟨⟨b, hb⟩, ⟨c, z.2.symm⟩⟩
      refine ⟨⟨q, i₂.1.isOpenEmbedding.injective ?_⟩, Subtype.ext hq⟩
      rw [← Scheme.Hom.comp_apply (pullback.snd y y) i₂.1, ← ch_snd y y' i₁ i₂,
        Scheme.Hom.comp_apply, hq, z.2]
  have hφd : DenseRange φ := by rw [DenseRange, hφr]; exact hO
  refine (hφd.dense_image hφc hS).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q.1, hq, rfl⟩

end Transfer

section Piece2

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
  (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

theorem dense_fibre_snd_U2 [IsOpenImmersion (secondMultiplicationChart y U m)] (d : Y)
    (hD : Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = d} → ↑(pullback
      y y)) ⁻¹'
      ((Ya y U a ha : (pullback y y).Opens) : Set ↑(pullback y y))))
    (hUd : Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = d} → ↑(pullback
      y y)) ⁻¹'
      (U : Set ↑(pullback y y)))) :
    Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = d} → ↑(pullback y y))
      ⁻¹'
      ((U2 y U m a ha : (pullback y y).Opens) : Set ↑(pullback y y))) := by
  have : IsOpenImmersion (Θ y U m a ha) := isOpenImmersion_Θ y U m a ha
  let t : Set ↑(pullback y y) := (pullback.snd y y).base ⁻¹' {d}
  let ψ : ↥((Ya y U a ha).ι.base ⁻¹' t) → ↥t := t.restrictPreimage (Ya y U a ha).ι.base
  have hψc : Continuous ψ := (Ya y U a ha).ι.continuous.restrictPreimage
  have hψd : DenseRange ψ := by
    rw [DenseRange, Set.range_restrictPreimage, Scheme.Opens.range_ι]
    exact hD
  have heq : (Θ y U m a ha).base ⁻¹' t = (Ya y U a ha).ι.base ⁻¹' t := by
    ext q
    change (pullback.snd y y).base ((Θ y U m a ha).base q) ∈ ({d} : Set Y) ↔
      (pullback.snd y y).base ((Ya y U a ha).ι.base q) ∈ ({d} : Set Y)
    rw [← Scheme.Hom.comp_apply, Θ_snd, Scheme.Hom.comp_apply]
  let Θt : ↥((Ya y U a ha).ι.base ⁻¹' t) → ↥t :=
    t.restrictPreimage (Θ y U m a ha).base ∘ (Homeomorph.setCongr heq).symm
  have hΘt : IsOpenMap Θt :=
    ((Θ y U m a ha).isOpenEmbedding.isOpenMap.restrictPreimage t).comp (Homeomorph.setCongr
      heq).symm.isOpenMap
  have hA : Dense (Θt ⁻¹' ((Subtype.val : ↥t → ↑(pullback y y)) ⁻¹' (U : Set ↑(pullback y y)))) :=
    hUd.preimage hΘt
  have hAeq : Θt ⁻¹' ((Subtype.val : ↥t → ↑(pullback y y)) ⁻¹' (U : Set ↑(pullback y y))) =
      (Subtype.val : ↥((Ya y U a ha).ι.base ⁻¹' t) → ↑(Ya y U a ha)) ⁻¹'
        ((V2 y U m a ha : (Ya y U a ha : Scheme.{u}).Opens) : Set ↑(Ya y U a ha)) := by
    ext q; rfl
  rw [hAeq] at hA
  refine (hψd.dense_image hψc hA).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  change (Ya y U a ha).ι.base q.1 ∈ ((U2 y U m a ha : (pullback y y).Opens) : Set ↑(pullback y y))
  rw [U2, Scheme.Hom.coe_image]
  exact ⟨q.1, hq, rfl⟩

theorem dense_fibre_snd_θPsi [IsOpenImmersion (secondMultiplicationChart y U m)] (d : Y)
    (hRd : Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = d} → ↑(pullback
      y y)) ⁻¹'
      Set.range (Θ y U m a ha).base))
    (hΨd : Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = d} → ↑(pullback
      y y)) ⁻¹'
      Set.range (secondMultiplicationChart y U m).base)) :
    Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = d} → ↑(pullback y y))
      ⁻¹'
      Set.range (θ y U m a ha ≫ secondMultiplicationChart y U m).base) := by
  let t : Set ↑(pullback y y) := (pullback.snd y y).base ⁻¹' {d}
  have heq : (secondMultiplicationChart y U m).base ⁻¹' t = U.ι.base ⁻¹' t := by
    ext u
    change (pullback.snd y y).base ((secondMultiplicationChart y U m).base u) ∈ ({d} : Set Y) ↔
      (pullback.snd y y).base (U.ι.base u) ∈ ({d} : Set Y)
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
  let Ψt : ↥(U.ι.base ⁻¹' t) → ↥t := t.restrictPreimage (secondMultiplicationChart y U m).base
    ∘ (Homeomorph.setCongr
    heq).symm
  have hΨc : Continuous Ψt := (secondMultiplicationChart y U m).continuous.restrictPreimage.comp
    (Homeomorph.setCongr
    heq).symm.continuous
  have hΨr : DenseRange Ψt := by
    rw [DenseRange, Set.range_comp, (Homeomorph.setCongr heq).symm.surjective.range_eq,
      Set.image_univ,
      Set.range_restrictPreimage]
    exact hΨd
  let ιt : ↥(U.ι.base ⁻¹' t) → ↥t := t.restrictPreimage U.ι.base
  have hιt : IsOpenMap ιt := U.ι.isOpenEmbedding.isOpenMap.restrictPreimage t
  have hA : Dense (ιt ⁻¹' ((Subtype.val : ↥t → ↑(pullback y y)) ⁻¹' Set.range (Θ y U m a ha).base))
    :=
    hRd.preimage hιt
  refine (hΨr.dense_image hΨc hA).mono ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨q, hq⟩ : U.ι.base u.1 ∈ Set.range (Θ y U m a ha).base := hu
  have hqV : q ∈ V2 y U m a ha := by
    change (Θ y U m a ha).base q ∈ U
    rw [hq]; exact (u.1).2
  have hθq : (θ y U m a ha).base ⟨q, hqV⟩ = u.1 := by
    apply U.ι.isOpenEmbedding.injective
    have he := congrArg
      (fun (g : (V2 y U m a ha : Scheme.{u}) ⟶ pullback y y) => g.base ⟨q, hqV⟩)
      (θ_ι y U m a ha)
    exact he.trans hq
  refine ⟨⟨q, hqV⟩, ?_⟩
  change ((θ y U m a ha ≫ secondMultiplicationChart y U m).base ⟨q, hqV⟩)
    = (secondMultiplicationChart y U m).base ((Homeomorph.setCongr
    heq).symm u).1
  change (secondMultiplicationChart y U m).base ((θ y U m a ha).base ⟨q, hqV⟩)
    = (secondMultiplicationChart y U m).base u.1
  exact congrArg (fun z : (U : Scheme.{u}) => (secondMultiplicationChart y U m).base z) hθq

end Piece2

section Images

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
  (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
  {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R)) (ι τ : SchemeHomOver y y')
  (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')

theorem range_subset_of_fac {T : Scheme.{u}} (w : T ⟶ U') (g : T ⟶ pullback y' y') (hw : w ≫ U'.ι =
    g) :
    Set.range g.base ⊆ (U' : Set ↑(pullback y' y')) := by
  rintro _ ⟨x, rfl⟩
  rw [← hw, Scheme.Hom.comp_apply]
  exact (w.base x).2

theorem range_subset_of_fac' {T : Scheme.{u}} (w : T ⟶ U') (F : (U' : Scheme.{u}) ⟶ pullback y' y')
    (g : T ⟶ pullback y' y') (hw : w ≫ F = g) : Set.range g.base ⊆ Set.range F.base := by
  rintro _ ⟨x, rfl⟩
  rw [← hw, Scheme.Hom.comp_apply]
  exact ⟨_, rfl⟩

private theorem range_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range (f ≫ g).base = g.base '' Set.range f.base := by
  ext z; constructor
  · rintro ⟨x, rfl⟩; exact ⟨f.base x, ⟨x, rfl⟩, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, Scheme.Hom.comp_apply _ _ _⟩

variable (i₁ i₂ : SchemeHomOver y y')

theorem images_of_piece (i₃ : SchemeHomOver y y') (w : (U : Scheme.{u}) ⟶ U')
    (h₁ : w ≫ U'.ι ≫ pullback.fst y' y' = U.ι ≫ pullback.fst y y ≫ i₁.1)
    (h₂ : w ≫ U'.ι ≫ pullback.snd y' y' = U.ι ≫ pullback.snd y y ≫ i₂.1)
    (h₃ : w ≫ m'.1 = m.1 ≫ i₃.1) :
    (ch y y' i₁ i₂).base '' (U : Set ↑(pullback y y)) ⊆ (U' : Set ↑(pullback y' y')) ∧
    (ch y y' i₁ i₃).base '' Set.range (firstMultiplicationChart y U m).base
      ⊆ Set.range (firstMultiplicationChart y' U' m').base ∧
    (ch y y' i₃ i₂).base '' Set.range (secondMultiplicationChart y U m).base
      ⊆ Set.range (secondMultiplicationChart y' U' m').base := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Scheme.Opens.range_ι U, ← range_comp]
    refine range_subset_of_fac y' U' w _ ?_
    apply pullback.hom_ext
    · rw [Category.assoc, h₁, Category.assoc, ch_fst]
    · rw [Category.assoc, h₂, Category.assoc, ch_snd]
  · rw [← range_comp]
    refine range_subset_of_fac' y' U' w _ _ ?_
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h₁, Category.assoc, ch_fst, pullback.lift_fst_assoc,
      Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, h₃, Category.assoc, ch_snd, pullback.lift_snd_assoc]
  · rw [← range_comp]
    refine range_subset_of_fac' y' U' w _ _ ?_
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h₃, Category.assoc, ch_fst, pullback.lift_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, h₂, Category.assoc, ch_snd, pullback.lift_snd_assoc,
      Category.assoc]

theorem images_of_piece2 (w : (V2 y U m a ha : Scheme.{u}) ⟶ U')
    (h₁ : w ≫ U'.ι ≫ pullback.fst y' y' = (V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ pullback.fst y y ≫
      ι.1)
    (h₂ : w ≫ U'.ι ≫ pullback.snd y' y' = (V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ pullback.snd y y ≫
      τ.1)
    (h₃ : w ≫ m'.1 = θ y U m a ha ≫ m.1 ≫ ι.1) :
    (ch y y' ι τ).base '' ((U2 y U m a ha : (pullback y y).Opens) : Set ↑(pullback y y)) ⊆
      (U' : Set ↑(pullback y' y')) ∧
    (ch y y' ι τ).base '' Set.range (θ y U m a ha ≫ secondMultiplicationChart y U m).base
      ⊆ Set.range (secondMultiplicationChart y' U' m').base
      := by
  refine ⟨?_, ?_⟩
  · rw [U2, Scheme.Hom.coe_image, ← Scheme.Opens.range_ι (V2 y U m a ha), ← range_comp, ←
    range_comp,
      Category.assoc]
    refine range_subset_of_fac y' U' w _ ?_
    apply pullback.hom_ext
    · rw [Category.assoc, h₁, Category.assoc, Category.assoc, ch_fst]
    · rw [Category.assoc, h₂, Category.assoc, Category.assoc, ch_snd]
  · rw [← range_comp]
    refine range_subset_of_fac' y' U' w _ _ ?_
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h₃, Category.assoc, Category.assoc, ch_fst,
      pullback.lift_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, h₂, Category.assoc, Category.assoc, ch_snd,
      pullback.lift_snd_assoc,
        Category.assoc, θ_ι_assoc, Θ_snd_assoc]

end Images

end TranslationCharts

theorem dense_fibre_mono {X Z : Type*} [TopologicalSpace X] (p : X → Z) {S S' : Set X} (hSS' : S ⊆
    S')
    (x : Z) (h : Dense ((Subtype.val : {q : X // p q = x} → X) ⁻¹' S)) :
    Dense ((Subtype.val : {q : X // p q = x} → X) ⁻¹' S') :=
  h.mono (Set.preimage_mono hSS')

end
end GluingFibreDensity
end NOSProofs
end AbelianVarieties
end

noncomputable section
open AbelianVarieties
open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.GluingFibreDensity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
    TopologicalSpace Topology
universe u
open TranslationCharts in
theorem NeronModelInfra.forall_dense_preimage_fibre_of_forall_exists_comp_eq_glue_translate
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType y'] [QuasiCompact y']
    (ι τ : SchemeHomOver y y') [IsOpenImmersion ι.1] [IsOpenImmersion τ.1]
    (hcov : ∀ p : Y', p ∈ Set.range ι.1.base ∨ p ∈ Set.range τ.1.base)
    (hιd : ∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base)
    (hτd : ∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range τ.1.base)
    (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')
    (hext : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫
      pullback.fst y y ≫ y)),
      ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.1 ≫ U'.ι ≫ pullback.fst y' y' = w.1 ≫ U.ι ≫ pullback.fst y y ≫ ι.1 ∧
        w'.1 ≫ U'.ι ≫ pullback.snd y' y' = w.1 ≫ U.ι ≫ pullback.snd y y ≫ ι.1 ∧
        w'.1 ≫ m'.1 = w.1 ≫ m.1 ≫ ι.1)
    (hp1 : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫
      pullback.fst y y ≫ y)),
      ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.1 ≫ U'.ι ≫ pullback.fst y' y' = w.1 ≫ U.ι ≫ pullback.fst y y ≫ τ.1 ∧
        w'.1 ≫ U'.ι ≫ pullback.snd y' y' = w.1 ≫ U.ι ≫ pullback.snd y y ≫ ι.1 ∧
        w'.1 ≫ m'.1 = w.1 ≫ m.1 ≫ τ.1)
    (hp2 : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (d : SchemeHomOver t y)
        (u v : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = t ≫ a →
      v.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → v.1 ≫ U.ι ≫ pullback.snd y y = d.1 →
      ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ U.ι ≫ pullback.fst y y ≫ ι.1 ∧
        w'.1 ≫ U'.ι ≫ pullback.snd y' y' = d.1 ≫ τ.1 ∧
        w'.1 ≫ m'.1 = v.1 ≫ m.1 ≫ ι.1) :
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (U' : Set ↑(pullback y' y')))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (U' : Set ↑(pullback y' y')))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
          ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
          ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
          (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
          (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) := by
  have : IsOpenImmersion (secondMultiplicationChart y U m) := hΨ
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  have : IsNoetherian Y := {}
  have Eι₁ := fun x => dense_fibre_fst_of_rdense y' y' x _ hιd
  have Eι₂ := fun x => dense_fibre_snd_of_rdense y' x _ hιd
  have Eτ₁ := fun x => dense_fibre_fst_of_rdense y' y' x _ hτd
  have Eτ₂ := fun x => dense_fibre_snd_of_rdense y' x _ hτd
  obtain ⟨w₀, h₀₁, h₀₂, h₀₃⟩ := hext (U.ι ≫ pullback.fst y y ≫ y) ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨w₁, h₁₁, h₁₂, h₁₃⟩ := hp1 (U.ι ≫ pullback.fst y y ≫ y) ⟨𝟙 _, Category.id_comp _⟩
  simp only [Category.id_comp] at h₀₁ h₀₂ h₀₃ h₁₁ h₁₂ h₁₃
  obtain ⟨hI₀, hΦ₀, hΨ₀⟩ := images_of_piece y U m y' U' m' ι ι ι w₀.1 h₀₁ h₀₂ h₀₃
  obtain ⟨hI₁, hΦ₁', hΨ₁'⟩ := images_of_piece y U m y' U' m' τ ι τ w₁.1 h₁₁ h₁₂ h₁₃
  have hV : ((V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ pullback.fst y y ≫ y) =
      (V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ pullback.snd y y ≫ y := by rw [pullback.condition]
  obtain ⟨w₂, h₂₁, h₂₂, h₂₃⟩ := hp2 ((V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ pullback.fst y y ≫ y)
    ⟨(V2 y U m a ha).ι ≫ (Ya y U a ha).ι ≫ pullback.snd y y, by simp only [Category.assoc, ← hV]⟩
    ⟨(V2 y U m a ha).ι ≫ bY y U a ha ≫ la y U a ha, by
      simp only [Category.assoc, la_ι_assoc, kA_fst_assoc, bY_ι_assoc]⟩
    ⟨θ y U m a ha, by rw [θ_ι_assoc, Θ_fst_y]⟩
    (by simp only [Category.assoc, la_ι_assoc, kA_snd, bY_ι_assoc])
    (by simp only [Category.assoc, θ_ι_assoc, Θ_fst, rho])
    (by simp only [θ_ι_assoc, Θ_snd])
  simp only [Category.assoc, la_ι_assoc, kA_fst_assoc, bY_ι_assoc] at h₂₁ h₂₂ h₂₃
  obtain ⟨hI₂, hΨ₂'⟩ := images_of_piece2 y U m a ha y' ι τ U' m' w₂.1 h₂₁ h₂₂ h₂₃
  have hUa := rdense_Ua y U a ha hU₂
  have hρ := rdense_range_rho y U m a ha hΨ₂
  have hD : ∀ d : Y, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = d} →
      ↑(pullback y y)) ⁻¹' ((Ya y U a ha : (pullback y y).Opens) : Set ↑(pullback y y))) :=
    fun d => dense_fibre_snd_of_rdense y d _ hUa
  have hR : ∀ d : Y, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = d} →
      ↑(pullback y y)) ⁻¹' Set.range (Θ y U m a ha).base) := by
    intro d; rw [range_Θ]; exact dense_fibre_snd_of_rdense y d _ hρ
  have hU2 := fun d => dense_fibre_snd_U2 y U m a ha d (hD d) (hU₂ d)
  have hθΨ := fun d => dense_fibre_snd_θPsi y U m a ha d (hR d) (hΨ₂ d)
  refine ⟨fun x' => ?_, fun x' => ?_, fun x' => ?_, fun x' => ?_, fun x' => ?_, fun x' => ?_⟩
  · rcases hcov x' with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact dense_fibre_mono _ hI₀ _ (dense_fibre_fst_image y y' ι ι b _ (hU₁ b) (Eι₁ _))
    · exact dense_fibre_mono _ hI₁ _ (dense_fibre_fst_image y y' τ ι b _ (hU₁ b) (Eι₁ _))
  · rcases hcov x' with ⟨c, rfl⟩ | ⟨d, rfl⟩
    · exact dense_fibre_mono _ hI₀ _ (dense_fibre_snd_image y y' ι ι c _ (hU₂ c) (Eι₂ _))
    · exact dense_fibre_mono _ hI₂ _ (dense_fibre_snd_image y y' ι τ d _ (hU2 d) (Eι₂ _))
  · rcases hcov x' with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact dense_fibre_mono _ hΦ₀ _ (dense_fibre_fst_image y y' ι ι b _ (hΦ₁ b) (Eι₁ _))
    · exact dense_fibre_mono _ hΦ₁' _ (dense_fibre_fst_image y y' τ τ b _ (hΦ₁ b) (Eτ₁ _))
  · rcases hcov x' with ⟨c, rfl⟩ | ⟨d, rfl⟩
    · exact dense_fibre_mono _ hΦ₀ _ (dense_fibre_snd_image y y' ι ι c _ (hΦ₂ c) (Eι₂ _))
    · exact dense_fibre_mono _ hΦ₁' _ (dense_fibre_snd_image y y' τ τ d _ (hΦ₂ d) (Eτ₂ _))
  · rcases hcov x' with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact dense_fibre_mono _ hΨ₀ _ (dense_fibre_fst_image y y' ι ι b _ (hΨ₁ b) (Eι₁ _))
    · exact dense_fibre_mono _ hΨ₁' _ (dense_fibre_fst_image y y' τ ι b _ (hΨ₁ b) (Eι₁ _))
  · rcases hcov x' with ⟨c, rfl⟩ | ⟨d, rfl⟩
    · exact dense_fibre_mono _ hΨ₀ _ (dense_fibre_snd_image y y' ι ι c _ (hΨ₂ c) (Eι₂ _))
    · exact dense_fibre_mono _ hΨ₂' _ (dense_fibre_snd_image y y' ι τ d _ (hθΨ d) (Eι₂ _))

end

end Src_DotTwoNeronPort119

section Src_DotTwoTamePort053

namespace ValuationTheory

noncomputable section

universe u v w x y z

namespace DiscreteValuationField
namespace Valuation

open ValuationTheory.DiscreteValuationField.ResidueField

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {ΓK : Type w} [LinearOrderedCommGroupWithZero ΓK]

def HasSomeExtensionTo (vK : Valuation K ΓK) : Prop :=
  ∃ ΓL : Type v,
    ∃ _ : LinearOrderedCommGroupWithZero ΓL,
      ∃ vL : Valuation L ΓL, vK.HasExtension vL

theorem mem_base_valuationSubring_of_lift_mem
    (vK : Valuation K ΓK)
    (B : ValuationSubring L)
    (hB : ∀ x : vK.valuationSubring, algebraMap vK.valuationSubring L x ∈ B.toSubring)
    (hlocal : IsLocalHom
      ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB))
    {x : K} (hxB : algebraMap K L x ∈ B.toSubring) :
    x ∈ vK.valuationSubring := by
  let A := vK.valuationSubring
  rcases A.mem_or_inv_mem x with hxA | hxinvA
  · exact hxA
  · by_cases hx0 : x = 0
    · rw [hx0]
      exact zero_mem _
    let y : A := ⟨x⁻¹, hxinvA⟩
    let f : A →+* B.toSubring :=
      (algebraMap A L).codRestrict B.toSubring hB
    let : IsLocalHom f := by
      dsimp [f, A]
      exact hlocal
    have hfy_unit : IsUnit (f y) := by
      apply IsUnit.of_mul_eq_one (⟨algebraMap K L x, hxB⟩ : B.toSubring)
      ext
      change (algebraMap K L) (x⁻¹) * (algebraMap K L) x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hy_unit : IsUnit y := IsUnit.of_map f y hfy_unit
    have hy_val : A.valuation (x⁻¹) = 1 := by
      simpa [y] using (A.valuation_eq_one_iff y).1 hy_unit
    have hx_val : A.valuation x = 1 := by
      rw [← inv_inv x, map_inv₀, hy_val, inv_one]
    exact A.mem_of_valuation_le_one x hx_val.le

theorem exists_extension_valuationSubring
    (vK : Valuation K ΓK) :
    ∃ B : ValuationSubring L,
      ∃ hB : ∀ x : vK.valuationSubring,
        algebraMap vK.valuationSubring L x ∈ B.toSubring,
        IsLocalHom
          ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB) ∧
        ∀ x : K, algebraMap K L x ∈ B.toSubring ↔
          x ∈ vK.valuationSubring := by
  obtain ⟨B, hB, hlocal⟩ :=
    IsLocalRing.exists_factor_valuationRing
      (f := algebraMap vK.valuationSubring L)
  refine ⟨B, hB, hlocal, ?_⟩
  intro x
  constructor
  · intro hxB
    exact mem_base_valuationSubring_of_lift_mem vK B hB hlocal hxB
  · intro hxA
    have hxB :
        algebraMap vK.valuationSubring L
            (⟨x, hxA⟩ : vK.valuationSubring) ∈ B.toSubring :=
      hB ⟨x, hxA⟩
    rw [IsScalarTower.algebraMap_apply vK.valuationSubring K L] at hxB
    simpa using hxB

theorem hasExtension_valuation_of_valuationSubring_pullback
    (vK : Valuation K ΓK) (B : ValuationSubring L)
    (hpullback : ∀ x : K, algebraMap K L x ∈ B.toSubring ↔
      x ∈ vK.valuationSubring) :
    vK.HasExtension B.valuation := by
  apply Valuation.HasExtension.ofComapInteger
  apply le_antisymm
  · intro x hx
    have hxB : algebraMap K L x ∈ B.toSubring := by
      exact B.mem_of_valuation_le_one _ hx
    have hxA : x ∈ vK.valuationSubring := (hpullback x).1 hxB
    exact (vK.mem_integer_iff x).2
      ((vK.mem_valuationSubring_iff x).2 hxA)
  · intro x hx
    have hxA : x ∈ vK.valuationSubring := by
      exact (vK.mem_valuationSubring_iff x).1
        ((vK.mem_integer_iff x).1 hx)
    have hxB : algebraMap K L x ∈ B.toSubring := (hpullback x).2 hxA
    exact (B.valuation_le_one_iff (algebraMap K L x)).2 hxB

theorem valuationSubring_pullback_of_hasExtension_valuation
    (vK : Valuation K ΓK) (B : ValuationSubring L)
    [vK.HasExtension B.valuation] (x : K) :
    algebraMap K L x ∈ B.toSubring ↔ x ∈ vK.valuationSubring := by
  constructor
  · intro hxB
    have hx_le : B.valuation (algebraMap K L x) ≤ 1 :=
      (B.valuation_le_one_iff (algebraMap K L x)).2 hxB
    have hxK_le : vK x ≤ 1 :=
      (Valuation.HasExtension.val_map_le_one_iff vK B.valuation x).1 hx_le
    exact (vK.mem_valuationSubring_iff x).1 hxK_le
  · intro hxK
    have hxK_le : vK x ≤ 1 :=
      (vK.mem_valuationSubring_iff x).2 hxK
    have hx_le : B.valuation (algebraMap K L x) ≤ 1 :=
      (Valuation.HasExtension.val_map_le_one_iff vK B.valuation x).2 hxK_le
    exact (B.valuation_le_one_iff (algebraMap K L x)).1 hx_le

theorem hasExtension_valuation_iff_valuationSubring_pullback
    (vK : Valuation K ΓK) (B : ValuationSubring L) :
    vK.HasExtension B.valuation ↔
      ∀ x : K, algebraMap K L x ∈ B.toSubring ↔
        x ∈ vK.valuationSubring := by
  constructor
  · intro hExt
    let : vK.HasExtension B.valuation := hExt
    exact valuationSubring_pullback_of_hasExtension_valuation vK B
  · intro hpullback
    exact hasExtension_valuation_of_valuationSubring_pullback vK B hpullback

theorem integralClosure_mem_valuationSubring_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] (z : integralClosure vK.valuationSubring L) :
    (z : L) ∈ vL.valuationSubring := by
  have hz_base : IsIntegral vK.valuationSubring (z : L) :=
    z.2
  have hz_target : IsIntegral vL.valuationSubring (z : L) :=
    IsIntegral.tower_top (A := vL.valuationSubring) hz_base
  exact Valuation.Integers.mem_of_integral
    (Valuation.valuationSubring.integers (v := vL)) hz_target

theorem algebraMap_mem_integralClosure_valuationSubring_iff
    (vK : Valuation K ΓK) (a : K) :
    algebraMap K L a ∈ (integralClosure vK.valuationSubring L).toSubring ↔
      a ∈ vK.valuationSubring := by
  let A := vK.valuationSubring
  constructor
  · intro ha
    have ha_integral_L : IsIntegral A (algebraMap K L a) := ha
    have ha_integral_K : IsIntegral A a := by
      let f : K →ₐ[A] L := IsScalarTower.toAlgHom A K L
      exact (isIntegral_algHom_iff f (RingHom.injective _)).mp ha_integral_L
    have hclosed : IsIntegrallyClosedIn A K :=
      (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := A) (K := K)).mp
        inferInstance
    let : IsIntegrallyClosedIn A K := hclosed
    rcases IsIntegrallyClosedIn.algebraMap_eq_of_integral
        (R := A) (A := K) ha_integral_K with
      ⟨b, hb⟩
    rw [← hb]
    exact b.2
  · intro ha
    change algebraMap A L (⟨a, ha⟩ : A) ∈
      (integralClosure A L).toSubring
    exact algebraMap_mem (integralClosure A L) (⟨a, ha⟩ : A)

def integralClosureValuationSubringOfMemOrInv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    ValuationSubring L :=
  ValuationSubring.ofSubring
    (integralClosure vK.valuationSubring L).toSubring hval

@[simp] theorem mem_integralClosureValuationSubringOfMemOrInv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    (z : L) :
    z ∈ integralClosureValuationSubringOfMemOrInv (L := L) vK hval ↔
      z ∈ (integralClosure vK.valuationSubring L).toSubring :=
  ValuationSubring.mem_ofSubring _ _ z

theorem integralClosureValuationSubringOfMemOrInv_pullback
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    (a : K) :
    algebraMap K L a ∈
        integralClosureValuationSubringOfMemOrInv (L := L) vK hval ↔
      a ∈ vK.valuationSubring := by
  rw [mem_integralClosureValuationSubringOfMemOrInv]
  exact algebraMap_mem_integralClosure_valuationSubring_iff (L := L) vK a

theorem integralClosureValuationSubringOfMemOrInv_hasExtension
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    vK.HasExtension
      (integralClosureValuationSubringOfMemOrInv (L := L) vK hval).valuation := by
  exact hasExtension_valuation_of_valuationSubring_pullback vK
    (integralClosureValuationSubringOfMemOrInv (L := L) vK hval)
    (integralClosureValuationSubringOfMemOrInv_pullback (L := L) vK hval)

theorem integralClosureValuationSubringOfMemOrInv_isIntegralClosure
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
    let : vK.HasExtension B.valuation :=
      integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
    IsIntegralClosure B vK.valuationSubring L := by
  intro B sharedOwner2
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro z
  constructor
  · intro hz
    refine ⟨⟨z, ?_⟩, ?_⟩
    · exact
        (mem_integralClosureValuationSubringOfMemOrInv
          (L := L) vK hval z).2 hz
    · rfl
  · rintro ⟨y, rfl⟩
    exact
      (mem_integralClosureValuationSubringOfMemOrInv
        (L := L) vK hval (y : L)).1 y.2

theorem integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    [vK.HasExtension vL] :
    integralClosureValuationSubringOfMemOrInv (L := L) vK hval ≤
      vL.valuationSubring := by
  intro z hz
  have hz_integral :
      z ∈ (integralClosure vK.valuationSubring L).toSubring := by
    exact
      (mem_integralClosureValuationSubringOfMemOrInv
        (L := L) vK hval z).1 hz
  exact integralClosure_mem_valuationSubring_of_hasExtension
    (L := L) vK vL ⟨z, hz_integral⟩

theorem exists_integralClosure_valuationSubring_of_forall_mem_or_inv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    ∃ B : ValuationSubring L,
      B.toSubring = (integralClosure vK.valuationSubring L).toSubring ∧
        vK.HasExtension B.valuation := by
  refine ⟨integralClosureValuationSubringOfMemOrInv (L := L) vK hval,
    rfl, ?_⟩
  exact integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval

theorem exists_integralClosure_valuationSubring_isIntegralClosure_of_forall_mem_or_inv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    ∃ B : ValuationSubring L,
      ∃ hExt : vK.HasExtension B.valuation,
        letI : vK.HasExtension B.valuation := hExt
        B.toSubring = (integralClosure vK.valuationSubring L).toSubring ∧
          IsIntegralClosure B vK.valuationSubring L := by
  let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
  let hExt : vK.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
  refine ⟨B, hExt, ?_⟩
  let : vK.HasExtension B.valuation := hExt
  exact ⟨rfl, integralClosureValuationSubringOfMemOrInv_isIntegralClosure
    (L := L) vK hval⟩

theorem valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal
    (R S : ValuationSubring L) (hRS : R ≤ S)
    (hcenter :
      ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R) :
    S = R := by
  have hcenter_self :
      ValuationSubring.idealOfLE R R le_rfl = IsLocalRing.maximalIdeal R := by
    change (IsLocalRing.maximalIdeal R).comap (R.inclusion R le_rfl) =
      IsLocalRing.maximalIdeal R
    ext x
    rfl
  have hle :
      ValuationSubring.idealOfLE R R le_rfl ≤
        ValuationSubring.idealOfLE R S hRS := by
    intro x hx
    rw [hcenter_self] at hx
    rw [hcenter]
    exact hx
  have hOfPrime :
      ValuationSubring.ofPrime R (ValuationSubring.idealOfLE R S hRS) ≤
        ValuationSubring.ofPrime R (ValuationSubring.idealOfLE R R le_rfl) :=
    ValuationSubring.ofPrime_le_of_le (A := R)
      (ValuationSubring.idealOfLE R R le_rfl)
      (ValuationSubring.idealOfLE R S hRS) hle
  have hSR : S ≤ R := by
    intro x hx
    have hx' :
        x ∈ ValuationSubring.ofPrime R
          (ValuationSubring.idealOfLE R S hRS) := by
      rwa [ValuationSubring.ofPrime_idealOfLE R S hRS]
    have hx'' := hOfPrime hx'
    rwa [ValuationSubring.ofPrime_idealOfLE R R le_rfl] at hx''
  exact le_antisymm hSR hRS

theorem idealOfLE_eq_maximalIdeal_of_mem_maximalIdeal_iff
    (R S : ValuationSubring L) (hRS : R ≤ S)
    (hmem :
      ∀ x : R,
        R.inclusion S hRS x ∈ IsLocalRing.maximalIdeal S ↔
          x ∈ IsLocalRing.maximalIdeal R) :
    ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R := by
  ext x
  change R.inclusion S hRS x ∈ IsLocalRing.maximalIdeal S ↔
    x ∈ IsLocalRing.maximalIdeal R
  exact hmem x

theorem valuationSubring_eq_of_le_of_mem_maximalIdeal_iff
    (R S : ValuationSubring L) (hRS : R ≤ S)
    (hmem :
      ∀ x : R,
        R.inclusion S hRS x ∈ IsLocalRing.maximalIdeal S ↔
          x ∈ IsLocalRing.maximalIdeal R) :
    S = R :=
  valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal R S hRS
    (idealOfLE_eq_maximalIdeal_of_mem_maximalIdeal_iff R S hRS hmem)

theorem valuationSubring_eq_of_le_of_inclusion_isLocalHom
    (R S : ValuationSubring L) (hRS : R ≤ S)
    [IsLocalHom (R.inclusion S hRS)] :
    S = R := by
  refine valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal R S hRS ?_
  change (IsLocalRing.maximalIdeal S).comap (R.inclusion S hRS) =
    IsLocalRing.maximalIdeal R
  exact comap_maximalIdeal_eq
    (R.inclusion S hRS)

theorem mem_integralClosure_baseRange_iff_forall_valuationSubring
    (vK : Valuation K ΓK) (z : L) :
    z ∈ (integralClosure
        (Subring.closure (Set.range (algebraMap vK.valuationSubring L))) L).toSubring ↔
      ∀ V : ValuationSubring L,
        (∀ x : vK.valuationSubring,
          algebraMap vK.valuationSubring L x ∈ V.toSubring) →
        z ∈ V.toSubring := by
  rw [← iInf_valuationSubring_superset
    (s := Set.range (algebraMap vK.valuationSubring L))]
  rw [Subring.mem_iInf]
  constructor
  · intro hz V hV
    exact hz ⟨V, by
      rintro _ ⟨x, rfl⟩
      exact hV x⟩
  · intro hz V
    exact hz V.1 (fun x => V.2 (Set.mem_range_self x))

theorem integralClosure_toSubring_eq_integralClosure_botSubalgebra_toSubring
    (vK : Valuation K ΓK) :
    (integralClosure vK.valuationSubring L).toSubring =
      (integralClosure (⊥ : Subalgebra vK.valuationSubring L) L).toSubring := by
  let A := vK.valuationSubring
  let B : Subalgebra A L := ⊥
  have hsurj : Function.Surjective (algebraMap A B) := by
    intro y
    rcases Algebra.mem_bot.mp y.2 with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  let : Algebra.IsIntegral A B :=
    Algebra.isIntegral_of_surjective hsurj
  ext z
  change IsIntegral A z ↔ IsIntegral B z
  constructor
  · intro hz
    exact IsIntegral.tower_top (A := B) hz
  · intro hz
    exact isIntegral_trans z hz

theorem integralClosure_toSubring_eq_integralClosure_baseRange
    (vK : Valuation K ΓK) :
    (integralClosure vK.valuationSubring L).toSubring =
      (integralClosure
        (Subring.closure (Set.range (algebraMap vK.valuationSubring L))) L).toSubring := by
  have hbotIntegral :
      (integralClosure (⊥ : Subalgebra vK.valuationSubring L) L).toSubring =
        (integralClosure
          ((⊥ : Subalgebra vK.valuationSubring L).toSubring) L).toSubring := by
    ext z
    change IsIntegral (⊥ : Subalgebra vK.valuationSubring L) z ↔
      IsIntegral ((⊥ : Subalgebra vK.valuationSubring L).toSubring) z
    rfl
  have hbot :
      ((⊥ : Subalgebra vK.valuationSubring L).toSubring) =
        Subring.closure (Set.range (algebraMap vK.valuationSubring L)) := by
    calc
      ((⊥ : Subalgebra vK.valuationSubring L).toSubring) =
          (Algebra.adjoin vK.valuationSubring (∅ : Set L)).toSubring := by
        rw [Algebra.adjoin_empty]
      _ = Subring.closure
          (Set.range (algebraMap vK.valuationSubring L) ∪ (∅ : Set L)) := by
        rw [Algebra.adjoin_eq_ring_closure]
      _ = Subring.closure (Set.range (algebraMap vK.valuationSubring L)) := by
        rw [Set.union_empty]
  rw [← hbot]
  rw [← hbotIntegral]
  exact integralClosure_toSubring_eq_integralClosure_botSubalgebra_toSubring (L := L) vK

theorem mem_integralClosure_iff_forall_valuationSubring
    (vK : Valuation K ΓK) (z : L) :
    z ∈ (integralClosure vK.valuationSubring L).toSubring ↔
      ∀ V : ValuationSubring L,
        (∀ x : vK.valuationSubring,
          algebraMap vK.valuationSubring L x ∈ V.toSubring) →
        z ∈ V.toSubring := by
  rw [integralClosure_toSubring_eq_integralClosure_baseRange (L := L) vK]
  exact mem_integralClosure_baseRange_iff_forall_valuationSubring
    (L := L) vK z

def integralClosureToValuationSubringOfHasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    integralClosure vK.valuationSubring L →+* vL.valuationSubring where
  toFun z :=
    ⟨(z : L),
      integralClosure_mem_valuationSubring_of_hasExtension
        (L := L) vK vL z⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp] theorem integralClosureToValuationSubringOfHasExtension_apply
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (z : integralClosure vK.valuationSubring L) :
    ((integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL z : vL.valuationSubring) : L) = z :=
  rfl

theorem integralClosureToValuationSubringOfHasExtension_injective
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    Function.Injective
      (integralClosureToValuationSubringOfHasExtension
        (L := L) vK vL) := by
  intro z₁ z₂ hz
  apply Subtype.ext
  exact congrArg (fun z : vL.valuationSubring => (z : L)) hz

theorem valuationSubring_mem_integralClosure_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring]
    (z : vL.valuationSubring) :
    (z : L) ∈ integralClosure vK.valuationSubring L := by
  have hz_ring : IsIntegral vK.valuationSubring z :=
    IsIntegral.of_finite vK.valuationSubring z
  have hz_field : IsIntegral vK.valuationSubring
      (algebraMap vL.valuationSubring L z) :=
    hz_ring.map
      (IsScalarTower.toAlgHom vK.valuationSubring vL.valuationSubring L)
  rw [mem_integralClosure_iff]
  simpa using hz_field

theorem valuationSubring_mem_integralClosure_of_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Algebra.IsIntegral vK.valuationSubring vL.valuationSubring]
    (z : vL.valuationSubring) :
    (z : L) ∈ integralClosure vK.valuationSubring L := by
  have hz_ring : IsIntegral vK.valuationSubring z :=
    Algebra.IsIntegral.isIntegral (R := vK.valuationSubring) z
  have hz_field : IsIntegral vK.valuationSubring
      (algebraMap vL.valuationSubring L z) :=
    hz_ring.map
      (IsScalarTower.toAlgHom vK.valuationSubring vL.valuationSubring L)
  rw [mem_integralClosure_iff]
  simpa using hz_field

def valuationSubringToIntegralClosureOfModuleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    vL.valuationSubring →+* integralClosure vK.valuationSubring L where
  toFun z :=
    ⟨(z : L),
      valuationSubring_mem_integralClosure_of_moduleFinite
        (L := L) vK vL z⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

@[simp] theorem valuationSubringToIntegralClosureOfModuleFinite_apply
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring]
    (z : vL.valuationSubring) :
    ((valuationSubringToIntegralClosureOfModuleFinite
      (L := L) vK vL z : integralClosure vK.valuationSubring L) : L) = z :=
  rfl

theorem integralClosureToValuationSubringOfHasExtension_surjective_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    Function.Surjective
      (integralClosureToValuationSubringOfHasExtension
        (L := L) vK vL) := by
  intro z
  refine ⟨valuationSubringToIntegralClosureOfModuleFinite
    (L := L) vK vL z, ?_⟩
  ext
  rfl

theorem integralClosureToValuationSubringOfHasExtension_bijective_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    Function.Bijective
      (integralClosureToValuationSubringOfHasExtension
        (L := L) vK vL) :=
  ⟨integralClosureToValuationSubringOfHasExtension_injective
      (L := L) vK vL,
    integralClosureToValuationSubringOfHasExtension_surjective_of_moduleFinite
      (L := L) vK vL⟩

noncomputable def integralClosureRingEquivValuationSubringOfModuleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    integralClosure vK.valuationSubring L ≃+* vL.valuationSubring :=
  RingEquiv.ofBijective
    (integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL)
    (integralClosureToValuationSubringOfHasExtension_bijective_of_moduleFinite
      (L := L) vK vL)

theorem valuationSubring_isIntegralClosure_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L := by
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro z
  constructor
  · intro hz
    refine ⟨integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL ⟨z, hz⟩, ?_⟩
    rfl
  · rintro ⟨y, rfl⟩
    exact valuationSubring_mem_integralClosure_of_moduleFinite
      (L := L) vK vL y

theorem valuationSubring_isIntegralClosure_of_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [Algebra.IsIntegral vK.valuationSubring vL.valuationSubring] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L := by
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro z
  constructor
  · intro hz
    refine ⟨integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL ⟨z, hz⟩, ?_⟩
    rfl
  · rintro ⟨y, rfl⟩
    exact valuationSubring_mem_integralClosure_of_isIntegral
      (L := L) vK vL y

theorem valuationSubring_eq_of_hasExtension_of_isIntegral
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Algebra.IsIntegral vK.valuationSubring v₁.valuationSubring]
    [Algebra.IsIntegral vK.valuationSubring v₂.valuationSubring] :
    v₁.valuationSubring = v₂.valuationSubring := by
  ext z
  constructor
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_isIntegral
        (L := L) vK v₁ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₂ ⟨z, hz_int⟩
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_isIntegral
        (L := L) vK v₂ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₁ ⟨z, hz_int⟩

theorem valuation_isEquiv_of_hasExtension_of_isIntegral
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Algebra.IsIntegral vK.valuationSubring v₁.valuationSubring]
    [Algebra.IsIntegral vK.valuationSubring v₂.valuationSubring] :
    v₁.IsEquiv v₂ :=
  (Valuation.isEquiv_iff_valuationSubring v₁ v₂).2
    (valuationSubring_eq_of_hasExtension_of_isIntegral
      (L := L) vK v₁ v₂)

theorem mem_valuationSubring_iff_of_hasExtension_of_isIntegral
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Algebra.IsIntegral vK.valuationSubring v₁.valuationSubring]
    [Algebra.IsIntegral vK.valuationSubring v₂.valuationSubring]
    (z : L) :
    z ∈ v₁.valuationSubring ↔ z ∈ v₂.valuationSubring := by
  rw [valuationSubring_eq_of_hasExtension_of_isIntegral
    (L := L) vK v₁ v₂]

theorem valuationSubring_eq_integralClosureValuationSubringOfMemOrInv_of_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    [vK.HasExtension vL]
    [Algebra.IsIntegral vK.valuationSubring vL.valuationSubring] :
    vL.valuationSubring =
      integralClosureValuationSubringOfMemOrInv (L := L) vK hval := by
  ext z
  constructor
  · intro hz
    exact
      (mem_integralClosureValuationSubringOfMemOrInv
        (L := L) vK hval z).2
        (valuationSubring_mem_integralClosure_of_isIntegral
          (L := L) vK vL ⟨z, hz⟩)
  · intro hz
    exact
      (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
        (L := L) vK vL hval) hz

theorem moduleFinite_valuationSubring_of_isIntegralClosure
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsNoetherianRing vK.valuationSubring]
    [IsIntegralClosure vL.valuationSubring vK.valuationSubring L] :
    Module.Finite vK.valuationSubring vL.valuationSubring := by
  let : IsFractionRing vK.valuationSubring K :=
    (Valuation.valuationSubring.integers (v := vK)).isFractionRing
  let : IsIntegrallyClosed vK.valuationSubring := by
    infer_instance
  exact IsIntegralClosure.finite vK.valuationSubring K L vL.valuationSubring

theorem moduleFinite_integralClosureValuationSubringOfMemOrInv
    (vK : Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsNoetherianRing vK.valuationSubring] :
    let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
    let : vK.HasExtension B.valuation :=
      integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
    Module.Finite vK.valuationSubring B.valuation.valuationSubring := by
  intro B sharedOwner2
  let : IsIntegralClosure B.valuation.valuationSubring vK.valuationSubring L := by
    rw [ValuationSubring.valuationSubring_valuation B]
    exact integralClosureValuationSubringOfMemOrInv_isIntegralClosure
      (L := L) vK hval
  exact moduleFinite_valuationSubring_of_isIntegralClosure
    (L := L) vK B.valuation

theorem valuationSubring_isIntegralClosure_iff_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsNoetherianRing vK.valuationSubring] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L ↔
      Module.Finite vK.valuationSubring vL.valuationSubring := by
  constructor
  · intro hIntegralClosure
    let : IsIntegralClosure vL.valuationSubring vK.valuationSubring L :=
      hIntegralClosure
    exact moduleFinite_valuationSubring_of_isIntegralClosure
      (L := L) vK vL
  · intro hFinite
    let : Module.Finite vK.valuationSubring vL.valuationSubring :=
      hFinite
    exact valuationSubring_isIntegralClosure_of_moduleFinite
      (L := L) vK vL

theorem valuationSubring_isIntegralClosure_iff_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L ↔
      Algebra.IsIntegral vK.valuationSubring vL.valuationSubring := by
  constructor
  · intro hIntegralClosure
    let : IsIntegralClosure vL.valuationSubring vK.valuationSubring L :=
      hIntegralClosure
    exact IsIntegralClosure.isIntegral_algebra vK.valuationSubring L
  · intro hIntegral
    let : Algebra.IsIntegral vK.valuationSubring vL.valuationSubring :=
      hIntegral
    exact valuationSubring_isIntegralClosure_of_isIntegral
      (L := L) vK vL

theorem valuationSubring_eq_of_hasExtension_of_moduleFinite
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Module.Finite vK.valuationSubring v₁.valuationSubring]
    [Module.Finite vK.valuationSubring v₂.valuationSubring] :
    v₁.valuationSubring = v₂.valuationSubring := by
  ext z
  constructor
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_moduleFinite
        (L := L) vK v₁ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₂ ⟨z, hz_int⟩
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_moduleFinite
        (L := L) vK v₂ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₁ ⟨z, hz_int⟩

theorem valuation_isEquiv_of_hasExtension_of_moduleFinite
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Module.Finite vK.valuationSubring v₁.valuationSubring]
    [Module.Finite vK.valuationSubring v₂.valuationSubring] :
    v₁.IsEquiv v₂ :=
  (Valuation.isEquiv_iff_valuationSubring v₁ v₂).2
    (valuationSubring_eq_of_hasExtension_of_moduleFinite
      (L := L) vK v₁ v₂)

theorem mem_valuationSubring_iff_of_hasExtension_of_moduleFinite
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : Valuation K ΓK)
    (v₁ : Valuation L Γ₁) (v₂ : Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Module.Finite vK.valuationSubring v₁.valuationSubring]
    [Module.Finite vK.valuationSubring v₂.valuationSubring]
    (z : L) :
    z ∈ v₁.valuationSubring ↔ z ∈ v₂.valuationSubring := by
  rw [valuationSubring_eq_of_hasExtension_of_moduleFinite
    (L := L) vK v₁ v₂]

theorem exists_extension_valuationSubring_with_hasExtension
    (vK : Valuation K ΓK) :
    ∃ B : ValuationSubring L,
      ∃ hB : ∀ x : vK.valuationSubring,
        algebraMap vK.valuationSubring L x ∈ B.toSubring,
        IsLocalHom
          ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB) ∧
        (∀ x : K, algebraMap K L x ∈ B.toSubring ↔
          x ∈ vK.valuationSubring) ∧
        vK.HasExtension B.valuation := by
  obtain ⟨B, hB, hlocal, hpullback⟩ :=
    exists_extension_valuationSubring (L := L) vK
  refine ⟨B, hB, hlocal, hpullback, ?_⟩
  exact hasExtension_valuation_of_valuationSubring_pullback vK B hpullback

theorem chevalley_exists_extension_valuation_with_pullback
    (vK : Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            ∀ x : K, algebraMap K L x ∈ vL.valuationSubring ↔
              x ∈ vK.valuationSubring := by
  obtain ⟨B, _hB, _hlocal, hpullback, hExt⟩ :=
    exists_extension_valuationSubring_with_hasExtension (L := L) vK
  refine ⟨B.ValueGroup, inferInstance, B.valuation, hExt, ?_⟩
  intro x
  simpa [ValuationSubring.valuationSubring_valuation] using hpullback x

theorem exists_extension_valuationSubring_with_integralClosure
    (vK : Valuation K ΓK) :
    ∃ B : ValuationSubring L,
      ∃ hB : ∀ x : vK.valuationSubring,
        algebraMap vK.valuationSubring L x ∈ B.toSubring,
        IsLocalHom
          ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB) ∧
        (∀ x : K, algebraMap K L x ∈ B.toSubring ↔
          x ∈ vK.valuationSubring) ∧
        vK.HasExtension B.valuation ∧
        (∀ z : integralClosure vK.valuationSubring L,
          (z : L) ∈ B.toSubring) := by
  obtain ⟨B, hB, hlocal, hpullback, hExt⟩ :=
    exists_extension_valuationSubring_with_hasExtension (L := L) vK
  let : vK.HasExtension B.valuation := hExt
  refine ⟨B, hB, hlocal, hpullback, hExt, ?_⟩
  intro z
  have hz : (z : L) ∈ B.valuation.valuationSubring :=
    integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK B.valuation z
  simpa [ValuationSubring.valuationSubring_valuation] using hz

theorem chevalley_exists_extension_valuation_with_pullback_integralClosure
    (vK : Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            (∀ x : K, algebraMap K L x ∈ vL.valuationSubring ↔
              x ∈ vK.valuationSubring) ∧
            (∀ z : integralClosure vK.valuationSubring L,
              (z : L) ∈ vL.valuationSubring) := by
  obtain ⟨B, _hB, _hlocal, hpullback, hExt, hIntegral⟩ :=
    exists_extension_valuationSubring_with_integralClosure (L := L) vK
  refine ⟨B.ValueGroup, inferInstance, B.valuation, hExt, ?_⟩
  constructor
  · intro x
    simpa [ValuationSubring.valuationSubring_valuation] using hpullback x
  · intro z
    simpa [ValuationSubring.valuationSubring_valuation] using hIntegral z

theorem chevalley_exists_extension_valuation_with_pullback_integralClosure_local_data
    (vK : Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            (∀ x : K, algebraMap K L x ∈ vL.valuationSubring ↔
              x ∈ vK.valuationSubring) ∧
            (∀ z : integralClosure vK.valuationSubring L,
              (z : L) ∈ vL.valuationSubring) ∧
            (IsLocalRing.maximalIdeal vL.valuationSubring).LiesOver
              (IsLocalRing.maximalIdeal vK.valuationSubring) ∧
            IsLocalHom
              (algebraMap vK.valuationSubring vL.valuationSubring) ∧
            Function.Injective
              (IsLocalRing.ResidueField.map
                (algebraMap vK.valuationSubring vL.valuationSubring)) := by
  obtain ⟨ΓL, hΓL, vL, hExt, hpullback, hIntegral⟩ :=
    chevalley_exists_extension_valuation_with_pullback_integralClosure
      (L := L) vK
  let : LinearOrderedCommGroupWithZero ΓL := hΓL
  let : vK.HasExtension vL := hExt
  refine ⟨ΓL, inferInstance, vL, inferInstance, hpullback, hIntegral, ?_⟩
  exact ⟨inferInstance, inferInstance,
    map_algebraMap_injective
      (R := vK.valuationSubring) (S := vL.valuationSubring)⟩

theorem chevalley_hasSomeExtensionTo
    (vK : Valuation K ΓK) :
    HasSomeExtensionTo (L := L) vK := by
  obtain ⟨B, _hB, _hlocal, _hpullback, hExt⟩ :=
    exists_extension_valuationSubring_with_hasExtension (L := L) vK
  exact ⟨B.ValueGroup, inferInstance, B.valuation, hExt⟩

theorem hasSomeExtensionTo_of_hasExtension
    {ΓL : Type v} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    HasSomeExtensionTo (L := L) vK :=
  ⟨ΓL, inferInstance, vL, inferInstance⟩

theorem valuationSubring_liesOver_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    (IsLocalRing.maximalIdeal vL.valuationSubring).LiesOver
      (IsLocalRing.maximalIdeal vK.valuationSubring) :=
  inferInstance

theorem integerMap_isLocalHom_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    IsLocalHom (algebraMap vK.valuationSubring vL.valuationSubring) :=
  inferInstance

theorem valuationSubring_isScalarTower_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    IsScalarTower vK.valuationSubring vL.valuationSubring L := by
  refine ⟨?_⟩
  intro a b z
  simp only [Algebra.smul_def]
  have hmap :
      (algebraMap vL.valuationSubring L)
          ((algebraMap vK.valuationSubring vL.valuationSubring) a) =
        (algebraMap vK.valuationSubring L) a := by
    rfl
  rw [map_mul, hmap, mul_assoc]

theorem residueMap_injective_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL] :
    Function.Injective
      (IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring)) := by
  exact map_algebraMap_injective
    (R := vK.valuationSubring) (S := vL.valuationSubring)

theorem residueMap_eq_zero_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (z : IsLocalRing.ResidueField vK.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring) z = 0 ↔
      z = 0 :=
  map_algebraMap_eq_zero_iff
    (R := vK.valuationSubring) (S := vL.valuationSubring) z

theorem residueMap_eq_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (z₁ z₂ : IsLocalRing.ResidueField vK.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring) z₁ =
        IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring) z₂ ↔
      z₁ = z₂ :=
  map_eq_map_iff
    (algebraMap vK.valuationSubring vL.valuationSubring) z₁ z₂

theorem residueMap_residue_eq_residue_iff_sub_mem_maximalIdeal_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (a : vK.valuationSubring) (b : vL.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring)
        (IsLocalRing.residue vK.valuationSubring a) =
        IsLocalRing.residue vL.valuationSubring b ↔
      algebraMap vK.valuationSubring vL.valuationSubring a - b ∈
        IsLocalRing.maximalIdeal vL.valuationSubring :=
  map_residue_eq_residue_iff_sub_mem_maximalIdeal
    (algebraMap vK.valuationSubring vL.valuationSubring) a b

theorem residue_eq_residueMap_residue_iff_sub_mem_maximalIdeal_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (b : vL.valuationSubring) (a : vK.valuationSubring) :
    IsLocalRing.residue vL.valuationSubring b =
        IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring)
          (IsLocalRing.residue vK.valuationSubring a) ↔
      b - algebraMap vK.valuationSubring vL.valuationSubring a ∈
        IsLocalRing.maximalIdeal vL.valuationSubring :=
  residue_eq_map_residue_iff_sub_mem_maximalIdeal
    (algebraMap vK.valuationSubring vL.valuationSubring) b a

theorem residue_algebraMap_eq_zero_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (a : vK.valuationSubring) :
    IsLocalRing.residue vL.valuationSubring
        (algebraMap vK.valuationSubring vL.valuationSubring a) = 0 ↔
      a ∈ IsLocalRing.maximalIdeal vK.valuationSubring := by
  rw [residue_algebraMap_eq_zero_iff
      (R := vK.valuationSubring) (S := vL.valuationSubring) a,
    IsLocalRing.residue_eq_zero_iff]

theorem residue_algebraMap_eq_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : Valuation K ΓK) (vL : Valuation L ΓL)
    [vK.HasExtension vL]
    (a b : vK.valuationSubring) :
    IsLocalRing.residue vL.valuationSubring
        (algebraMap vK.valuationSubring vL.valuationSubring a) =
        IsLocalRing.residue vL.valuationSubring
          (algebraMap vK.valuationSubring vL.valuationSubring b) ↔
      IsLocalRing.residue vK.valuationSubring a =
        IsLocalRing.residue vK.valuationSubring b :=
  residue_algebraMap_eq_iff
    (R := vK.valuationSubring) (S := vL.valuationSubring) a b

section Tower

variable {M : Type y} [Field M]
variable [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable {ΓL : Type x} {ΓM : Type z}
variable [LinearOrderedCommGroupWithZero ΓL]
variable [LinearOrderedCommGroupWithZero ΓM]

theorem hasExtension_trans
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] :
    vK.HasExtension vM := by
  apply Valuation.HasExtension.ofComapInteger
  ext a
  simp only [Subring.mem_comap]
  rw [vM.mem_integer_iff, vK.mem_integer_iff]
  rw [IsScalarTower.algebraMap_apply K L M a]
  exact
    (Valuation.HasExtension.val_map_le_one_iff
      (vR := vL) (vA := vM) (algebraMap K L a)).trans
      (Valuation.HasExtension.val_map_le_one_iff
        (vR := vK) (vA := vL) a)

theorem valuationSubring_liesOver_tower_of_hasExtension
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] :
    let : vK.HasExtension vM := hasExtension_trans vK vL vM
    (IsLocalRing.maximalIdeal vM.valuationSubring).LiesOver
      (IsLocalRing.maximalIdeal vK.valuationSubring) := by
  intro sharedOwner1
  exact valuationSubring_liesOver_of_hasExtension vK vM

theorem integerMap_comp_of_hasExtension_tower
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM] :
    (algebraMap vL.valuationSubring vM.valuationSubring).comp
        (algebraMap vK.valuationSubring vL.valuationSubring) =
      algebraMap vK.valuationSubring vM.valuationSubring := by
  ext a
  change algebraMap L M (algebraMap K L (a : K)) =
    algebraMap K M (a : K)
  exact (IsScalarTower.algebraMap_apply K L M (a : K)).symm

theorem residueMap_comp_of_hasExtension_tower
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM] :
    (IsLocalRing.ResidueField.map
        (algebraMap vL.valuationSubring vM.valuationSubring)).comp
        (IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring)) =
      IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vM.valuationSubring) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change IsLocalRing.residue vM.valuationSubring
      ((algebraMap vL.valuationSubring vM.valuationSubring)
        ((algebraMap vK.valuationSubring vL.valuationSubring) a)) =
    IsLocalRing.residue vM.valuationSubring
      ((algebraMap vK.valuationSubring vM.valuationSubring) a)
  exact congrArg (IsLocalRing.residue vM.valuationSubring)
    (congrArg (fun f : vK.valuationSubring →+* vM.valuationSubring => f a)
      (integerMap_comp_of_hasExtension_tower vK vL vM))

theorem residueMap_tower_apply_of_hasExtension
    (vK : Valuation K ΓK)
    (vL : Valuation L ΓL)
    (vM : Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM]
    (x : IsLocalRing.ResidueField vK.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vL.valuationSubring vM.valuationSubring)
        (IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring) x) =
      IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vM.valuationSubring) x := by
  exact DFunLike.congr_fun
    (residueMap_comp_of_hasExtension_tower vK vL vM) x

end Tower

theorem chevalley_exists_extension_with_local_data
    (vK : Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            (IsLocalRing.maximalIdeal vL.valuationSubring).LiesOver
              (IsLocalRing.maximalIdeal vK.valuationSubring) ∧
            IsLocalHom
              (algebraMap vK.valuationSubring vL.valuationSubring) ∧
            Function.Injective
              (IsLocalRing.ResidueField.map
                (algebraMap vK.valuationSubring vL.valuationSubring)) := by
  obtain ⟨ΓL, hΓL, vL, hExt⟩ := chevalley_hasSomeExtensionTo (L := L) vK
  let : LinearOrderedCommGroupWithZero ΓL := hΓL
  let : vK.HasExtension vL := hExt
  refine ⟨ΓL, inferInstance, vL, inferInstance, ?_⟩
  exact ⟨valuationSubring_liesOver_of_hasExtension vK vL,
    integerMap_isLocalHom_of_hasExtension vK vL,
    residueMap_injective_of_hasExtension vK vL⟩

end Valuation
end DiscreteValuationField

end

end ValuationTheory

end Src_DotTwoTamePort053
