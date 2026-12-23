import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Tactic.Choose
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.NoetherianSpace
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M037
import Conjectures.Erdos.MerelMaximalWeil.M038
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M052
import Conjectures.Erdos.MerelMaximalWeil.M056
import Conjectures.Erdos.MerelMaximalWeil.M058
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M080
import Conjectures.Erdos.MerelMaximalWeil.M081
import Conjectures.Erdos.MerelMaximalWeil.M086

section Src_DotTwoChevalleyPort052

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_comp_mul_eq_mul_comp_of_comp_one_eq_one_of_abelianSchemePropertyBundle

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

noncomputable section

namespace P2mRigNP

section GroupAlgebra

variable {k : Type u} [CommRing k] {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)}
  (LA : RelativeGroupLaw k fA)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t fA) :
    schemeHomOverComp ψ hψ (LA.inv t x) = LA.inv t' (schemeHomOverComp ψ hψ x) := by
  let := LA.pointGroup t'
  have h : LA.mul t' (schemeHomOverComp ψ hψ (LA.inv t x)) (schemeHomOverComp ψ hψ x) = LA.one t'
    := by
    rw [← LA.mul_natural t t' ψ hψ, LA.inv_mul_cancel, LA.one_natural]
  have h' : (schemeHomOverComp ψ hψ (LA.inv t x)) * (schemeHomOverComp ψ hψ x) = 1 := h
  exact eq_inv_of_mul_eq_one_left h'

theorem comp_schemeHomOverComp {B T' T X W : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {f : X ⟶ B}
    {e : W ⟶ B} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) (φ : SchemeHomOver f e) :
    schemeHomOverComp ψ hψ (NeronModelInfra.schemeHomOverComp x φ) =
      NeronModelInfra.schemeHomOverComp (schemeHomOverComp ψ hψ x) φ := by
  apply Subtype.ext
  simp only [GoodReductionJacobian.schemeHomOverComp_coe,
    NeronModelInfra.schemeHomOverComp_coe, Category.assoc]

end GroupAlgebra

section Defect

variable {k : Type u} [CommRing k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f) {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)}
  (LA : RelativeGroupLaw k fA) (φ : SchemeHomOver f fA)

def IsHomAt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f) : Prop :=
  NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
    LA.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ)

def defect {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f) :
    SchemeHomOver t fA :=
  LA.mul t (NeronModelInfra.schemeHomOverComp (L.mul t x y) φ)
    (LA.inv t (LA.mul t (NeronModelInfra.schemeHomOverComp x φ)
      (NeronModelInfra.schemeHomOverComp y φ)))

theorem defect_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x y : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (defect L LA φ t x y) =
      defect L LA φ t' (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y) := by
  unfold defect
  rw [LA.mul_natural, inv_natural, LA.mul_natural, comp_schemeHomOverComp, L.mul_natural,
    comp_schemeHomOverComp, comp_schemeHomOverComp]

theorem defect_natural_val {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x y : SchemeHomOver t f) :
    ψ ≫ (defect L LA φ t x y).1 =
      (defect L LA φ t' (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y)).1 := by
  rw [← defect_natural]
  rfl

theorem defect_eq_one_iff {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t
  f) :
    defect L LA φ t x y = LA.one t ↔ IsHomAt L LA φ t x y := by
  let := LA.pointGroup t
  change (NeronModelInfra.schemeHomOverComp (L.mul t x y) φ) *
      (LA.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ))⁻¹ =
        1 ↔ _
  rw [mul_inv_eq_one]
  rfl

theorem isHomAt_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x y : SchemeHomOver t f)
    (h : IsHomAt L LA φ t x y) :
    IsHomAt L LA φ t' (schemeHomOverComp ψ hψ x) (schemeHomOverComp ψ hψ y) := by
  unfold IsHomAt at h ⊢
  rw [← L.mul_natural, ← comp_schemeHomOverComp, h, LA.mul_natural, comp_schemeHomOverComp,
    comp_schemeHomOverComp]

end Defect

section DefectField

theorem isHomAt_one_left
    {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)}
    (LA : RelativeGroupLaw k fA) (φ : SchemeHomOver f fA)
    (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) φ =
      LA.one (𝟙 (Spec (CommRingCat.of k))))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (y : SchemeHomOver t f) :
    IsHomAt L LA φ t (L.one t) y := by
  unfold IsHomAt
  have hone : NeronModelInfra.schemeHomOverComp (L.one t) φ = LA.one t := by
    rw [← L.one_natural (𝟙 _) t t (Category.comp_id t), ← comp_schemeHomOverComp, hφ,
      LA.one_natural]
  rw [L.one_mul, hone, LA.one_mul]

theorem isHomAt_one_right
    {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)}
    (LA : RelativeGroupLaw k fA) (φ : SchemeHomOver f fA)
    (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) φ =
      LA.one (𝟙 (Spec (CommRingCat.of k))))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f) :
    IsHomAt L LA φ t x (L.one t) := by
  unfold IsHomAt
  have hone : NeronModelInfra.schemeHomOverComp (L.one t) φ = LA.one t := by
    rw [← L.one_natural (𝟙 _) t t (Category.comp_id t), ← comp_schemeHomOverComp, hφ,
      LA.one_natural]
  rw [L.mul_one, hone, LA.mul_one]

end DefectField

section Geometry

variable (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  [QuasiCompact f] [Smooth f] [ConnectedSpace G] (L : RelativeGroupLaw k f)

include L in
theorem geometricallyIrreducible_of_connectedSpace : GeometricallyIrreducible f := by
  obtain ⟨G₀, i, L₀, hopen, -, -, hgi, -, hrange, -⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k L
  have := hopen
  rw [PreconnectedSpace.connectedComponent_eq_univ, Set.range_eq_univ] at hrange
  have : Epi i.base := (TopCat.epi_iff_surjective _).mpr hrange
  have : IsIso i := (isIso_iff_isOpenImmersion_and_epi_base i).mpr ⟨hopen, inferInstance⟩
  have : MorphismProperty.RespectsIso
      (@GeometricallyIrreducible : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible i f).mp hgi

variable (K : Type u) [Field K] (σ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))

include L in
theorem irreducibleSpace_pullback : IrreducibleSpace ↑(pullback f σ) := by
  have := geometricallyIrreducible_of_connectedSpace k f L
  exact GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ (.of_hasPullback _ _)
include L in
theorem isIntegral_pullback : IsIntegral (pullback f σ) := by
  have := irreducibleSpace_pullback k f L K σ
  have := AlgebraicGeometry.isReduced_of_smooth_of_field (pullback.snd f σ)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Geometry

section OpenPiece

variable {P C : Scheme.{u}} (prC : P ⟶ C) (U : C.Opens)

theorem range_subset_range_ι {T : Scheme.{u}} (m : T ⟶ P) (n : T ⟶ (U : Scheme.{u}))
    (h : m ≫ prC = n ≫ U.ι) : Set.range m ⊆ Set.range (prC ⁻¹ᵁ U).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  change prC (m x) ∈ U
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  exact (Scheme.Opens.range_ι U).le ⟨n x, rfl⟩

def liftW {T : Scheme.{u}} (m : T ⟶ P) (n : T ⟶ (U : Scheme.{u})) (h : m ≫ prC = n ≫ U.ι) :
    T ⟶ (prC ⁻¹ᵁ U : P.Opens) :=
  IsOpenImmersion.lift (prC ⁻¹ᵁ U).ι m (range_subset_range_ι prC U m n h)
@[simp]
theorem liftW_ι {T : Scheme.{u}} (m : T ⟶ P) (n : T ⟶ (U : Scheme.{u})) (h : m ≫ prC = n ≫ U.ι) :
    liftW prC U m n h ≫ (prC ⁻¹ᵁ U).ι = m :=
  IsOpenImmersion.lift_fac _ _ _

@[simp]
theorem liftW_ι_assoc {T : Scheme.{u}} (m : T ⟶ P) (n : T ⟶ (U : Scheme.{u})) (h : m ≫ prC = n ≫ U.ι) {Zra : _} (hra : _ ⟶ Zra) :
    liftW prC U m n h ≫ (prC ⁻¹ᵁ U).ι ≫ hra = m ≫ hra := by
  have w : liftW prC U m n h ≫ (prC ⁻¹ᵁ U).ι = m := by apply liftW_ι <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem liftW_res {T : Scheme.{u}} (m : T ⟶ P) (n : T ⟶ (U : Scheme.{u})) (h : m ≫ prC = n ≫ U.ι) :
    liftW prC U m n h ≫ (prC ∣_ U) = n := by
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, liftW_ι_assoc, h]

@[simp]
theorem liftW_res_assoc {T : Scheme.{u}} (m : T ⟶ P) (n : T ⟶ (U : Scheme.{u})) (h : m ≫ prC = n ≫ U.ι) {Zra : _} (hra : _ ⟶ Zra) :
    liftW prC U m n h ≫ (prC ∣_ U) ≫ hra = n ≫ hra := by
  have w : liftW prC U m n h ≫ (prC ∣_ U) = n := by apply liftW_res <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

end OpenPiece

section GoodSet

variable {k : Type u} [Field k] {K : Type u} [Field K]
  (σ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
  {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
  {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (LA : RelativeGroupLaw k fA)
  (φ : SchemeHomOver f fA)

def piPt : SchemeHomOver (pullback.snd f σ ≫ σ) f :=
  ⟨pullback.fst f σ, pullback.condition⟩

def cstPt (g : Spec (CommRingCat.of K) ⟶ pullback f σ) (hg : g ≫ pullback.snd f σ = 𝟙 _) :
    SchemeHomOver (pullback.snd f σ ≫ σ) f :=
  ⟨pullback.snd f σ ≫ g ≫ pullback.fst f σ, by
    have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hg; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [Category.assoc, Category.assoc, pullback.condition, hra1]⟩

def goodSet : Set (Spec (CommRingCat.of K) ⟶ pullback f σ) :=
  { g | ∀ hg : g ≫ pullback.snd f σ = 𝟙 _, IsHomAt L LA φ _ (cstPt σ g hg) (piPt σ) }

def unitPt : Spec (CommRingCat.of K) ⟶ pullback f σ :=
  pullback.lift (σ ≫ (L.one (𝟙 _)).1) (𝟙 _) (by
    rw [Category.assoc, (L.one (𝟙 _)).2, Category.comp_id, Category.id_comp])
@[simp]
theorem unitPt_snd : unitPt σ L ≫ pullback.snd f σ = 𝟙 _ := pullback.lift_snd _ _ _

@[simp]
theorem unitPt_snd_assoc {Zra : _} (hra : _ ⟶ Zra) :
    unitPt σ L ≫ pullback.snd f σ ≫ hra = hra := by
  have w : unitPt σ L ≫ pullback.snd f σ = 𝟙 _ := by apply unitPt_snd <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

@[simp]
theorem unitPt_fst : unitPt σ L ≫ pullback.fst f σ = σ ≫ (L.one (𝟙 _)).1 := pullback.lift_fst _ _ _

@[simp]
theorem unitPt_fst_assoc {Zra : _} (hra : _ ⟶ Zra) :
    unitPt σ L ≫ pullback.fst f σ ≫ hra = σ ≫ (L.one (𝟙 _)).1 ≫ hra := by
  have w : unitPt σ L ≫ pullback.fst f σ = σ ≫ (L.one (𝟙 _)).1 := by apply unitPt_fst <;> assumption
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using Mathlib.Tactic.Reassoc.eq_whisker' w hra

theorem unitPt_mem_goodSet
    (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) φ =
      LA.one (𝟙 (Spec (CommRingCat.of k)))) :
    unitPt σ L ∈ goodSet σ L LA φ := by
  intro hg
  have h1 : cstPt σ (unitPt σ L) hg = L.one (pullback.snd f σ ≫ σ) := by
    rw [← L.one_natural (𝟙 _) (pullback.snd f σ ≫ σ) (pullback.snd f σ ≫ σ) (Category.comp_id _)]
    apply Subtype.ext
    simp [cstPt]
  rw [h1]
  exact isHomAt_one_left L LA φ hφ _ _

variable [IsSeparated f] [QuasiCompact f] [Smooth f] [ConnectedSpace G]
  (hA : AbelianSchemePropertyBundle k fA)

include hA in
theorem goodSet_stable
    (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) φ =
      LA.one (𝟙 (Spec (CommRingCat.of k))))
    (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [IsIntegral C] (U : C.Opens)
    (ψ : (U : Scheme.{u}) ⟶ pullback f σ) (hψ : ψ ≫ pullback.snd f σ = U.ι ≫ c)
    (p q : Spec (CommRingCat.of K) ⟶ (U : Scheme.{u})) (hp : p ≫ U.ι ≫ c = 𝟙 _)
    (hq : q ≫ U.ι ≫ c = 𝟙 _) (hpS : p ≫ ψ ∈ goodSet σ L LA φ) : q ≫ ψ ∈ goodSet σ L LA φ := by
  intro hqg
  have := SmoothOfRelativeDimension.smooth 1 c
  have := geometricallyIrreducible_of_connectedSpace k f L
  have : IrreducibleSpace ↑(pullback f σ) := irreducibleSpace_pullback k f L K σ
  have hAK : AbelianSchemePropertyBundle K (pullback.snd fA σ) := hA.baseChange_of_field σ
  have : IsProper (pullback.snd fA σ) := hAK.proper
  have hpg : (p ≫ ψ) ≫ pullback.snd f σ = 𝟙 _ := by rw [Category.assoc, hψ, hp]
  have HP := hpS hpg
  let fG := pullback.snd f σ
  let prC := pullback.fst c fG
  let prG := pullback.snd c fG
  let W : (pullback c fG).Opens := prC ⁻¹ᵁ U
  let tW : (W : Scheme.{u}) ⟶ Spec (CommRingCat.of k) := W.ι ≫ prC ≫ c ≫ σ
  let aW : SchemeHomOver tW f := ⟨(prC ∣_ U) ≫ ψ ≫ pullback.fst f σ, by
    simp only [Category.assoc, tW]
    have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hψ; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); rw [pullback.condition, hra2, ← morphismRestrict_ι_assoc]⟩
  let bW : SchemeHomOver tW f := ⟨W.ι ≫ prG ≫ pullback.fst f σ, by
    simp only [Category.assoc, tW]
    rw [pullback.condition, ← pullback.condition_assoc]⟩
  let δ : (W : Scheme.{u}) ⟶ A := (defect L LA φ tW aW bW).1
  have hδ : δ ≫ fA = tW := (defect L LA φ tW aW bW).2
  let δ' : (W : Scheme.{u}) ⟶ pullback fA σ :=
    pullback.lift δ (W.ι ≫ prC ≫ c) (by rw [hδ]; simp only [Category.assoc, tW])
  have hδ' : δ' ≫ pullback.snd fA σ = W.ι ≫ prC ≫ c := pullback.lift_snd _ _ _
  let wp : Spec (CommRingCat.of K) ⟶ pullback c fG :=
    pullback.lift (p ≫ U.ι) (unitPt σ L) (by rw [Category.assoc, hp, unitPt_snd])
  have : Nonempty (W : Scheme.{u}) := by
    obtain ⟨x, hx⟩ := range_subset_range_ι prC U wp p (pullback.lift_fst _ _ _)
      ⟨IsLocalRing.closedPoint K, rfl⟩
    exact ⟨x⟩
  obtain ⟨Δ, hΔ₁, hΔ₂⟩ := exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle
    (prC ≫ c) hAK W.ι δ' hδ'
  let x₀ : Spec (CommRingCat.of K) ⟶ C := p ≫ U.ι
  have hx₀ : x₀ ≫ c = 𝟙 _ := by simp only [x₀, Category.assoc, hp]
  let eA : Spec (CommRingCat.of K) ⟶ pullback fA σ := unitPt σ LA
  let sl : C ⟶ pullback c fG := pullback.lift (𝟙 C) (c ≫ unitPt σ L)
    (by rw [Category.id_comp, Category.assoc, unitPt_snd, Category.comp_id])
  have hsl : sl ≫ prC = 𝟙 C := pullback.lift_fst _ _ _
  have hconst : sl ≫ Δ = c ≫ eA := by
    have : IsDominant U.ι :=
      Opens.isDominant_ι (U.isOpen.dense ⟨_, (p (IsLocalRing.closedPoint K)).2⟩)
    apply ext_of_isDominant_of_isSeparated (pullback.snd fA σ) ?_ U.ι ?_
    · have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hsl; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra3); rw [Category.assoc, hΔ₁, hra3, Category.assoc, unitPt_snd, Category.comp_id]
    · let lU := liftW prC U (U.ι ≫ sl) (𝟙 _) (by rw [Category.assoc, hsl, Category.id_comp,
        Category.comp_id])
      have hlU : lU ≫ W.ι = U.ι ≫ sl := liftW_ι _ _ _ _ _
      have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hlU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra4); rw [← hra4, hΔ₂]
      have htU : lU ≫ tW = U.ι ≫ c ≫ σ := by
        simp only [tW]
        have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hlU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra5); have hra6 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hsl; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra6); rw [hra5, hra6]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, unitPt_fst]
        change lU ≫ (defect L LA φ tW aW bW).1 = _
        rw [defect_natural_val L LA φ tW (U.ι ≫ c ≫ σ) lU htU]
        have ha : schemeHomOverComp lU htU aW =
            ⟨ψ ≫ pullback.fst f σ, by have hra7 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hψ; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra7); rw [Category.assoc, pullback.condition, hra7]⟩ := by
          apply Subtype.ext
          simp only [GoodReductionJacobian.schemeHomOverComp_coe, aW]
          rw [liftW_res_assoc, Category.id_comp]
        have hb : schemeHomOverComp lU htU bW = L.one (U.ι ≫ c ≫ σ) := by
          rw [← L.one_natural (𝟙 _) _ _ (Category.comp_id _)]
          apply Subtype.ext
          simp only [GoodReductionJacobian.schemeHomOverComp_coe, bW]
          have hra8 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hlU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra8); rw [hra8, pullback.lift_snd_assoc, Category.assoc, unitPt_fst]
          simp only [Category.assoc]
        rw [ha, hb, (defect_eq_one_iff L LA φ _ _ _).mpr (isHomAt_one_right L LA φ hφ _ _),
          ← LA.one_natural (𝟙 _) _ _ (Category.comp_id _)]
        simp only [GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc]
      · have hra9 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hlU; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra9); have hra10 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hsl; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra10); rw [Category.assoc, hδ', hra9, hra10, Category.assoc, Category.assoc,
          unitPt_snd, Category.comp_id]
  have hΔ₁' : Δ ≫ pullback.snd fA σ = pullback.fst c fG ≫ c := hΔ₁
  have R := exists_eq_snd_comp_of_comp_eq_const_of_isProper K c fG inferInstance
    (pullback.snd fA σ) x₀ hx₀ (unitPt σ L) (unitPt_snd σ L) Δ hΔ₁' eA hconst
  have key : ∀ (r : Spec (CommRingCat.of K) ⟶ (U : Scheme.{u})) (hr : r ≫ U.ι ≫ c = 𝟙 _)
      (hrg : (r ≫ ψ) ≫ fG = 𝟙 _),
      (defect L LA φ (fG ≫ σ) (cstPt σ (r ≫ ψ) hrg) (piPt σ)).1 =
        (pullback.lift (fG ≫ x₀) (𝟙 _) (by rw [Category.assoc, hx₀, Category.comp_id,
          Category.id_comp]) ≫ Δ) ≫ pullback.fst fA σ := by
    intro r hr hrg
    let mr : pullback f σ ⟶ pullback c fG := pullback.lift (fG ≫ r ≫ U.ι) (𝟙 _)
      (by rw [Category.assoc, Category.assoc, hr, Category.comp_id, Category.id_comp])
    let sr := liftW prC U mr (fG ≫ r) (by rw [pullback.lift_fst, Category.assoc])
    have hsr : sr ≫ W.ι = mr := liftW_ι _ _ _ _ _
    have hst : sr ≫ tW = fG ≫ σ := by
      simp only [tW]
      have hra11 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hsr; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra11); have hra12 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hr; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra12); rw [hra11, pullback.lift_fst_assoc, Category.assoc, Category.assoc, hra12]
    have ha : schemeHomOverComp sr hst aW = cstPt σ (r ≫ ψ) hrg := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, aW, cstPt, Category.assoc]
      rw [liftW_res_assoc]
      simp only [Category.assoc, fG]
    have hb : schemeHomOverComp sr hst bW = piPt σ := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, bW, piPt]
      have hra13 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hsr; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra13); rw [hra13, pullback.lift_snd_assoc, Category.id_comp]
    rw [← ha, ← hb, ← defect_natural_val]
    change sr ≫ δ = _
    have hδδ : δ = δ' ≫ pullback.fst fA σ := (pullback.lift_fst _ _ _).symm
    have hra14 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hsr; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra14); rw [hδδ, ← Category.assoc, ← hΔ₂, hra14]
    congr 1
    conv_lhs => rw [R]
    rw [pullback.lift_snd_assoc, Category.id_comp]
  have heq : defect L LA φ (fG ≫ σ) (cstPt σ (q ≫ ψ) hqg) (piPt σ) =
      defect L LA φ (fG ≫ σ) (cstPt σ (p ≫ ψ) hpg) (piPt σ) :=
    Subtype.ext ((key q hq hqg).trans (key p hp hpg).symm)
  rw [← defect_eq_one_iff] at HP ⊢
  rw [heq]
  exact HP
include hA in
theorem mem_goodSet [IsAlgClosed K]
    (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) φ =
      LA.one (𝟙 (Spec (CommRingCat.of k))))
    (g : Spec (CommRingCat.of K) ⟶ pullback f σ) (hg : g ≫ pullback.snd f σ = 𝟙 _) :
    g ∈ goodSet σ L LA φ := by
  have := isIntegral_pullback k f L K σ
  exact mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem (pullback.snd f σ)
    (goodSet σ L LA φ) (unitPt σ L) (unitPt_snd σ L) (unitPt_mem_goodSet σ L LA φ hφ)
    (fun C c _ _ _ U ψ hψ p q hp hq hpS => goodSet_stable σ L LA φ hA hφ C c U ψ hψ p q hp hq hpS)
    g hg
include hA in
theorem isHomAt_point [IsAlgClosed K]
    (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) φ =
      LA.one (𝟙 (Spec (CommRingCat.of k))))
    (γ x : SchemeHomOver σ f) : IsHomAt L LA φ σ γ x := by
  let g : Spec (CommRingCat.of K) ⟶ pullback f σ :=
    pullback.lift γ.1 (𝟙 _) (by rw [γ.2, Category.id_comp])
  let x' : Spec (CommRingCat.of K) ⟶ pullback f σ :=
    pullback.lift x.1 (𝟙 _) (by rw [x.2, Category.id_comp])
  have hg : g ≫ pullback.snd f σ = 𝟙 _ := pullback.lift_snd _ _ _
  have hx' : x' ≫ (pullback.snd f σ ≫ σ) = σ := by
    rw [pullback.lift_snd_assoc, Category.id_comp]
  have H := mem_goodSet σ L LA φ hA hφ g hg hg
  have H' := isHomAt_natural L LA φ _ σ x' hx' _ _ H
  have h1 : schemeHomOverComp x' hx' (cstPt σ g hg) = γ := by
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, cstPt, x', g]
    rw [pullback.lift_snd_assoc, Category.id_comp, pullback.lift_fst]
  have h2 : schemeHomOverComp x' hx' (piPt σ) = x := by
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, piPt, x']
    rw [pullback.lift_fst]
  rwa [h1, h2] at H'

end GoodSet

section Main

variable (k : Type u) [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [IsSeparated f] [QuasiCompact f] [Smooth f] [ConnectedSpace G] (L : RelativeGroupLaw k f)
  {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (LA : RelativeGroupLaw k fA)
  (hA : AbelianSchemePropertyBundle k fA) (φ : SchemeHomOver f fA)
  (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) φ =
    LA.one (𝟙 (Spec (CommRingCat.of k))))

include hA hφ in
theorem isHomAt_universal :
    IsHomAt L LA φ (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩
      ⟨pullback.snd f f, pullback.condition.symm⟩ := by
  let K := AlgebraicClosure k
  let σ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let gY : pullback f f ⟶ Spec (CommRingCat.of k) := pullback.fst f f ≫ f
  let π₁ : SchemeHomOver gY f := ⟨pullback.fst f f, rfl⟩
  let π₂ : SchemeHomOver gY f := ⟨pullback.snd f f, pullback.condition.symm⟩
  have : IsReduced (pullback f f) := AlgebraicGeometry.isReduced_of_smooth_of_field gY
  have : IsProper fA := hA.proper
  unfold IsHomAt
  apply SchemeHomOver.ext_of_forall_algebraicClosure_point_of_isReduced_of_flat (R := k) k K
  intro z
  have H := isHomAt_point σ L LA φ hA hφ (schemeHomOverComp z.1 z.2 π₁)
    (schemeHomOverComp z.1 z.2 π₂)
  unfold IsHomAt at H
  rw [← L.mul_natural gY σ z.1 z.2, ← comp_schemeHomOverComp, ← comp_schemeHomOverComp,
    ← comp_schemeHomOverComp, ← LA.mul_natural] at H
  exact congrArg Subtype.val H
include hA hφ in
theorem main {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
      LA.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ) := by
  let z : T ⟶ pullback f f := pullback.lift x.1 y.1 (x.2.trans y.2.symm)
  have hz : z ≫ (pullback.fst f f ≫ f) = t := by rw [pullback.lift_fst_assoc, x.2]
  have H := isHomAt_natural L LA φ _ t z hz _ _ (isHomAt_universal k L LA hA φ hφ)
  have h1 : schemeHomOverComp z hz ⟨pullback.fst f f, rfl⟩ = x := Subtype.ext (pullback.lift_fst _
    _ _)
  have h2 : schemeHomOverComp z hz ⟨pullback.snd f f, pullback.condition.symm⟩ = y :=
    Subtype.ext (pullback.lift_snd _ _ _)
  rw [h1, h2] at H
  exact H

end Main

end P2mRigNP

end
end RelativeGroupLaw_comp_mul_eq_mul_comp_of_comp_one_eq_one_of_abelianSchemePropertyBundle
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves

namespace GoodReductionJacobian
namespace RelativeGroupLaw

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs in
open RelativeGroupLaw_comp_mul_eq_mul_comp_of_comp_one_eq_one_of_abelianSchemePropertyBundle in
theorem comp_mul_eq_mul_comp_of_comp_one_eq_one_of_abelianSchemePropertyBundle
    (k : Type u) [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    [IsSeparated f] [QuasiCompact f] [Smooth f] [ConnectedSpace G] (L : RelativeGroupLaw k f)
    {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (LA : RelativeGroupLaw k fA)
    (hA : AbelianSchemePropertyBundle k fA) (φ : SchemeHomOver f fA)
    (hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of k)))) φ =
      LA.one (𝟙 (Spec (CommRingCat.of k)))) :
    ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) φ =
        LA.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ) :=
  fun t x y => P2mRigNP.main k L LA hA φ hφ t x y
end RelativeGroupLaw
end GoodReductionJacobian
end ProofImplementation

end Src_DotTwoChevalleyPort052

section Src_DotTwoNeronPort124

section

namespace AbelianVarieties.NOSProofs.EtaleTranslationExtensions

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace TranslationRefinement

open NeronModelInfra renaming
 exists_glue_translate_baseChange_isOpenImmersion_forall_range_subset_of_forall_dense_preimage_fibre
 → glueTranslation

section Algebra

theorem specMap_apply_ne_closedPoint {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B]
  [IsDomain B]
    [IsLocalRing B] [Ring.DimensionLEOne B] (hA : IsLocalRing.maximalIdeal A ≠ ⊥) (f : A →+* B)
    (hf : Function.Injective f) (p : ↥(Spec (CommRingCat.of B))) (hp : p ≠
      IsLocalRing.closedPoint B) :
    (Spec.map (CommRingCat.ofHom f)).base p ≠ IsLocalRing.closedPoint A := by
  have hbot : p.asIdeal = ⊥ := by
    by_contra h
    exact hp (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal p.isPrime
      h)))
  intro h
  have h' : (PrimeSpectrum.comap f p).asIdeal = IsLocalRing.maximalIdeal A := by
    exact congrArg PrimeSpectrum.asIdeal h
  change p.asIdeal.comap f = IsLocalRing.maximalIdeal A at h'
  rw [hbot, Ideal.comap_bot_of_injective f hf] at h'
  exact hA h'.symm

theorem exists_ringHom_comp_eq {A B K : Type u} [CommRing A] [IsLocalRing A] [CommRing B]
  [IsLocalRing B]
    [Algebra A B] [Module.Finite A B] [Field K] [IsAlgClosed K]
    (φ : A →+* K) (hφ : ∀ x ∈ IsLocalRing.maximalIdeal A, φ x = 0) :
    ∃ ψ : B →+* K, ψ.comp (algebraMap A B) = φ ∧ ∀ x ∈ IsLocalRing.maximalIdeal B, ψ x = 0 := by
  classical
  have : IsLocalHom (algebraMap A B) := by
    refine ⟨fun x hx => ?_⟩
    by_contra hxu
    have hxm : x ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal x).mpr hxu
    have hmax : (Ideal.comap (algebraMap A B) (IsLocalRing.maximalIdeal B)).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) (IsLocalRing.maximalIdeal B)
    have heq := IsLocalRing.eq_maximalIdeal hmax
    have : algebraMap A B x ∈ IsLocalRing.maximalIdeal B := by
      rw [← Ideal.mem_comap, heq]; exact hxm
    exact (IsLocalRing.mem_maximalIdeal _).mp this hx
  have : IsLocalHom φ := by
    refine ⟨fun x hx => ?_⟩
    by_contra hxu
    have := hφ x ((IsLocalRing.mem_maximalIdeal x).mpr hxu)
    rw [this] at hx
    exact not_isUnit_zero hx
  let φ' : IsLocalRing.ResidueField A →+* K := IsLocalRing.ResidueField.lift φ
  let : Algebra (IsLocalRing.ResidueField A) K := φ'.toAlgebra
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    Algebra.IsAlgebraic.of_finite _ _
  let ψ' : IsLocalRing.ResidueField B →ₐ[IsLocalRing.ResidueField A] K := IsAlgClosed.lift
  refine ⟨ψ'.toRingHom.comp (IsLocalRing.residue B), ?_, ?_⟩
  · ext x
    change ψ' (IsLocalRing.residue B (algebraMap A B x)) = φ x
    have h1 : IsLocalRing.residue B (algebraMap A B x) =
        algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)
          (IsLocalRing.residue A x) := rfl
    rw [h1, ψ'.commutes]
    rfl
  · intro x hx
    change ψ' (IsLocalRing.residue B x) = 0
    rw [(IsLocalRing.residue_eq_zero_iff x).mpr hx, map_zero]

end Algebra

section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {Y : Scheme.{u}} {y : Y ⟶ Spec (CommRingCat.of R)}
variable {U : (pullback y y).Opens} {m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y}

variable (y U m) in

structure Strict : Prop where

  hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (U : Set ↑(pullback y y)))

  hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (U : Set ↑(pullback y y)))

  hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm))

  hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base))

  hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base))

  hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition])))

  hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base))

  hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base))

  hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫
        pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y
        = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1

  hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q ∈ U

variable (y U m) in

structure Level (K : Type u) [Field K] (φ₀ : R →+* K) : Type (u + 1) where

  R' : Type u

  [cr : CommRing R']

  [dom : IsDomain R']

  [dvr : IsDiscreteValuationRing R']

  [alg : Algebra R R']

  [fin : Module.Finite R R']

  [et : Algebra.Etale R R']

  [ff : Module.FaithfullyFlat R R']

  φ : R' →+* K

  hφ : φ.comp (algebraMap R R') = φ₀

  hφm : ∀ x ∈ IsLocalRing.maximalIdeal R', φ x = 0

  Y' : Scheme.{u}

  y' : Y' ⟶ Spec (CommRingCat.of R')

  [sm : Smooth y']

  [sep : IsSeparated y']

  [qc : QuasiCompact y']

  ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y'

  [oi : IsOpenImmersion ι.1]

  hgen : ∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.1.base

  hmax : ∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base

  U' : (pullback y' y').Opens

  m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'

  hU'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))

  hU'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))

  hΦ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm))

  hΦ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))

  hΦ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))

  hΨ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition])))

  hΨ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))

  hΨ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))

  hassoc' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
        (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
      u.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.fst y' y' →
      p.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 → p.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫
        U'.ι ≫ pullback.snd y' y' →
      q.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ U'.ι ≫ pullback.fst y' y' → q.1 ≫ U'.ι ≫
        pullback.snd y' y' = v.1 ≫ m'.1 →
      p.1 ≫ m'.1 = q.1 ≫ m'.1

  hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
          pullback.fst y y ≫ y))
        (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y),
      a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
      ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.1 ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
          (CommRingCat.ofHom (algebraMap R R'))) a).1 ≫ ι.1 ∧
        w'.1 ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
          (CommRingCat.ofHom (algebraMap R R'))) b).1 ≫ ι.1 ∧
        w'.1 ≫ m'.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
          (algebraMap R R'))) c).1 ≫ ι.1

variable {K : Type u} [Field K] {φ₀ : R →+* K}

scoped instance level_crScInst (E : Level y U m K φ₀) : CommRing E.R' := E.cr

scoped instance level_domScInst (E : Level y U m K φ₀) : IsDomain E.R' := E.dom

scoped instance level_dvrScInst (E : Level y U m K φ₀) : IsDiscreteValuationRing E.R' := E.dvr

scoped instance level_algScInst (E : Level y U m K φ₀) : Algebra R E.R' := E.alg

scoped instance level_finScInst (E : Level y U m K φ₀) : Module.Finite R E.R' := E.fin

scoped instance level_etScInst (E : Level y U m K φ₀) : Algebra.Etale R E.R' := E.et

scoped instance level_ffScInst (E : Level y U m K φ₀) : Module.FaithfullyFlat R E.R' := E.ff

scoped instance level_smScInst (E : Level y U m K φ₀) : Smooth E.y' := E.sm

scoped instance level_sepScInst (E : Level y U m K φ₀) : IsSeparated E.y' := E.sep

scoped instance level_qcScInst (E : Level y U m K φ₀) : QuasiCompact E.y' := E.qc

scoped instance level_oiScInst (E : Level y U m K φ₀) : IsOpenImmersion E.ι.1 := E.oi

namespace Level

variable (E : Level y U m K φ₀)

noncomputable abbrev s : Spec (CommRingCat.of E.R') ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R E.R'))

noncomputable abbrev X : Scheme.{u} := pullback (pullback.fst y y ≫ y) E.s

noncomputable abbrev prX : E.X ⟶ pullback y y := pullback.fst (pullback.fst y y ≫ y) E.s

noncomputable abbrev UX : E.X.Opens := E.prX ⁻¹ᵁ U

noncomputable def hom : (E.UX : Scheme.{u}) ⟶ E.Y' :=
  pullback.lift (f := y) (g := E.s) (E.prX.resLE U E.UX le_rfl ≫ m.1) (E.UX.ι ≫ pullback.snd _ _)
    (by rw [Category.assoc, m.2, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc,
          pullback.condition]) ≫ E.ι.1

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem hom_comp_y' : E.hom ≫ E.y' = E.UX.ι ≫ pullback.snd (pullback.fst y y ≫ y) E.s := by
  rw [hom, Category.assoc, E.ι.2, pullback.lift_snd]

theorem s_apply_ne_closedPoint (p : ↥(Spec (CommRingCat.of E.R'))) (hp : p ≠
  IsLocalRing.closedPoint E.R') :
    E.s.base p ≠ IsLocalRing.closedPoint R :=
  specMap_apply_ne_closedPoint (IsDiscreteValuationRing.not_a_field R) _
    (FaithfulSMul.algebraMap_injective R E.R') p hp

theorem mem_UX_of_ne (hS : Strict y U m) (q : ↥E.X)
    (hq : (pullback.snd (pullback.fst y y ≫ y) E.s).base q ≠ IsLocalRing.closedPoint E.R') : q ∈
      E.UX := by
  change E.prX.base q ∈ U
  apply hS.hUK
  have h := congrArg (fun f => f.base q) (pullback.condition (f := pullback.fst y y ≫ y) (g :=
    E.s))
  simp only [Scheme.Hom.comp_apply] at h
  rw [show (pullback.fst y y ≫ y).base (E.prX.base q) = y.base ((pullback.fst y y).base
    (E.prX.base q)) from
    Scheme.Hom.comp_apply _ _ _, h]
  exact E.s_apply_ne_closedPoint _ hq

variable [Smooth y]

scoped instance smooth_sndX : Smooth (pullback.snd (pullback.fst y y ≫ y) E.s) :=
  MorphismProperty.of_isPullback (P := (@Smooth : MorphismProperty Scheme.{u}))
    (IsPullback.of_hasPullback (pullback.fst y y ≫ y) E.s) inferInstance

theorem dense_UX (hS : Strict y U m) : Dense (E.UX : Set ↥E.X) := by
  intro q
  have hgen := Flat.generalizingMap (pullback.snd (pullback.fst y y ≫ y) E.s)
  let η : ↥(Spec (CommRingCat.of E.R')) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum E.R')
  have hη : η ⤳ (pullback.snd (pullback.fst y y ≫ y) E.s).base q :=
    (PrimeSpectrum.le_iff_specializes _ _).mp (show η.asIdeal ≤ _ from bot_le)
  obtain ⟨q', hq', hq'η⟩ := hgen hη
  have hne : η ≠ IsLocalRing.closedPoint E.R' := by
    intro h
    have := congrArg PrimeSpectrum.asIdeal h
    exact IsDiscreteValuationRing.not_a_field E.R' (this.symm.trans rfl)
  have hq'U : q' ∈ E.UX := E.mem_UX_of_ne hS q' (fun h => hne (hq'η.symm.trans h))
  exact closure_mono (Set.singleton_subset_iff.mpr hq'U) (specializes_iff_mem_closure.mp hq')

scoped instance isReduced_X : IsReduced E.X :=
  AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (pullback.snd
    (pullback.fst y y ≫ y) E.s)

scoped instance isSeparated_Y' : E.Y'.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← terminal.comp_from E.y']
  infer_instance

noncomputable def pm (hS : Strict y U m) : E.X.PartialMap E.Y' := ⟨E.UX, E.dense_UX hS, E.hom⟩

noncomputable def D (hS : Strict y U m) : E.X.Opens := (E.pm hS).toRationalMap.domain

noncomputable def M (hS : Strict y U m) : ((E.D hS : E.X.Opens) : Scheme.{u}) ⟶ E.Y' :=
  ((E.pm hS).toRationalMap.toPartialMap).hom

theorem UX_le_D (hS : Strict y U m) : E.UX ≤ E.D hS := (E.pm hS).le_domain_toRationalMap

theorem homOfLE_M (hS : Strict y U m) : E.X.homOfLE (E.UX_le_D hS) ≫ E.M hS = E.hom := by
  have h := (E.pm hS).toPartialMap_toRationalMap_restrict
  exact h

theorem le_D_of_hom (hS : Strict y U m) (V : E.X.Opens) (hUV : E.UX ≤ V) (g : (V : Scheme.{u}) ⟶
  E.Y')
    (hg : E.X.homOfLE hUV ≫ g = E.hom) : V ≤ E.D hS := by
  let g' : E.X.PartialMap E.Y' := ⟨V, (E.dense_UX hS).mono hUV, g⟩
  have heq : g'.toRationalMap = (E.pm hS).toRationalMap := by
    rw [Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨E.UX, E.dense_UX hS, hUV, le_rfl, ?_⟩
    simp only [Scheme.PartialMap.restrict_hom, g', pm, hg, Scheme.homOfLE_rfl,
      Category.id_comp]
    rfl
  have := g'.le_domain_toRationalMap
  rw [heq] at this
  exact this

scoped instance isReduced_D (hS : Strict y U m) : IsReduced ((E.D hS : E.X.Opens) : Scheme.{u})
  := inferInstance

theorem M_comp_y' (hS : Strict y U m) :
    E.M hS ≫ E.y' = (E.D hS).ι ≫ pullback.snd (pullback.fst y y ≫ y) E.s := by
  have : IsDominant (E.X.homOfLE (E.UX_le_D hS)) := Opens.isDominant_homOfLE (E.dense_UX hS) _
  apply ext_of_isDominant (E.X.homOfLE (E.UX_le_D hS))
  rw [← Category.assoc, E.homOfLE_M, hom_comp_y', ← Category.assoc, Scheme.homOfLE_ι]

noncomputable abbrev Ω (y : Y ⟶ Spec (CommRingCat.of R)) (φ₀ : R →+* K) : Scheme.{u} :=
  pullback (pullback.fst y y ≫ y) (Spec.map (CommRingCat.ofHom φ₀))

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth y] in
theorem specMap_φ_comp_s : Spec.map (CommRingCat.ofHom E.φ) ≫ E.s = Spec.map (CommRingCat.ofHom
  φ₀) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, E.hφ]

noncomputable def ρ : Ω y φ₀ ⟶ E.X :=
  pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom E.φ)) (𝟙 _)
    (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, E.specMap_φ_comp_s])

noncomputable def Z (hS : Strict y U m) : Set ↥(Ω y φ₀) :=
  E.ρ.base ⁻¹' (E.D hS : Set ↥E.X)ᶜ

theorem isClosed_Z (hS : Strict y U m) : IsClosed (E.Z hS) :=
  ((E.D hS).isOpen.isClosed_compl).preimage E.ρ.base.hom.continuous

section Stat

variable {R'' : Type u} [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra
  E.R' R'']

noncomputable abbrev t (R'' : Type u) [CommRing R''] [Algebra E.R' R''] :
    Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of E.R') :=
  Spec.map (CommRingCat.ofHom (algebraMap E.R' R''))

noncomputable def P (s : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R)) (hs : s = E.t R''
  ≫ E.s)
    (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = s) : pullback y s ⟶ E.X :=
  pullback.lift (f := pullback.fst y y ≫ y) (g := E.s)
    (pullback.lift (f := y) (g := y) (pullback.snd y s ≫ a) (pullback.fst y s)
      (by rw [Category.assoc, ha, pullback.condition]))
    (pullback.snd y s ≫ E.t R'')
    (by rw [pullback.lift_fst_assoc, Category.assoc, ha, Category.assoc, ← hs])

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth y]
  [IsDomain R''] [IsDiscreteValuationRing R''] in
@[simp]
theorem P_prX (s : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R)) (hs : s = E.t R'' ≫ E.s)
    (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = s) :
    E.P s hs a ha ≫ E.prX = pullback.lift (f := y) (g := y) (pullback.snd y s ≫ a) (pullback.fst
      y s)
      (by rw [Category.assoc, ha, pullback.condition]) :=
  pullback.lift_fst _ _ _

@[simp] theorem P_prX_assoc (s : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R)) (hs : s = E.t R'' ≫ E.s) (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = s) {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    E.P s hs a ha ≫ E.prX ≫ hassoc = pullback.lift (f := y) (g := y) (pullback.snd y s ≫ a) (pullback.fst y s) (by rw [Category.assoc, ha, pullback.condition]) ≫ hassoc := by
  have hreassoc : E.P s hs a ha ≫ E.prX = pullback.lift (f := y) (g := y) (pullback.snd y s ≫ a) (pullback.fst y s) (by rw [Category.assoc, ha, pullback.condition]) := by first | exact P_prX .. | (apply P_prX <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth y]
  [IsDomain R''] [IsDiscreteValuationRing R''] in
@[simp]
theorem P_snd (s : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R)) (hs : s = E.t R'' ≫ E.s)
    (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = s) :
    E.P s hs a ha ≫ pullback.snd (pullback.fst y y ≫ y) E.s = pullback.snd y s ≫ E.t R'' :=
  pullback.lift_snd _ _ _

@[simp] theorem P_snd_assoc (s : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R)) (hs : s = E.t R'' ≫ E.s) (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = s) {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    E.P s hs a ha ≫ pullback.snd (pullback.fst y y ≫ y) E.s ≫ hassoc = pullback.snd y s ≫ E.t R'' ≫ hassoc := by
  have hreassoc : E.P s hs a ha ≫ pullback.snd (pullback.fst y y ≫ y) E.s = pullback.snd y s ≫ E.t R'' := by first | exact P_snd .. | (apply P_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

def Stat (s : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R)) (a : Spec (CommRingCat.of
  R'') ⟶ Y) : Prop :=
  ∃ τ : pullback y s ⟶ pullback E.y' (E.t R''),
    τ ≫ pullback.snd E.y' (E.t R'') = pullback.snd y s ∧
    ∀ {T : Scheme.{u}} (x : T ⟶ pullback y s) (w : T ⟶ (U : Scheme.{u})) (v : T ⟶ pullback y E.s),
      w ≫ U.ι ≫ pullback.fst y y = x ≫ pullback.snd y s ≫ a →
      w ≫ U.ι ≫ pullback.snd y y = x ≫ pullback.fst y s →
      v ≫ pullback.fst y E.s = w ≫ m.1 →
      v ≫ pullback.snd y E.s = x ≫ pullback.snd y s ≫ E.t R'' →
      x ≫ τ ≫ pullback.fst E.y' (E.t R'') = v ≫ E.ι.1

omit [IsDomain R''] [IsDiscreteValuationRing R''] in
theorem stat_of_range_subset (hS : Strict y U m)
    (s : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R)) (hs : s = E.t R'' ≫ E.s)
    (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = s)
    (hP : Set.range (E.P s hs a ha).base ⊆ (E.D hS : Set ↥E.X)) : E.Stat s a := by
  let P' : pullback y s ⟶ (E.D hS : Scheme.{u}) :=
    IsOpenImmersion.lift (E.D hS).ι (E.P s hs a ha) (by rwa [Scheme.Opens.range_ι])
  have hP' : P' ≫ (E.D hS).ι = E.P s hs a ha := IsOpenImmersion.lift_fac _ _ _
  let τ₀ : pullback y s ⟶ E.Y' := P' ≫ E.M hS
  have hτ₀ : τ₀ ≫ E.y' = pullback.snd y s ≫ E.t R'' := by
    rw [Category.assoc, E.M_comp_y', ← Category.assoc, hP', E.P_snd]
  refine ⟨pullback.lift τ₀ (pullback.snd y s) hτ₀, pullback.lift_snd _ _ _, ?_⟩
  intro T x w v h1 h2 h3 h4
  rw [pullback.lift_fst]
  have hxP : x ≫ E.P s hs a ha ≫ E.prX = w ≫ U.ι := by
    rw [E.P_prX]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]; exact h1.symm
    · rw [Category.assoc, pullback.lift_snd]; exact h2.symm
  have hrange : Set.range (x ≫ E.P s hs a ha).base ⊆ Set.range E.UX.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change E.prX.base ((x ≫ E.P s hs a ha).base z) ∈ U
    rw [← Scheme.Hom.comp_apply, Category.assoc, hxP, Scheme.Hom.comp_apply]
    exact (w.base z).2
  let x' : T ⟶ (E.UX : Scheme.{u}) := IsOpenImmersion.lift E.UX.ι (x ≫ E.P s hs a ha) hrange
  have hx' : x' ≫ E.UX.ι = x ≫ E.P s hs a ha := IsOpenImmersion.lift_fac _ _ _
  have hxP' : x ≫ P' = x' ≫ E.X.homOfLE (E.UX_le_D hS) := by
    rw [← cancel_mono (E.D hS).ι, Category.assoc, hP', Category.assoc, Scheme.homOfLE_ι, hx']
  have hw : x' ≫ E.prX.resLE U E.UX le_rfl = w := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hx',
      Category.assoc, hxP]
  have hv : x' ≫ pullback.lift (f := y) (g := E.s) (E.prX.resLE U E.UX le_rfl ≫ m.1) (E.UX.ι ≫
    pullback.snd _ _)
      (by rw [Category.assoc, m.2, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
        Category.assoc,
          pullback.condition]) = v := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hw, h3]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hx', Category.assoc, E.P_snd, h4]
  change x ≫ (P' ≫ E.M hS) = v ≫ E.ι.1
  rw [← Category.assoc, hxP', Category.assoc, E.homOfLE_M, hom, ← Category.assoc, hv]

omit [IsDomain R''] [IsDiscreteValuationRing R''] in
theorem exists_not_mem_D (hS : Strict y U m)
    (s : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R)) (hs : s = E.t R'' ≫ E.s)
    (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = s) (hn : ¬ E.Stat s a) :
    ∃ b : ↥(pullback y s), (E.P s hs a ha).base b ∉ E.D hS := by
  by_contra h
  push Not at h
  exact hn (E.stat_of_range_subset hS s hs a ha (by rintro _ ⟨b, rfl⟩; exact h b))

end Stat

def HasSec : Prop := ∃ a' : Spec (CommRingCat.of E.R') ⟶ E.Y', a' ≫ E.y' = 𝟙 _

section Next

variable [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y] [IsAlgClosed K]
variable {R'' : Type u} [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra
  E.R' R'']
  [Module.Finite E.R' R''] [Algebra.Etale E.R' R''] [Module.FaithfullyFlat E.R' R'']
  [Algebra R R''] [IsScalarTower R E.R' R'']
  [Module.Finite R R''] [Algebra.Etale R R''] [Module.FaithfullyFlat R R'']

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth y] [IsSeparated y]
  [LocallyOfFiniteType y] [QuasiCompact y] [IsAlgClosed K]
  [IsDomain R''] [IsDiscreteValuationRing R'']
  [Module.Finite E.R' R''] [Algebra.Etale E.R' R''] [Module.FaithfullyFlat E.R' R'']
  [Module.Finite R R''] [Algebra.Etale R R''] [Module.FaithfullyFlat R R''] in
theorem s₂_eq : Spec.map (CommRingCat.ofHom (algebraMap R R'')) = E.t R'' ≫ E.s := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

omit [Algebra.Etale E.R' R''] in
theorem exists_next (hS : Strict y U m)
    (s : Spec (CommRingCat.of R'') ⟶ Spec (CommRingCat.of R)) (hs : s = E.t R'' ≫ E.s)
    (a : Spec (CommRingCat.of R'') ⟶ Y) (ha : a ≫ y = s) :
    ∃ E₂ : Level y U m K φ₀, E₂.HasSec ∧ E₂.Z hS ⊆ E.Z hS ∧
      ∀ b : ↥(pullback y s), (E.P s hs a ha).base b ∉ E.D hS → E₂.Z hS ≠ E.Z hS := by
  obtain rfl : s = Spec.map (CommRingCat.ofHom (algebraMap R R'')) := hs.trans E.s₂_eq.symm
  obtain ⟨ψ, hψ, hψm⟩ := exists_ringHom_comp_eq (A := E.R') (B := R'') E.φ E.hφm
  obtain ⟨Y'', y'', ι₂, U'', m'', hsm, hsep, hloft, hqc, hoi, hgen₂, hmax₂, h1, h2, h3, h4, h5,
    h6, h7, h8,
      hassoc₂, hext₂, ⟨a'', ha''⟩, ⟨j, hj, hjy, hjc⟩, ⟨D₂, hle, M₂, hM₂, hprog⟩⟩ :=
    glueTranslation
      y U m hS.hU₁ hS.hU₂ hS.hΦ hS.hΦ₁ hS.hΦ₂ hS.hΨ hS.hΨ₁ hS.hΨ₂ hS.hassoc hS.hUK
      E.R' E.y' E.ι E.hgen E.hmax E.U' E.m' E.hU'₁ E.hU'₂ E.hΦ' E.hΦ'₁ E.hΦ'₂ E.hΨ' E.hΨ'₁
        E.hΨ'₂ E.hassoc' E.hext
      R'' a ha
  let E₂ : Level y U m K φ₀ :=
    { R' := R'', φ := ψ,
      hφ := by rw [IsScalarTower.algebraMap_eq R E.R' R'', ← RingHom.comp_assoc, hψ, E.hφ],
      hφm := hψm, Y' := Y'', y' := y'', sm := hsm, sep := hsep, qc := hqc, ι := ι₂, oi := hoi,
      hgen := hgen₂, hmax := hmax₂, U' := U'', m' := m'', hU'₁ := h1, hU'₂ := h2, hΦ' := h3,
        hΦ'₁ := h4, hΦ'₂ := h5,
      hΨ' := h6, hΨ'₁ := h7, hΨ'₂ := h8, hassoc' := hassoc₂, hext := hext₂ }
  have hE₂t : E₂.t R'' = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (RingHom.id R'')) = 𝟙 _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  let π : E₂.X ⟶ E.X := pullback.map _ _ _ _ (𝟙 _) (E.t R'') (𝟙 _)
      (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id]; exact hs)
  have hπ₁ : π ≫ E.prX = E₂.prX := by
    simp only [π, pullback.lift_fst, Category.comp_id]
  have hπ₂ : π ≫ pullback.snd _ E.s = pullback.snd _ E₂.s ≫ E.t R'' := by
    simp only [π, pullback.lift_snd]
  have hρ : E.ρ = E₂.ρ ≫ π := by
    apply pullback.hom_ext
    · simp only [Level.ρ, π, Category.assoc, pullback.lift_fst, Category.comp_id]
    · simp only [Level.ρ, π, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      change _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom
        (algebraMap E.R' R''))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  have hUX : E₂.UX = π ⁻¹ᵁ E.UX := by
    change E₂.prX ⁻¹ᵁ U = π ⁻¹ᵁ (E.prX ⁻¹ᵁ U)
    rw [← Scheme.Hom.comp_preimage, hπ₁]
  let V : E₂.X.Opens := π ⁻¹ᵁ (E.D hS)
  have hUXV : E₂.UX ≤ V := by rw [hUX]; exact fun q hq => E.UX_le_D hS hq
  have hlift : (π.resLE (E.D hS) V le_rfl ≫ E.M hS) ≫ E.y' = (V.ι ≫ pullback.snd _ E₂.s) ≫ E.t
    R'' := by
    rw [Category.assoc, E.M_comp_y', ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      hπ₂,
      Category.assoc]
  let g : (V : Scheme.{u}) ⟶ Y'' :=
    pullback.lift (π.resLE (E.D hS) V le_rfl ≫ E.M hS) (V.ι ≫ pullback.snd _ E₂.s) hlift ≫ j
  let κ : (E₂.UX : Scheme.{u}) ⟶ (E.UX : Scheme.{u}) := π.resLE E.UX E₂.UX (le_of_eq hUX)
  have hκ : κ ≫ E.UX.ι = E₂.UX.ι ≫ π := Scheme.Hom.resLE_comp_ι _ _
  have hκres : κ ≫ E.prX.resLE U E.UX le_rfl = E₂.prX.resLE U E₂.UX le_rfl := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hκ,
      Category.assoc, hπ₁,
      Scheme.Hom.resLE_comp_ι]
  have hcondE : (E.prX.resLE U E.UX le_rfl ≫ m.1) ≫ y = (E.UX.ι ≫ pullback.snd _ E.s) ≫ E.s := by
    rw [Category.assoc, m.2, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc,
      pullback.condition]
  have hcond₂ : (E₂.prX.resLE U E₂.UX le_rfl ≫ m.1) ≫ y = (E₂.UX.ι ≫ pullback.snd _ E₂.s) ≫ E₂.s
    := by
    rw [Category.assoc, m.2, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc,
      pullback.condition]
  have hg : E₂.X.homOfLE hUXV ≫ g = E₂.hom := by
    change _ = pullback.lift _ _ hcond₂ ≫ ι₂.1
    simp only [g, ← Category.assoc]
    refine hjc (pullback.lift _ _ hcond₂) (κ ≫ pullback.lift _ _ hcondE) _ ?_ ?_ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hκres]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, ← Category.assoc, hκ,
      Category.assoc, hπ₂,
        Category.assoc]
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      change _ = κ ≫ E.hom
      rw [← E.homOfLE_M hS, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono (E.D hS).ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι, hκ]
    · rw [Category.assoc, pullback.lift_snd, Scheme.homOfLE_ι_assoc, pullback.lift_snd]
  have hVD : V ≤ E₂.D hS := E₂.le_D_of_hom hS V hUXV g hg
  have hmono : E₂.Z hS ⊆ E.Z hS := by
    intro ω hω hω'
    apply hω
    apply hVD
    change π.base (E₂.ρ.base ω) ∈ (E.D hS : Set ↥E.X)
    rw [← Scheme.Hom.comp_apply, ← hρ]
    simpa only [Level.Z, Set.mem_preimage, Set.mem_compl_iff, not_not] using hω'
  refine ⟨E₂, ⟨a'', ha''⟩, hmono, ?_⟩
  intro b hb heq
  have hs₂ : Spec.map (CommRingCat.ofHom (algebraMap R R'')) = E₂.t R'' ≫ E₂.s := by
    rw [hE₂t, Category.id_comp]
  let P₂ : pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) ⟶ E₂.X := E₂.P _ hs₂ a ha
  have hP₂π : P₂ ≫ π = E.P _ hs a ha := by
    apply pullback.hom_ext
    · rw [Category.assoc, hπ₁, E₂.P_prX, E.P_prX]
    · rw [Category.assoc, hπ₂, E₂.P_snd_assoc, E.P_snd, hE₂t, Category.id_comp]
  let θ₁ : E₂.X ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) :=
    pullback.lift (E₂.prX ≫ pullback.fst y y) (pullback.snd _ E₂.s) (by rw [Category.assoc]; exact
      pullback.condition)
  let θ₂ : E₂.X ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) :=
    pullback.lift (E₂.prX ≫ pullback.snd y y) (pullback.snd _ E₂.s)
      (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact pullback.condition)
  have hθ : (θ₁ ≫ ι₂.1) ≫ y'' = (θ₂ ≫ ι₂.1) ≫ y'' := by
    simp only [Category.assoc, ι₂.2, θ₁, θ₂, pullback.lift_snd]
  let κ₂ : E₂.X ⟶ pullback y'' y'' := pullback.lift (θ₁ ≫ ι₂.1) (θ₂ ≫ ι₂.1) hθ
  let a₂ : Spec (CommRingCat.of R'') ⟶ pullback y (Spec.map (CommRingCat.ofHom (algebraMap R
    R''))) :=
    pullback.lift a (𝟙 _) (by rw [Category.id_comp]; exact ha)
  have hq₁ : (P₂ ≫ κ₂) ≫ pullback.fst y'' y'' =
      𝟙 _ ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R''))) ≫ a₂ ≫ ι₂.1 := by
    rw [Category.id_comp, Category.assoc, pullback.lift_fst, ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, E₂.P_prX_assoc, pullback.lift_fst, Category.assoc,
      pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, E₂.P_snd, Category.assoc, pullback.lift_snd, hE₂t]
  have hq₂ : (P₂ ≫ κ₂) ≫ pullback.snd y'' y'' = 𝟙 _ ≫ ι₂.1 := by
    rw [Category.id_comp, Category.assoc, pullback.lift_snd, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp ι₂.1]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, E₂.P_prX_assoc, pullback.lift_snd, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, E₂.P_snd, hE₂t, Category.id_comp, Category.comp_id]
  have hrange := hprog a₂ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (𝟙 _) (P₂ ≫ κ₂)
    hq₁ hq₂
  have hbD₂ : κ₂.base (P₂.base b) ∈ (D₂ : Set ↥(pullback y'' y'')) :=
    hrange ⟨b, (Scheme.Hom.comp_apply _ _ _).symm⟩
  let V₂ : E₂.X.Opens := κ₂ ⁻¹ᵁ D₂
  let t' : (E₂.UX : Scheme.{u}) ⟶ Spec (CommRingCat.of R'') := E₂.UX.ι ≫ pullback.snd _ E₂.s
  have hw : (E₂.prX.resLE U E₂.UX le_rfl ≫ U.ι ≫ pullback.fst y y ≫ y) =
      t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'')) := by
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, pullback.condition,
      Category.assoc]
  have hwa : (E₂.prX.resLE U E₂.UX le_rfl ≫ U.ι ≫ pullback.fst y y) ≫ y =
      t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'')) := by
    simp only [Category.assoc]; exact hw
  have hwb : (E₂.prX.resLE U E₂.UX le_rfl ≫ U.ι ≫ pullback.snd y y) ≫ y =
      t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'')) := by
    simp only [Category.assoc]; rw [← pullback.condition (f := y) (g := y)]; exact hw
  have hwc : (E₂.prX.resLE U E₂.UX le_rfl ≫ m.1) ≫ y = t' ≫ Spec.map (CommRingCat.ofHom
    (algebraMap R R'')) := by
    rw [Category.assoc, m.2]; exact hw
  let wpt : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R''))) (U.ι ≫
    pullback.fst y y ≫ y) :=
    ⟨E₂.prX.resLE U E₂.UX le_rfl, hw⟩
  let apt : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R''))) y := ⟨_, hwa⟩
  let bpt : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R''))) y := ⟨_, hwb⟩
  let cpt : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R''))) y := ⟨_, hwc⟩
  obtain ⟨w', hw'₁, hw'₂, hw'₃⟩ := hext₂ t' wpt apt bpt cpt rfl rfl rfl
  have hθ₁ : E₂.UX.ι ≫ θ₁ =
      (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'')))
        apt).1 := by
    rw [RelativeGroupLaw.baseChangePointOfBase_coe]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      change E₂.UX.ι ≫ E₂.prX ≫ pullback.fst y y = (E₂.prX.resLE U E₂.UX le_rfl ≫ U.ι) ≫
        pullback.fst y y
      rw [Scheme.Hom.resLE_comp_ι, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hθ₂ : E₂.UX.ι ≫ θ₂ =
      (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'')))
        bpt).1 := by
    rw [RelativeGroupLaw.baseChangePointOfBase_coe]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      change E₂.UX.ι ≫ E₂.prX ≫ pullback.snd y y = (E₂.prX.resLE U E₂.UX le_rfl ≫ U.ι) ≫
        pullback.snd y y
      rw [Scheme.Hom.resLE_comp_ι, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hκ₂ : E₂.UX.ι ≫ κ₂ = w'.1 ≫ U''.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hθ₁, Category.assoc, hw'₁]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hθ₂, Category.assoc, hw'₂]
  have hUXV₂ : E₂.UX ≤ V₂ := by
    intro q hq
    change κ₂.base q ∈ (D₂ : Set ↥(pullback y'' y''))
    apply hle
    let q' : ↥(E₂.UX : Scheme.{u}) := ⟨q, hq⟩
    have hq' : κ₂.base q = U''.ι (w'.1 q') := congrArg (fun f => f q') hκ₂
    rw [hq']
    exact (w'.1 q').2
  let g₂ : (V₂ : Scheme.{u}) ⟶ Y'' := κ₂.resLE D₂ V₂ le_rfl ≫ M₂.1
  have hg₂ : E₂.X.homOfLE hUXV₂ ≫ g₂ = E₂.hom := by
    have hww : E₂.X.homOfLE hUXV₂ ≫ κ₂.resLE D₂ V₂ le_rfl = w'.1 ≫ (pullback y'' y'').homOfLE
      hle := by
      rw [← cancel_mono D₂.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc, hκ₂,
        Category.assoc, Scheme.homOfLE_ι]
    simp only [g₂, ← Category.assoc, hww]
    rw [Category.assoc, hM₂, hw'₃, RelativeGroupLaw.baseChangePointOfBase_coe]
    change _ = pullback.lift _ _ hcond₂ ≫ ι₂.1
    rfl
  have hV₂D : V₂ ≤ E₂.D hS := E₂.le_D_of_hom hS V₂ hUXV₂ g₂ hg₂
  have hbD : P₂.base b ∈ (E₂.D hS : Set ↥E₂.X) := hV₂D hbD₂
  have hbcl : (pullback.snd _ E₂.s).base (P₂.base b) = IsLocalRing.closedPoint R'' := by
    by_contra hne
    apply hb
    apply E.UX_le_D hS
    change E.prX.base ((E.P _ hs a ha).base b) ∈ U
    rw [← hP₂π, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply _ E.prX, hπ₁]
    exact E₂.mem_UX_of_ne hS _ hne
  have : IsLocalHom (CommRingCat.ofHom ψ).hom := by
    refine ⟨fun x hx => ?_⟩
    by_contra hxu
    have := hψm x ((IsLocalRing.mem_maximalIdeal x).mpr hxu)
    rw [show (CommRingCat.ofHom ψ).hom x = ψ x from rfl, this] at hx
    exact not_isUnit_zero hx
  have hpt : (pullback.snd _ E₂.s).base (P₂.base b) =
      (Spec.map (CommRingCat.ofHom ψ)).base (IsLocalRing.closedPoint K) := by
    rw [hbcl]
    exact (Spec_closedPoint (R := CommRingCat.of R'') (S := CommRingCat.of K) (f :=
      CommRingCat.ofHom ψ)).symm
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd _ E₂.s)
    (g := Spec.map (CommRingCat.ofHom ψ)) (P₂.base b) (IsLocalRing.closedPoint K) hpt
  let lam : pullback (pullback.snd _ E₂.s) (Spec.map (CommRingCat.ofHom ψ)) ⟶ Ω y φ₀ :=
    pullback.lift (pullback.fst _ _ ≫ E₂.prX) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition (f := pullback.fst y y ≫ y) (g := E₂.s), ←
        Category.assoc,
            pullback.condition (f := pullback.snd (pullback.fst y y ≫ y) E₂.s) (g := Spec.map
              (CommRingCat.ofHom ψ)),
            Category.assoc]
          exact congrArg (pullback.snd _ _ ≫ ·) E₂.specMap_φ_comp_s)
  have hlam : lam ≫ E₂.ρ = pullback.fst _ _ := by
    apply pullback.hom_ext
    · simp only [lam, Level.ρ, Category.assoc, pullback.lift_fst, Category.comp_id]
    · simp only [lam, Level.ρ, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact pullback.condition.symm
  let ω : ↥(Ω y φ₀) := lam.base z
  have hω₂ : E₂.ρ.base ω = P₂.base b := by
    change (lam ≫ E₂.ρ).base z = _
    rw [hlam]; exact hz₁
  have hωE : E.ρ.base ω = (E.P _ hs a ha).base b := by
    rw [hρ, Scheme.Hom.comp_apply, hω₂, ← Scheme.Hom.comp_apply, hP₂π]
  have h₁ : ω ∈ E.Z hS := by
    change E.ρ.base ω ∈ (E.D hS : Set ↥E.X)ᶜ
    rw [hωE]; exact hb
  have h₂ : ω ∉ E₂.Z hS := by
    change ¬ (E₂.ρ.base ω ∈ (E₂.D hS : Set ↥E₂.X)ᶜ)
    rw [hω₂]; exact fun h => h hbD
  exact h₂ (heq ▸ h₁)

end Next

end Level

scoped instance level_smooth_sndXOutInst (E : Level y U m K φ₀) [Smooth y] :
    Smooth (pullback.snd (pullback.fst y y ≫ y) E.s) := Level.smooth_sndX ..

scoped instance level_isReduced_XOutInst (E : Level y U m K φ₀) [Smooth y] : IsReduced E.X :=
  Level.isReduced_X ..

scoped instance level_isSeparated_YPrOutInst (E : Level y U m K φ₀) [Smooth y] : E.Y'.IsSeparated :=
  Level.isSeparated_Y' ..

scoped instance level_isReduced_DOutInst (E : Level y U m K φ₀) [Smooth y] (hS : Strict y U m) :
    IsReduced ((E.D hS : E.X.Opens) : Scheme.{u}) := Level.isReduced_D ..

section Final

variable [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem s₀_eq_id : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (CommRingCat.of R))
  := by
  change Spec.map (CommRingCat.ofHom (RingHom.id R)) = 𝟙 _
  rw [CommRingCat.ofHom_id, Spec.map_id]

private noncomputable def base (hS : Strict y U m) (hφ₀m : ∀ x ∈ IsLocalRing.maximalIdeal R, φ₀
  x = 0) :
    Level y U m K φ₀ where
  R' := R
  φ := φ₀
  hφ := RingHom.comp_id _
  hφm := hφ₀m
  Y' := Y
  y' := y
  ι := ⟨pullback.fst y _, by rw [pullback.condition, s₀_eq_id, Category.comp_id]⟩
  oi := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
      rw [s₀_eq_id]
      infer_instance
    exact MorphismProperty.pullback_fst (P := (@IsOpenImmersion : MorphismProperty Scheme.{u})) _
      _ this
  hgen := fun p _ => by
    have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
      rw [s₀_eq_id]
      infer_instance
    exact (MorphismProperty.of_isPullback
      (P := (@Surjective : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback y _).flip this).surj p
  hmax := fun p _ => by
    have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
      rw [s₀_eq_id]
      infer_instance
    exact (MorphismProperty.of_isPullback
      (P := (@Surjective : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback y _).flip this).surj p
  U' := U
  m' := m
  hU'₁ := hS.hU₁
  hU'₂ := hS.hU₂
  hΦ' := hS.hΦ
  hΦ'₁ := hS.hΦ₁
  hΦ'₂ := hS.hΦ₂
  hΨ' := hS.hΨ
  hΨ'₁ := hS.hΨ₁
  hΨ'₂ := hS.hΨ₂
  hassoc' := hS.hassoc
  hext := by
    intro T t' w a b c ha hb hc
    refine ⟨⟨w.1, by rw [w.2, s₀_eq_id, Category.comp_id]⟩, ?_, ?_, ?_⟩
    · rw [RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]; exact ha.symm
    · rw [RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]; exact hb.symm
    · rw [RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]; exact hc.symm

end Final

end Main

theorem main
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hS : Strict y U m) (hYk : ∃ x : Y, y.base x = IsLocalRing.closedPoint R) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
      Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (Y' : Scheme.{u}) (y' : Y' ⟶ Spec (CommRingCat.of R'))
      (ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y')
      (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'),
      Smooth y' ∧ IsSeparated y' ∧ LocallyOfFiniteType y' ∧ QuasiCompact y' ∧
      IsOpenImmersion ι.1 ∧
      (∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.1.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
          (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
        u.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.fst y' y' →
        p.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 →
        p.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.snd y' y' →
        q.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ U'.ι ≫ pullback.fst y' y' →
        q.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ m'.1 →
        p.1 ≫ m'.1 = q.1 ≫ m'.1) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
            pullback.fst y y ≫ y))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y),
        a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
        ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
          w'.1 ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) a).1 ≫ ι.1 ∧
          w'.1 ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) b).1 ≫ ι.1 ∧
          w'.1 ≫ m'.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
            (algebraMap R R'))) c).1 ≫ ι.1) ∧
      (∃ a' : Spec (CommRingCat.of R') ⟶ Y', a' ≫ y' = 𝟙 _) ∧
      (∀ (R'' : Type u) (_ : CommRing R'') (_ : IsDomain R'') (_ : IsDiscreteValuationRing R'')
          (_ : Algebra R' R'') (_ : Module.Finite R' R'') (_ : Algebra.Etale R' R'') (_ :
            Module.FaithfullyFlat R' R'')
          (a : Spec (CommRingCat.of R'') ⟶ Y),
        a ≫ y = (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
          (CommRingCat.ofHom (algebraMap R R'))) →
        ∃ τ : pullback y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
          (CommRingCat.ofHom (algebraMap R R')))) ⟶ pullback y' (Spec.map (CommRingCat.ofHom
            (algebraMap R' R''))),
          τ ≫ pullback.snd y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = pullback.snd
            y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom
              (algebraMap R R')))) ∧
          ∀ {T : Scheme.{u}} (x : T ⟶ pullback y ((Spec.map (CommRingCat.ofHom (algebraMap R'
            R''))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))))
            (w : T ⟶ (U : Scheme.{u})) (v : T ⟶ pullback y (Spec.map (CommRingCat.ofHom
              (algebraMap R R')))),
            w ≫ U.ι ≫ pullback.fst y y = x ≫ pullback.snd y ((Spec.map (CommRingCat.ofHom
              (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫ a →
            w ≫ U.ι ≫ pullback.snd y y = x ≫ pullback.fst y ((Spec.map (CommRingCat.ofHom
              (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) →
            v ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = w ≫ m.1 →
            v ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫
              pullback.snd y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
                (CommRingCat.ofHom (algebraMap R R')))) ≫ (Spec.map (CommRingCat.ofHom
                  (algebraMap R' R''))) →
            x ≫ τ ≫ pullback.fst y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = v ≫
              ι.1) := by
  classical
  let k := IsLocalRing.ResidueField R
  let K := AlgebraicClosure k
  let φ₀ : R →+* K := (algebraMap k K).comp (IsLocalRing.residue R)
  have hφ₀m : ∀ x ∈ IsLocalRing.maximalIdeal R, φ₀ x = 0 := fun x hx => by
    change algebraMap k K (IsLocalRing.residue R x) = 0
    rw [(IsLocalRing.residue_eq_zero_iff x).mpr hx, map_zero]
  obtain ⟨x₀, hx₀⟩ := hYk
  obtain ⟨R₁, _, _, _, _, _, _, _, _, _, a₁, -, ha₁, -⟩ :=
    (open AlgebraicGeometry.Smooth in
      exists_finite_etale_dvr_specMap_comp_eq_apply_closedPoint_mem_of_henselianLocalRing
      y ⊤ x₀ hx₀ trivial)
  let : Algebra (base (K := K) hS hφ₀m).R' R₁ := ‹Algebra R R₁›
  have : Module.Finite (base (K := K) hS hφ₀m).R' R₁ := ‹Module.Finite R R₁›
  have : Algebra.Etale (base (K := K) hS hφ₀m).R' R₁ := ‹Algebra.Etale R R₁›
  have : Module.FaithfullyFlat (base (K := K) hS hφ₀m).R' R₁ := ‹Module.FaithfullyFlat R R₁›
  have : IsScalarTower R (base (K := K) hS hφ₀m).R' R₁ := IsScalarTower.of_algebraMap_eq (fun _
    => rfl)
  obtain ⟨E₁, hE₁sec, -, -⟩ := (base (K := K) hS hφ₀m).exists_next hS
    ((base (K := K) hS hφ₀m).t R₁ ≫ (base (K := K) hS hφ₀m).s) rfl a₁ (ha₁.trans (base (K := K)
      hS hφ₀m).s₂_eq)
  have : LocallyOfFiniteType (pullback.snd (pullback.fst y y ≫ y) (Spec.map (CommRingCat.ofHom
    φ₀))) :=
    MorphismProperty.of_isPullback
      (P := (@LocallyOfFiniteType : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback (pullback.fst y y ≫ y)
        (Spec.map (CommRingCat.ofHom φ₀))) inferInstance
  have : QuasiCompact (pullback.snd (pullback.fst y y ≫ y) (Spec.map (CommRingCat.ofHom φ₀))) :=
    MorphismProperty.of_isPullback
      (P := (@QuasiCompact : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback (pullback.fst y y ≫ y)
        (Spec.map (CommRingCat.ofHom φ₀))) inferInstance
  have : IsLocallyNoetherian (Level.Ω y φ₀) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (pullback.fst y y ≫ y) (Spec.map
      (CommRingCat.ofHom φ₀)))
  have : CompactSpace ↥(Level.Ω y φ₀) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (pullback.fst y y ≫ y) (Spec.map
      (CommRingCat.ofHom φ₀)))
  have : IsNoetherian (Level.Ω y φ₀) := {}
  obtain ⟨C, ⟨E, hEsec, rfl⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α :=
    TopologicalSpace.Closeds ↥(Level.Ω y φ₀)))
    {C | ∃ E : Level y U m K φ₀, E.HasSec ∧ (⟨E.Z hS, E.isClosed_Z hS⟩ :
      TopologicalSpace.Closeds ↥(Level.Ω y φ₀)) = C}
    ⟨_, E₁, hE₁sec, rfl⟩
  refine ⟨E.R', inferInstance, inferInstance, inferInstance, E.alg, E.fin, E.et, E.ff, E.Y',
    E.y', E.ι, E.U', E.m',
    E.sm, E.sep, inferInstance, E.qc, E.oi, E.hgen, E.hmax, E.hU'₁, E.hU'₂, E.hΦ', E.hΦ'₁,
      E.hΦ'₂, E.hΨ', E.hΨ'₁, E.hΨ'₂,
    E.hassoc', E.hext, hEsec, ?_⟩
  intro R'' _ _ _ _ _ _ _ a ha
  by_contra hn
  let : Algebra R R'' := ((algebraMap E.R' R'').comp (algebraMap R E.R')).toAlgebra
  have : IsScalarTower R E.R' R'' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite R R'' := Module.Finite.trans E.R' R''
  have : Algebra.Etale R R'' := Algebra.Etale.comp R E.R' R''
  have : Module.FaithfullyFlat R R'' := Module.FaithfullyFlat.trans R E.R' R''
  obtain ⟨b, hb⟩ := E.exists_not_mem_D hS (E.t R'' ≫ E.s) rfl a ha hn
  obtain ⟨E₂, hE₂sec, hsub, hne⟩ := E.exists_next hS (E.t R'' ≫ E.s) rfl a ha
  refine hmin ⟨E₂.Z hS, E₂.isClosed_Z hS⟩ ⟨E₂, hE₂sec, rfl⟩ (lt_of_le_of_ne hsub ?_)
  intro h
  exact hne b hb (congrArg (fun C : TopologicalSpace.Closeds ↥(Level.Ω y φ₀) => (C : Set
    ↥(Level.Ω y φ₀))) h)

end TranslationRefinement

end AbelianVarieties.NOSProofs.EtaleTranslationExtensions

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology
open AbelianVarieties.NOSProofs.EtaleTranslationExtensions

universe u

theorem exists_etale_translation_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫
        pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y
        = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (hYk : ∃ x : Y, y.base x = IsLocalRing.closedPoint R)
    (hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q
      ∈ U) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
      Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (Y' : Scheme.{u}) (y' : Y' ⟶ Spec (CommRingCat.of R'))
      (ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y')
      (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'),
      Smooth y' ∧ IsSeparated y' ∧ LocallyOfFiniteType y' ∧ QuasiCompact y' ∧
      IsOpenImmersion ι.1 ∧
      (∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.1.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
          (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
        u.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.fst y' y' →
        p.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 →
        p.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.snd y' y' →
        q.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ U'.ι ≫ pullback.fst y' y' →
        q.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ m'.1 →
        p.1 ≫ m'.1 = q.1 ≫ m'.1) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
            pullback.fst y y ≫ y))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y),
        a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
        ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
          w'.1 ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) a).1 ≫ ι.1 ∧
          w'.1 ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) b).1 ≫ ι.1 ∧
          w'.1 ≫ m'.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
            (algebraMap R R'))) c).1 ≫ ι.1) ∧
      (∃ a' : Spec (CommRingCat.of R') ⟶ Y', a' ≫ y' = 𝟙 _) ∧
      (∀ (R'' : Type u) (_ : CommRing R'') (_ : IsDomain R'') (_ : IsDiscreteValuationRing R'')
          (_ : Algebra R' R'') (_ : Module.Finite R' R'') (_ : Algebra.Etale R' R'') (_ :
            Module.FaithfullyFlat R' R'')
          (a : Spec (CommRingCat.of R'') ⟶ Y),
        a ≫ y = (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
          (CommRingCat.ofHom (algebraMap R R'))) →
        ∃ τ : pullback y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
          (CommRingCat.ofHom (algebraMap R R')))) ⟶ pullback y' (Spec.map (CommRingCat.ofHom
            (algebraMap R' R''))),
          τ ≫ pullback.snd y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = pullback.snd
            y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom
              (algebraMap R R')))) ∧
          ∀ {T : Scheme.{u}} (x : T ⟶ pullback y ((Spec.map (CommRingCat.ofHom (algebraMap R'
            R''))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))))
            (w : T ⟶ (U : Scheme.{u})) (v : T ⟶ pullback y (Spec.map (CommRingCat.ofHom
              (algebraMap R R')))),
            w ≫ U.ι ≫ pullback.fst y y = x ≫ pullback.snd y ((Spec.map (CommRingCat.ofHom
              (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫ a →
            w ≫ U.ι ≫ pullback.snd y y = x ≫ pullback.fst y ((Spec.map (CommRingCat.ofHom
              (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) →
            v ≫ pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = w ≫ m.1 →
            v ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫
              pullback.snd y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
                (CommRingCat.ofHom (algebraMap R R')))) ≫ (Spec.map (CommRingCat.ofHom
                  (algebraMap R' R''))) →
            x ≫ τ ≫ pullback.fst y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = v ≫
              ι.1) :=
  TranslationRefinement.main y U m ⟨hU₁, hU₂, hΦ, hΦ₁, hΦ₂, hΨ, hΨ₁, hΨ₂, hassoc, hUK⟩ hYk

end NeronModelInfra

namespace AbelianVarieties.NOSProofs.EtaleTranslationExtensions
end AbelianVarieties.NOSProofs.EtaleTranslationExtensions
end

section

namespace AbelianVarieties.NOSProofs.EtaleTranslationCovers

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace MaximalSpecializations

theorem exists_maximal_specializes {X : Scheme.{u}} (S : Set X) (hS : IsClosed S) (x : X) (hx :
  x ∈ S) :
    ∃ η ∈ S, η ⤳ x ∧ ∀ y ∈ S, y ⤳ η → y = η := by
  have : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  set Z : Set S := irreducibleComponent (⟨x, hx⟩ : S) with hZ
  have hZirr : IsIrreducible Z := isIrreducible_irreducibleComponent
  have hZcl : IsClosed Z :=
    isClosed_of_mem_irreducibleComponents _ (irreducibleComponent_mem_irreducibleComponents _)
  obtain ⟨η, hη⟩ := QuasiSober.sober hZirr hZcl
  refine ⟨η.1, η.2, ?_, ?_⟩
  · have h1 : η ⤳ (⟨x, hx⟩ : S) := hη.specializes mem_irreducibleComponent
    exact h1.map continuous_subtype_val
  · intro y hyS hyη
    have h1 : (⟨y, hyS⟩ : S) ⤳ η := by
      rwa [← Topology.IsInducing.subtypeVal.specializes_iff]
    have h2 : Z ⊆ closure {(⟨y, hyS⟩ : S)} := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 h1))
        isClosed_closure
    have h3 : closure {(⟨y, hyS⟩ : S)} = Z :=
      eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible h2
    have h4 : IsGenericPoint (⟨y, hyS⟩ : S) Z := h3
    exact congrArg Subtype.val (h4.eq hη)

end MaximalSpecializations

end AbelianVarieties.NOSProofs.EtaleTranslationCovers

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology
open AbelianVarieties.NOSProofs.EtaleTranslationCovers
open AbelianVarieties.NOSProofs.EtaleTranslationCovers.MaximalSpecializations

open NeronModelInfra renaming
 exists_forall_dense_preimage_fibre_comp_eq_comp_of_forall_dense_preimage_fibre_of_relativeGroupLaw
 → restrictMultiplication

universe u

theorem exists_etale_translation_cover
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hXk : ∃ x : X, f.base x = IsLocalRing.closedPoint R)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (_hW₁ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p
      ∈ W)
    (_hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R
        → y = p) →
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
    (_hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R
        → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)).base)
    (hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (_hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R
        → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (_hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q
      ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd
      f f).base q ∈ X' ∧
      m.1.base ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈
              U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈
              U}))) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
      Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (Y' : Scheme.{u}) (y' : Y' ⟶ Spec (CommRingCat.of R'))
      (ι : SchemeHomOver (pullback.snd (X'.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R
        R')))) y')
      (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'),
      Smooth y' ∧ IsSeparated y' ∧ LocallyOfFiniteType y' ∧ QuasiCompact y' ∧
      IsOpenImmersion ι.1 ∧
      (∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.1.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.1.base) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
          (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
        u.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.fst y' y' →
        p.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 →
        p.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.snd y' y' →
        q.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ U'.ι ≫ pullback.fst y' y' →
        q.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ m'.1 →
        p.1 ≫ m'.1 = q.1 ≫ m'.1) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
            pullback.fst f f ≫ f))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (X'.ι ≫
            f)),
        a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
        c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
        ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
          w'.1 ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) a).1 ≫ ι.1 ∧
          w'.1 ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) b).1 ≫ ι.1 ∧
          w'.1 ≫ m'.1 = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
            (algebraMap R R'))) c).1 ≫ ι.1) ∧
      (∃ a' : Spec (CommRingCat.of R') ⟶ Y', a' ≫ y' = 𝟙 _) ∧
      (∀ q : ↑(pullback y' y'), (pullback.fst y' y').base q ∈ Set.range ι.1.base →
        (pullback.snd y' y').base q ∈ Set.range ι.1.base → q ∈ U') := by
  classical
  obtain ⟨UY, mY, hY₁, hY₂, hYΦ, hYΦ₁, hYΦ₂, hYΨ, hYΨ₁, hYΨ₂, hassocY, hgenY, hrel⟩ :=
    restrictMultiplication
      K LXK f e W m hmK hΦ hΨ X' U hUW hU₁ hU₂ hU₃
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : CompactSpace ↥(X' : Scheme.{u}) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (X' : Set X))
  have : IsNoetherian (X' : Scheme.{u}) := {}
  have : QuasiCompact (X'.ι ≫ f) := inferInstance
  have : Smooth (X'.ι ≫ f) := inferInstance
  have : IsSeparated (X'.ι ≫ f) := inferInstance
  have : LocallyOfFiniteType (X'.ι ≫ f) := inferInstance
  have hYk : ∃ x : ↥(X' : Scheme.{u}), (X'.ι ≫ f).base x = IsLocalRing.closedPoint R := by
    obtain ⟨x₀, hx₀⟩ := hXk
    have hS : IsClosed {x : X | f.base x = IsLocalRing.closedPoint R} := by
      have : IsClosed ({IsLocalRing.closedPoint R} : Set (Spec (CommRingCat.of R))) :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 (IsLocalRing.maximalIdeal.isMaximal R)
      exact this.preimage f.base.hom.continuous
    obtain ⟨η, hηS, -, hηmax⟩ := exists_maximal_specializes {x : X | f.base x =
      IsLocalRing.closedPoint R} hS x₀ hx₀
    have hηX' : η ∈ X' := hX'₂ η hηS (fun y hy hyk => hηmax y hyk hy)
    exact ⟨⟨η, hηX'⟩, hηS⟩
  obtain ⟨R', instCR, instDom, instDVR, instAlg, instFin, instEt, instFF, Y', y', ι, U', m',
      hsm, hsep, hloft, hqc, hιo, hgen, hmax, hU'₁, hU'₂, hΦ', hΦ'₁, hΦ'₂, hΨ', hΨ'₁, hΨ'₂,
        hassoc',
      hext, hsec, hstat⟩ :=
    NeronModelInfra.exists_etale_translation_extension
      (X'.ι ≫ f) UY mY hY₁ hY₂ hYΦ hYΦ₁ hYΦ₂ hYΨ hYΨ₁ hYΨ₂ (fun t u v p q => hassocY t u v p q)
        hYk hgenY
  have : Smooth y' := hsm
  have : IsSeparated y' := hsep
  have : LocallyOfFiniteType y' := hloft
  have : QuasiCompact y' := hqc
  have : IsOpenImmersion ι.1 := hιo
  obtain ⟨U'', hle, m'', hm''m', hU''₁, hU''₂, hΦ'', hΦ''₁, hΦ''₂, hΨ'', hΨ''₁, hΨ''₂, hassoc'',
    hsq⟩ :=
    exists_opens_forall_mem_of_mem_range_of_forall_exists_translation_of_henselianLocalRing
      (X'.ι ≫ f) UY mY hY₁ hY₂ hYΦ hYΦ₁ hYΦ₂ hYΨ hYΨ₁ hYΨ₂ (fun t u v p q => hassocY t u v p q)
        hgenY
      R' y' ι U' m' hU'₁ hU'₂ hΦ' hΦ'₁ hΦ'₂ hΨ' hΨ'₁ hΨ'₂ (fun t u v p q => hassoc' t u v p q)
      (fun t' w a b c ha hb hc => hext t' w a b c ha hb hc) hstat
  refine ⟨R', instCR, instDom, instDVR, instAlg, instFin, instEt, instFF, Y', y', ι, U'', m'',
    hsm, hsep, hloft, hqc, hιo, hgen, hmax, hU''₁, hU''₂, hΦ'', hΦ''₁, hΦ''₂, hΨ'', hΨ''₁, hΨ''₂,
    (fun t u v p q => hassoc'' t u v p q), ?_, hsec, hsq⟩
  intro T t' w a b c ha hb hc
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := hrel w.1 a.1 b.1 ha hb
  have hcv : c.1 = v ≫ mY.1 := by
    rw [← cancel_mono X'.ι, Category.assoc, hv₃, hc]
  let wY : SchemeHomOver (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
      (UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f)) :=
    ⟨v, by
      have h := a.2
      rw [← hv₁] at h
      simpa only [Category.assoc] using h⟩
  obtain ⟨w', e₁, e₂, e₃⟩ := hext t' wY a b c hv₁.symm hv₂.symm hcv
  refine ⟨⟨w'.1 ≫ (pullback y' y').homOfLE hle, ?_⟩, ?_, ?_, ?_⟩
  · rw [Category.assoc, Scheme.homOfLE_ι_assoc]; exact w'.2
  · change (w'.1 ≫ (pullback y' y').homOfLE hle) ≫ U''.ι ≫ pullback.fst y' y' = _
    rw [Category.assoc, Scheme.homOfLE_ι_assoc]; exact e₁
  · change (w'.1 ≫ (pullback y' y').homOfLE hle) ≫ U''.ι ≫ pullback.snd y' y' = _
    rw [Category.assoc, Scheme.homOfLE_ι_assoc]; exact e₂
  · change (w'.1 ≫ (pullback y' y').homOfLE hle) ≫ m''.1 = _
    rw [Category.assoc, hm''m']; exact e₃

end NeronModelInfra

namespace AbelianVarieties.NOSProofs.EtaleTranslationCovers
end AbelianVarieties.NOSProofs.EtaleTranslationCovers
end

end Src_DotTwoNeronPort124

section Src_DotTwoNeronPort176

section

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeTheory.NOSProofs.DifferentialBases

theorem stalk_comp_formula {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of R)) (y : Y) :
    Y.fromSpecStalk y ≫ f =
      Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ Y.presheaf.germ ⊤ y trivial) := by
  calc
    Y.fromSpecStalk y ≫ f =
        Y.fromSpecStalk y ≫ (f ≫ (Spec (CommRingCat.of R)).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
      simp only [Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
    _ = Spec.map (Y.presheaf.germ ⊤ y trivial) ≫ Spec.map f.appTop ≫
        Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
      rw [Scheme.toSpecΓ_naturality]
      simpa only [Category.assoc] using
        congrArg (fun h : Spec (Y.presheaf.stalk y) ⟶ Spec Γ(Y, ⊤) =>
          h ≫ Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv)
          (Scheme.fromSpecStalk_toSpecΓ Y y)
    _ = _ := by rw [← Spec.map_comp, ← Spec.map_comp, Category.assoc]

end SchemeTheory.NOSProofs.DifferentialBases

namespace AlgebraicGeometry.SmoothOfRelativeDimension

theorem nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq
    {R : Type u} [CommRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (n : ℕ) [SmoothOfRelativeDimension n f] (y : Y)
    [Algebra R (Y.presheaf.stalk y)]
    (halg : Y.fromSpecStalk y ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) :
    Nonempty (Module.Basis (Fin n) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R])) := by
  classical
  obtain ⟨U, hU, V, hV, hyV, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) y
  obtain ⟨r, s, hys, e₁, hf₁⟩ := exists_basicOpen_le_appLE_of_appLE_of_isAffine
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n).right
    (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves n).away
    y ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ ⟨V, hV⟩ ⟨V, hV⟩ hyV hyV e hf (by trivial)
  set W : Y.Opens := Y.basicOpen s with hW
  have hWaff : IsAffineOpen W := hV.basicOpen s
  have hyW : y ∈ W := hys
  have eW : W ≤ f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) := by
    rw [Scheme.Hom.preimage_top]
    exact le_top
  let algA : Algebra R Γ(Y, W) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ W eW).hom.toAlgebra
  let algAs : Algebra Γ(Y, W) (Y.presheaf.stalk y) := Y.presheaf.algebra_section_stalk ⟨y, hyW⟩
  have hpin : CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ Y.presheaf.germ ⊤ y trivial := by
    exact Spec.map_injective
      (halg.symm.trans (SchemeTheory.NOSProofs.DifferentialBases.stalk_comp_formula f y))
  have : IsScalarTower R Γ(Y, W) (Y.presheaf.stalk y) := IsScalarTower.of_algebraMap_eq fun a => by
    change (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y))).hom a =
      (Y.presheaf.germ W y hyW).hom (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ W eW).hom a)
    rw [hpin, ← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE, Category.assoc,
      TopCat.Presheaf.germ_res]
    rfl
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension n R Γ(Y, W) := by
    have h₁ :=
      (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
        n).left
      _ r _ hf₁
    rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.map_appLE] at h₁
    have h₂ : (f.appLE ⊤ W eW).hom.IsStandardSmoothOfRelativeDimension n := h₁
    have h₃ := ((RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).cancel_left_isIso
      (Scheme.ΓSpecIso (.of R)).inv (f.appLE ⊤ W eW)).mpr h₂
    rw [← CommRingCat.hom_comp] at h₃
    exact h₃
  have := hstd
  have : Algebra.IsStandardSmooth R Γ(Y, W) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : Nontrivial Γ(Y, W) := (algebraMap Γ(Y, W) (Y.presheaf.stalk y)).domain_nontrivial
  have hrank : Module.rank Γ(Y, W) Ω[Γ(Y, W)⁄R] = n :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n
  have : Module.Finite Γ(Y, W) Ω[Γ(Y, W)⁄R] := Module.finite_of_rank_eq_nat hrank
  let bA : Module.Basis (Fin n) Γ(Y, W) Ω[Γ(Y, W)⁄R] :=
    Module.finBasisOfFinrankEq _ _ (Module.finrank_eq_of_rank_eq hrank)
  have := hWaff.isLocalization_stalk ⟨y, hyW⟩
  exact ⟨bA.ofIsLocalizedModule (Y.presheaf.stalk y)
    (hWaff.primeIdealOf ⟨y, hyW⟩).asIdeal.primeCompl
    (KaehlerDifferential.map R R Γ(Y, W) (Y.presheaf.stalk y))⟩

end AlgebraicGeometry.SmoothOfRelativeDimension

end

section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v

theorem AlgebraicGeometry.Scheme.Hom.exists_basis_kaehlerDifferential_map_of_isAffineOpen_le
    {B : Type u} [CommRing B] {X : Scheme.{u}} (gX : X ⟶ Spec (CommRingCat.of B))
    {W W' : X.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (hle : W' ≤ W) {ι : Type v} :
    let := gX.sectionsAlgebra W; let := gX.sectionsAlgebra W'
    let : Algebra Γ(X, W) Γ(X, W') := (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
    ∀ [IsScalarTower B Γ(X, W) Γ(X, W')] (b : Module.Basis ι Γ(X, W) (Ω[Γ(X, W)⁄B])),
      ∃ b' : Module.Basis ι Γ(X, W') (Ω[Γ(X, W')⁄B]),
        ∀ i, b' i = KaehlerDifferential.map B B Γ(X, W) Γ(X, W') (b i) := by
  intro algW algW' algWW' _inst b
  have hEt : RingHom.Etale (X.presheaf.map (homOfLE hle).op).hom := by
    have h := HasRingHomProperty.appLE (P := @Etale) (Q := @RingHom.Etale) (𝟙 X) inferInstance
      ⟨W, hW⟩ ⟨W', hW'⟩ (by simpa only [Scheme.Hom.id_preimage] using hle)
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at h
    exact h
  have : Algebra.FormallyEtale Γ(X, W) Γ(X, W') := hEt.formallyEtale
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale B Γ(X, W) Γ(X, W')
  refine ⟨(Algebra.TensorProduct.basis Γ(X, W') b).map e, fun i => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.SmoothOfRelativeDimension.nonempty_basis_kaehlerDifferential_stalk
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    (n : ℕ) [SmoothOfRelativeDimension n p] (y : Y) :
    let : Algebra k (Y.presheaf.stalk y) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ Y.presheaf.germ ⊤ y trivial).hom.toAlgebra
    Nonempty (Module.Basis (Fin n) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄k])) := by
  intro algk
  apply SmoothOfRelativeDimension.nonempty_basis_kaehlerDifferential_stalk_of_fromSpecStalk_comp_eq
    p n y
  exact SchemeTheory.NOSProofs.DifferentialBases.stalk_comp_formula p y

end

section

namespace SchemeTheory.NOSProofs.DifferentialBases

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace TensorProduct

private noncomputable local instance s5KaehlerPresheafModule {A : Type*} [CommRing A]
    {X : AlgebraicGeometry.Scheme} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) :
    Module (X.presheaf.obj (Opposite.op U)) (f.kaehlerPresheaf.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U

universe u

namespace LocalFrames

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

noncomputable abbrev pmap {W W' : X.Opens} (i : W' ≤ W)
    (w : (f.kaehlerPresheaf.obj (op W) : Type u)) :
    (f.kaehlerPresheaf.obj (op W') : Type u) :=
  (f.kaehlerPresheaf.map (homOfLE i).op).hom w

noncomputable abbrev res {W' W : X.Opens} (i : W' ≤ W) (s : (Γ(f.kaehler, W) : Type u)) :
    (Γ(f.kaehler, W') : Type u) :=
  f.kaehler.val.presheaf.map (homOfLE i).op s

lemma res_toSh {W' W : X.Opens} (i : W' ≤ W) (w : (f.kaehlerPresheaf.obj (op W) : Type u)) :
    res f i (f.kaehlerToSections W w) = f.kaehlerToSections W' (pmap f i w) := by
  have hnat := (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    f.kaehlerPresheaf)).naturality (homOfLE i).op
  exact (congrArg (fun φ => φ.hom w) hnat).symm

lemma algebraMap_sections_eq {U W : X.Opens} (h : W ≤ U) (a : A) :
    let := f.sectionsAlgebra U
    let := f.sectionsAlgebra W
    algebraMap A Γ(X, W) a = (X.presheaf.map (homOfLE h).op).hom (algebraMap A Γ(X, U) a) := by
  have := congrArg (fun φ => φ.hom a) (f.constToPresheaf.naturality (homOfLE h).op)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
    CommRingCat.hom_comp] at this
  exact this

theorem main (d : ℕ) [SmoothOfRelativeDimension d f] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ e : Fin d → Γ(f.kaehler, U),
      ∀ (W : X.Opens) (hW : W ≤ U), IsAffineOpen W →
        ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(f.kaehler, W),
          ∀ i, b i = f.kaehler.presheaf.map (homOfLE hW).op (e i) := by
  classical
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (f.appLE ⊤ V le_top).hom :=
    HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension d) f inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  obtain ⟨s, hs, hP⟩ := (RingHom.locally_iff_isLocalization
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso _).mp hloc
  have hcov : V ≤ ⨆ t : (↑s : Set Γ(X, V)), X.basicOpen (t : Γ(X, V)) :=
    hV.self_le_iSup_basicOpen_iff.mpr hs
  obtain ⟨⟨t, hts⟩, hxt⟩ : ∃ t : (↑s : Set Γ(X, V)), x ∈ X.basicOpen (t : Γ(X, V)) :=
    Opens.mem_iSup.mp (hcov hxV)
  have hU : IsAffineOpen (X.basicOpen t) := hV.basicOpen t
  have : IsLocalization.Away t Γ(X, X.basicOpen t) := hV.isLocalization_basicOpen t
  have hstd : RingHom.IsStandardSmoothOfRelativeDimension d
      ((algebraMap Γ(X, V) Γ(X, X.basicOpen t)).comp (f.appLE ⊤ V le_top).hom) :=
    hP t (Finset.mem_coe.mp hts) Γ(X, X.basicOpen t)
  let algU : Algebra A Γ(X, X.basicOpen t) := f.sectionsAlgebra (X.basicOpen t)
  have hstdU : Algebra.IsStandardSmoothOfRelativeDimension d A Γ(X, X.basicOpen t) := by
    have h1 : (algebraMap Γ(X, V) Γ(X, X.basicOpen t)).comp (f.appLE ⊤ V le_top).hom =
        (f.appLE ⊤ (X.basicOpen t) le_top).hom := by
      change (f.appLE ⊤ V le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom = _
      exact congrArg CommRingCat.Hom.hom
        (f.appLE_map (U := ⊤) (V := V) le_top (homOfLE (X.basicOpen_le t)).op)
    rw [h1] at hstd
    have h2 := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2
      (f.appLE ⊤ (X.basicOpen t) le_top).hom
      (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm hstd
    have h3 : (f.appLE ⊤ (X.basicOpen t) le_top).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm.toRingHom =
          (f.constToPresheaf.app (op (X.basicOpen t))).hom := by
      ext a; rfl
    rw [h3] at h2
    exact h2
  obtain ⟨b₀⟩ : Nonempty (Module.Basis (Fin d) Γ(X, X.basicOpen t) (Ω[Γ(X, X.basicOpen t)⁄A])) := by
    obtain ⟨ι, σ, _, _, P, hP⟩ := hstdU.out
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite σ
    have hcard : Fintype.card ((Set.range P.map)ᶜ : Set ι) = d := by
      rw [Fintype.card_compl_set, Set.card_range_of_injective P.map_inj, ← hP,
        Algebra.Presentation.dimension, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact ⟨P.basisKaehler.reindex (Fintype.equivFinOfCardEq hcard)⟩
  refine ⟨X.basicOpen t, hxt, fun i => f.kaehlerToSections (X.basicOpen t)
    (show (f.kaehlerPresheaf.obj (op (X.basicOpen t)) : Type u) from b₀ i), ?_⟩
  intro W hW hWaff
  let algW : Algebra A Γ(X, W) := f.sectionsAlgebra W
  let algUW : Algebra Γ(X, X.basicOpen t) Γ(X, W) := (X.presheaf.map (homOfLE hW).op).hom.toAlgebra
  have : IsScalarTower A Γ(X, X.basicOpen t) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun a => algebraMap_sections_eq f hW a
  have : Algebra.FormallyEtale Γ(X, X.basicOpen t) Γ(X, W) := by
    have hE : RingHom.Etale ((𝟙 X : X ⟶ X).appLE (X.basicOpen t) W hW).hom :=
      HasRingHomProperty.appLE (P := @Etale) (𝟙 X) inferInstance ⟨X.basicOpen t, hU⟩ ⟨W, hWaff⟩ hW
    have hE' : RingHom.Etale (X.presheaf.map (homOfLE hW).op).hom := hE
    exact hE'.formallyEtale
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A Γ(X, X.basicOpen t) Γ(X, W)
  let bW : Module.Basis (Fin d) Γ(X, W) (Ω[Γ(X, W)⁄A]) :=
    (Algebra.TensorProduct.basis Γ(X, W) b₀).map κ
  have hbW : ∀ i, bW i = pmap f hW
      (show (f.kaehlerPresheaf.obj (op (X.basicOpen t)) : Type u) from b₀ i) := by
    intro i
    change κ (Algebra.TensorProduct.basis Γ(X, W) b₀ i) = _
    rw [Algebra.TensorProduct.basis_apply]
    change KaehlerDifferential.mapBaseChange A Γ(X, X.basicOpen t) Γ(X, W) (1 ⊗ₜ b₀ i) = _
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]
    rfl
  have hbij := AlgebraicGeometry.Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hWaff
  let τ : (Ω[Γ(X, W)⁄A]) ≃ₗ[Γ(X, W)] (Γ(f.kaehler, W) : Type u) :=
    LinearEquiv.ofBijective (f.kaehlerToSectionsₗ W) hbij
  refine ⟨bW.map τ, fun i => ?_⟩
  rw [Module.Basis.map_apply, hbW]
  change f.kaehlerToSections W (pmap f hW _) = _
  rw [← res_toSh]
  rfl

end LocalFrames

end SchemeTheory.NOSProofs.DifferentialBases

namespace AlgebraicGeometry.Scheme.Hom

open SchemeTheory.NOSProofs.DifferentialBases CategoryTheory

universe u

theorem exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (d : ℕ) [SmoothOfRelativeDimension d f] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ e : Fin d → Γ(f.kaehler, U),
      ∀ (W : X.Opens) (hW : W ≤ U), IsAffineOpen W →
        ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(f.kaehler, W),
          ∀ i, b i = f.kaehler.presheaf.map (homOfLE hW).op (e i) :=
  LocalFrames.main f d x

end AlgebraicGeometry.Scheme.Hom
end

section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

theorem isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (d : ℕ) [SmoothOfRelativeDimension d f] :
    Scheme.Modules.IsLocallyFreeOfRank d f.kaehler ∧
      Scheme.Modules.IsLocallyFreeOfRank 1 (f.topDifferentials d) := by
  have h1 : Scheme.Modules.IsLocallyFreeOfRank d f.kaehler := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hxU, e, he⟩ :=
      Scheme.Hom.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension f d x
    exact ⟨U, hxU, Scheme.Modules.nonempty_pullback_iso_free_of_forall_exists_basis
      f.kaehler U e
        (Scheme.Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen f.kaehler e he)⟩
  refine ⟨h1, ?_⟩
  unfold AlgebraicGeometry.Scheme.Hom.topDifferentials
  exact (AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mpr
    (AlgebraicGeometry.Scheme.Modules.isInvertible_det_of_isLocallyFreeOfRank h1)

end AlgebraicGeometry.Scheme.Hom

end

end Src_DotTwoNeronPort176
