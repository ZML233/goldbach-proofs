import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.AlgebraicGeometry.EffectiveEpi
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Topology.Sober
import Conjectures.Erdos.MerelMaximalWeil.M003
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M051
import Conjectures.Erdos.MerelMaximalWeil.M053
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M059
import Conjectures.Erdos.MerelMaximalWeil.M071
import Conjectures.Erdos.MerelMaximalWeil.M077
import Conjectures.Erdos.MerelMaximalWeil.M081
import Conjectures.Erdos.MerelMaximalWeil.M088
import Conjectures.Erdos.MerelMaximalWeil.M091
import Conjectures.Erdos.MerelMaximalWeil.M092

section Src_DotTwoNeronPort145

section

namespace AbelianVarieties.NOSProofs.EtaleDescentAction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace Action

open AbelianVarieties.NOSProofs.EffectiveGroupDescent.DescentPoints
  (sMap sMap_base_eq_closedPoint_iff specGenericFibreInclusion_ne_closedPoint)
open scoped AbelianVarieties.NOSProofs.EffectiveGroupDescent.DescentPoints

section WeilExtension

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]

theorem pullbackMap_eq_genericFibreRestrict {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R)) (φ : Y ⟶ X) (hφ : φ ≫ f = g)
    (h₁ : g ≫ 𝟙 (Spec (CommRingCat.of R)) = φ ≫ f)
    (h₂ : specGenericFibreInclusion R K ≫ 𝟙 (Spec (CommRingCat.of R)) =
      𝟙 (Spec (CommRingCat.of K)) ≫ specGenericFibreInclusion R K) :
    pullback.map g (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) φ
        (𝟙 (Spec (CommRingCat.of K))) (𝟙 (Spec (CommRingCat.of R))) h₁ h₂ =
      (genericFibreRestrict R K f g ⟨φ, hφ⟩).1 :=
  (genericFibreRestrict_coe_eq_pullbackMap f g ⟨φ, hφ⟩ h₁ h₂).symm

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

theorem base_ne_closedPoint {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of K)) (p : S) :
    (s ≫ specGenericFibreInclusion R K).base p ≠ IsLocalRing.closedPoint R := by
  exact specGenericFibreInclusion_ne_closedPoint K (s p)

variable {B₁ B₂ Y : Scheme.{u}} {g₁ : B₁ ⟶ Spec (CommRingCat.of R)} {g₂ : B₂ ⟶ Spec (CommRingCat.of
    R)}

theorem exists_extension [Smooth g₁] [QuasiCompact g₁] [Smooth g₂] [IsSeparated g₂]
    (L₂ : RelativeGroupLaw R g₂)
    {y : Y ⟶ Spec (CommRingCat.of R)} (σ₁ : SchemeHomOver y g₁) (σ₂ : SchemeHomOver y g₂)
    [IsOpenImmersion σ₁.1]
    (hσ₁ : ∀ b : B₁, g₁.base b = IsLocalRing.closedPoint R →
      (∀ b' : B₁, b' ⤳ b → g₁.base b' = IsLocalRing.closedPoint R → b' = b) → b ∈ Set.range
        σ₁.1.base)
    (φK : SchemeHomOver (pullback.snd g₁ (specGenericFibreInclusion R K))
      (pullback.snd g₂ (specGenericFibreInclusion R K)))
    (hcompat : NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K g₁ y σ₁) φK =
      genericFibreRestrict R K g₂ y σ₂) :
    ∃ φ : SchemeHomOver g₁ g₂, genericFibreRestrict R K g₂ g₁ φ = φK := by
  let ι := specGenericFibreInclusion R K
  have hloc : ∀ η : B₁, g₁.base η = IsLocalRing.closedPoint R →
      (∀ b' : B₁, b' ⤳ η → g₁.base b' = IsLocalRing.closedPoint R → b' = η) →
      ∃ (U : B₁.Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ g₁) g₂),
        (genericFibreRestrict R K g₂ (U.ι ≫ g₁) g).1 =
          pullback.map (U.ι ≫ g₁) ι g₁ ι U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ φK.1 := by
    intro η hη hmax
    obtain ⟨y₀, hy₀⟩ := hσ₁ η hη hmax
    let U : B₁.Opens := σ₁.1.opensRange
    have hηU : η ∈ U := ⟨y₀, hy₀⟩
    let l : (U : Scheme.{u}) ⟶ Y := IsOpenImmersion.lift σ₁.1 U.ι (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
    have hl : l ≫ σ₁.1 = U.ι := IsOpenImmersion.lift_fac _ _ _
    have hly : l ≫ y = U.ι ≫ g₁ := by rw [← σ₁.2, ← Category.assoc, hl]
    let l' : SchemeHomOver (U.ι ≫ g₁) y := ⟨l, hly⟩
    have hU : (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ g₁) g₁) = NeronModelInfra.schemeHomOverComp l' σ₁
      :=
      Subtype.ext hl.symm
    refine ⟨U, hηU, NeronModelInfra.schemeHomOverComp l' σ₂, ?_⟩
    rw [genericFibreRestrict_schemeHomOverComp, ← hcompat, pullbackMap_eq_genericFibreRestrict K g₁
      _ U.ι rfl,
      hU, genericFibreRestrict_schemeHomOverComp]
    rfl
  obtain ⟨V, v, hVη, hVs, hvK⟩ :=
    NeronModelInfra.exists_opens_extension_of_forall_nhds_extension R K g₂ g₁ φK hloc
  obtain ⟨W, d, hd⟩ :=
    RelativeGroupLaw.exists_opens_diagonal_difference_extension R L₂ g₁ V hVη hVs v
  obtain ⟨Φ, hΦ⟩ :=
    RelativeGroupLaw.exists_extension_of_diagonal_difference_extension R L₂ g₁ V hVη
      hVs v W d hd
  have hgen : ∀ q : ↑(pullback g₁ ι), (pullback.fst g₁ ι).base q ∈ V := fun q =>
    hVη _ (by
      change (pullback.fst g₁ ι ≫ g₁).base q ≠ _
      rw [pullback.condition]; exact base_ne_closedPoint K _ q)
  let ℓ : pullback g₁ ι ⟶ ↑V :=
    IsOpenImmersion.lift V.ι (pullback.fst g₁ ι) (by
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hgen q)
  have hℓ : ℓ ≫ V.ι = pullback.fst g₁ ι := IsOpenImmersion.lift_fac _ _ _
  let κ : pullback g₁ ι ⟶ pullback (V.ι ≫ g₁) ι :=
    pullback.lift ℓ (pullback.snd g₁ ι) (by rw [← Category.assoc, hℓ, pullback.condition])
  have hκ1 : κ ≫ pullback.fst (V.ι ≫ g₁) ι = ℓ := pullback.lift_fst _ _ _
  have hκ2 : κ ≫ pullback.snd (V.ι ≫ g₁) ι = pullback.snd g₁ ι := pullback.lift_snd _ _ _
  have hκ : κ ≫ pullback.map (V.ι ≫ g₁) ι g₁ ι V.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.map, pullback.lift_fst, ← Category.assoc, hκ1, hℓ,
        Category.id_comp]
    · rw [Category.assoc, pullback.map, pullback.lift_snd, ← Category.assoc, hκ2, Category.id_comp,
        Category.comp_id]
  refine ⟨Φ, ?_⟩
  have h1 : κ ≫ (genericFibreRestrict R K g₂ (V.ι ≫ g₁) v).1 = (genericFibreRestrict R K g₂ g₁ Φ).1
    := by
    apply pullback.hom_ext
    · rw [Category.assoc, genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst,
        ← Category.assoc, hκ1, ← hΦ, ← Category.assoc, hℓ]
    · rw [Category.assoc, genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd, hκ2]
  apply Subtype.ext
  rw [← h1, hvK, ← Category.assoc, hκ, Category.id_comp]

end WeilExtension

section Base

variable (R : Type u) [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R']

scoped instance etale_sMap [Algebra.Etale R R'] : Etale (sMap R R') := by
  refine HasRingHomProperty.Spec_iff.mpr ?_
  change RingHom.Etale (algebraMap R R')
  rw [RingHom.etale_algebraMap]
  infer_instance

variable {R R'}

theorem ne_closedPoint_of_comp_eq [IsLocalRing R] [IsLocalRing R'] [Module.Finite R R']
    {T : Scheme.{u}} {τ t' : T ⟶ Spec (CommRingCat.of R')}
    (hτ : t' ≫ sMap R R' = τ ≫ sMap R R') (p : T) (h : τ.base p ≠ IsLocalRing.closedPoint R') :
    t'.base p ≠ IsLocalRing.closedPoint R' := by
  intro hc
  apply h
  rw [← sMap_base_eq_closedPoint_iff R R'] at hc ⊢
  rw [← Scheme.Hom.comp_apply, ← hτ, Scheme.Hom.comp_apply]
  exact hc

end Base

section Main

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R'] [Algebra R R']
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (X' : X.Opens)
  {B' : Scheme.{u}} {g' : B' ⟶ Spec (CommRingCat.of R')}
  (jY' : SchemeHomOver (pullback.snd (X'.ι ≫ f) (sMap R R')) g')

noncomputable def sigma1 :
    SchemeHomOver (pullback.snd (pullback.snd (X'.ι ≫ f) (sMap R R') ≫ sMap R R') (sMap R R'))
      (pullback.snd (g' ≫ sMap R R') (sMap R R')) :=
  ⟨pullback.map _ _ _ _ jY'.1 (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ← Category.assoc, jY'.2])
      (by rw [Category.comp_id, Category.id_comp]),
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)⟩

noncomputable def sigma2 :
    SchemeHomOver (pullback.snd (pullback.snd (X'.ι ≫ f) (sMap R R') ≫ sMap R R') (sMap R R')) g' :=
  ⟨(DescentAction.canonical (sMap R R') (X'.ι ≫ f)).act ≫ jY'.1, by
    rw [Category.assoc, jY'.2]
    exact (DescentAction.canonical (sMap R R') (X'.ι ≫ f)).act_comp⟩

theorem sigma1_fst : (sigma1 f X' jY').1 ≫ pullback.fst _ _ = pullback.fst _ _ ≫ jY'.1 :=
  pullback.lift_fst _ _ _

theorem sigma1_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    (sigma1 f X' jY').1 ≫ pullback.fst _ _ ≫ hassoc = pullback.fst _ _ ≫ jY'.1 ≫ hassoc := by
  have hreassoc : (sigma1 f X' jY').1 ≫ pullback.fst _ _ = pullback.fst _ _ ≫ jY'.1 := by first | exact sigma1_fst .. | (apply sigma1_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem sigma1_snd : (sigma1 f X' jY').1 ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem sigma1_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    (sigma1 f X' jY').1 ≫ pullback.snd _ _ ≫ hassoc = pullback.snd _ _ ≫ hassoc := by
  have hreassoc : (sigma1 f X' jY').1 ≫ pullback.snd _ _ = pullback.snd _ _ := by first | exact sigma1_snd .. | (apply sigma1_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem sigma2_coe : (sigma2 f X' jY').1 = DescentAction.flipMap (sMap R R') (X'.ι ≫ f) ≫ jY'.1 :=
    rfl

theorem isPullback_sigma1 :
    IsPullback (sigma1 f X' jY').1 (pullback.fst _ _) (pullback.fst (g' ≫ sMap R R') (sMap R R'))
      jY'.1 := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (g' ≫ sMap R R') (sMap R R')).flip
  convert (IsPullback.of_hasPullback (pullback.snd (X'.ι ≫ f) (sMap R R') ≫ sMap R R') (sMap R
    R')).flip
    using 1
  · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  · rw [← Category.assoc, jY'.2]

scoped instance isOpenImmersion_sigma1 [IsOpenImmersion jY'.1] : IsOpenImmersion (sigma1 f X' jY').1
    :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_sigma1 f X' jY').flip
    inferInstance

theorem mem_range_sigma1_iff (q : ↑(pullback (g' ≫ sMap R R') (sMap R R'))) :
    q ∈ Set.range (sigma1 f X' jY').1.base ↔
      (pullback.fst (g' ≫ sMap R R') (sMap R R')).base q ∈ Set.range jY'.1.base := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(pullback.fst (pullback.snd (X'.ι ≫ f) (sMap R R') ≫ sMap R R') (sMap R R')).base z, ?_⟩
    have e : ((sigma1 f X' jY').1 ≫ pullback.fst (g' ≫ sMap R R') (sMap R R')).base z =
        (pullback.fst (pullback.snd (X'.ι ≫ f) (sMap R R') ≫ sMap R R') (sMap R R') ≫ jY'.1).base z
          := by
      rw [sigma1_fst]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e
    exact e.symm
  · intro hq
    have hq' : q ∈ Set.range (pullback.fst (pullback.fst (g' ≫ sMap R R') (sMap R R')) jY'.1).base
      := by
      rw [Scheme.Pullback.range_fst]
      exact hq
    obtain ⟨z, hz⟩ := hq'
    refine ⟨(isPullback_sigma1 f X' jY').isoPullback.inv.base z, ?_⟩
    rw [← Scheme.Hom.comp_apply, (Iso.inv_comp_eq _).2 ((isPullback_sigma1 f X'
      jY').isoPullback_hom_fst).symm]
    exact hz

section Density

variable [IsLocalRing R] [IsLocalRing R'] [Module.Finite R R']

theorem mem_range_sigma1_of_ne
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (q : ↑(pullback (g' ≫ sMap R R') (sMap R R')))
    (hq : (pullback.snd (g' ≫ sMap R R') (sMap R R')).base q ≠ IsLocalRing.closedPoint R') :
    q ∈ Set.range (sigma1 f X' jY').1.base := by
  rw [mem_range_sigma1_iff]
  apply hjY'₁
  intro hc
  apply hq
  have e : (pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g' ≫ sMap R R').base q =
      (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R').base q := by
    rw [pullback.condition]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e
  rw [← sMap_base_eq_closedPoint_iff R R' (g'.base _)] at hc
  rw [← sMap_base_eq_closedPoint_iff R R' ((pullback.snd (g' ≫ sMap R R') (sMap R R')).base q), ← e]
  exact hc

theorem mem_range_sigma1_of_maximal [Flat (sMap R R')]
    (hjY'₂ : ∀ b : B', g'.base b = IsLocalRing.closedPoint R' →
      (∀ y : B', y ⤳ b → g'.base y = IsLocalRing.closedPoint R' → y = b) → b ∈ Set.range jY'.1.base)
    (b : ↑(pullback (g' ≫ sMap R R') (sMap R R')))
    (hb : (pullback.snd (g' ≫ sMap R R') (sMap R R')).base b = IsLocalRing.closedPoint R')
    (hmax : ∀ b' : ↑(pullback (g' ≫ sMap R R') (sMap R R')), b' ⤳ b →
      (pullback.snd (g' ≫ sMap R R') (sMap R R')).base b' = IsLocalRing.closedPoint R' → b' = b) :
    b ∈ Set.range (sigma1 f X' jY').1.base := by
  rw [mem_range_sigma1_iff]
  have hcl : ∀ q : ↑(pullback (g' ≫ sMap R R') (sMap R R')),
      g'.base ((pullback.fst (g' ≫ sMap R R') (sMap R R')).base q) = IsLocalRing.closedPoint R' ↔
        (pullback.snd (g' ≫ sMap R R') (sMap R R')).base q = IsLocalRing.closedPoint R' := by
    intro q
    have e : (pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g' ≫ sMap R R').base q =
        (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R').base q := by
      rw [pullback.condition]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e
    rw [← sMap_base_eq_closedPoint_iff R R' (g'.base _),
      ← sMap_base_eq_closedPoint_iff R R' ((pullback.snd (g' ≫ sMap R R') (sMap R R')).base q), e]
  apply hjY'₂ _ ((hcl b).2 hb)
  intro y hy hyc
  obtain ⟨b', hb'b, hb'y⟩ := Flat.generalizingMap (pullback.fst (g' ≫ sMap R R') (sMap R R')) hy
  have hb'c : (pullback.snd (g' ≫ sMap R R') (sMap R R')).base b' = IsLocalRing.closedPoint R' := by
    rw [← hcl b', hb'y]
    exact hyc
  have := hmax b' hb'b hb'c
  subst this
  exact hb'y.symm

end Density

noncomputable def actP (act : pullback (g' ≫ sMap R R') (sMap R R') ⟶ B')
    (hact : act ≫ g' = pullback.snd (g' ≫ sMap R R') (sMap R R'))
    {T : Scheme.{u}} (τ t' : T ⟶ Spec (CommRingCat.of R')) (hτ : t' ≫ sMap R R' = τ ≫ sMap R R')
    (x : SchemeHomOver t' g') : SchemeHomOver τ g' :=
  NeronModelInfra.schemeHomOverComp
    (RelativeGroupLaw.baseChangePointOfBase (sMap R R')
      (⟨x.1, by have hra20 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ x.2; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra20); rw [hra20, hτ]⟩ : SchemeHomOver (τ ≫ sMap R R') (g' ≫ sMap R R')))
    (⟨act, hact⟩ : SchemeHomOver (pullback.snd (g' ≫ sMap R R') (sMap R R')) g')

theorem actP_coe (act : pullback (g' ≫ sMap R R') (sMap R R') ⟶ B')
    (hact : act ≫ g' = pullback.snd (g' ≫ sMap R R') (sMap R R'))
    {T : Scheme.{u}} (τ t' : T ⟶ Spec (CommRingCat.of R')) (hτ : t' ≫ sMap R R' = τ ≫ sMap R R')
    (x : SchemeHomOver t' g') :
    (actP act hact τ t' hτ x).1 = pullback.lift x.1 τ (by have hra21 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ x.2; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra21); rw [hra21, hτ]) ≫ act :=
  rfl

theorem comp_actP (act : pullback (g' ≫ sMap R R') (sMap R R') ⟶ B')
    (hact : act ≫ g' = pullback.snd (g' ≫ sMap R R') (sMap R R'))
    {T T₁ : Scheme.{u}} (ψ : T₁ ⟶ T) (τ t' : T ⟶ Spec (CommRingCat.of R'))
    (hτ : t' ≫ sMap R R' = τ ≫ sMap R R') (τ₁ t'₁ : T₁ ⟶ Spec (CommRingCat.of R'))
    (hψτ : ψ ≫ τ = τ₁) (hψt : ψ ≫ t' = t'₁) (hτ₁ : t'₁ ≫ sMap R R' = τ₁ ≫ sMap R R')
    (x : SchemeHomOver t' g') :
    GoodReductionJacobian.schemeHomOverComp ψ hψτ (actP act hact τ t' hτ x) =
      actP act hact τ₁ t'₁ hτ₁ (GoodReductionJacobian.schemeHomOverComp ψ hψt x) := by
  apply Subtype.ext
  rw [GoodReductionJacobian.schemeHomOverComp_coe, actP_coe, actP_coe, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
      GoodReductionJacobian.schemeHomOverComp_coe]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hψτ]

noncomputable def xa {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (a : SchemeHomOver (t' ≫ sMap R R') (X'.ι ≫ f)) : SchemeHomOver t' g' :=
  NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (sMap R R') a) jY'

theorem xa_coe {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (a : SchemeHomOver (t' ≫ sMap R R') (X'.ι ≫ f)) :
    (xa f X' jY' t' a).1 = pullback.lift a.1 t' a.2 ≫ jY'.1 :=
  rfl

def rebase {Z : Scheme.{u}} {z : Z ⟶ Spec (CommRingCat.of R)} {T : Scheme.{u}}
    {τ t' : T ⟶ Spec (CommRingCat.of R')} (hτ : t' ≫ sMap R R' = τ ≫ sMap R R')
    (a : SchemeHomOver (t' ≫ sMap R R') z) : SchemeHomOver (τ ≫ sMap R R') z :=
  ⟨a.1, a.2.trans hτ⟩

theorem act_xa (act : pullback (g' ≫ sMap R R') (sMap R R') ⟶ B')
    (hact : act ≫ g' = pullback.snd (g' ≫ sMap R R') (sMap R R'))
    (hP1 : (sigma1 f X' jY').1 ≫ act = (sigma2 f X' jY').1)
    {T : Scheme.{u}} (τ t' : T ⟶ Spec (CommRingCat.of R')) (hτ : t' ≫ sMap R R' = τ ≫ sMap R R')
    (a : SchemeHomOver (t' ≫ sMap R R') (X'.ι ≫ f)) :
    actP act hact τ t' hτ (xa f X' jY' t' a) = xa f X' jY' τ (rebase hτ a) := by
  apply Subtype.ext
  let z : T ⟶ pullback (pullback.snd (X'.ι ≫ f) (sMap R R') ≫ sMap R R') (sMap R R') :=
    pullback.lift (pullback.lift a.1 t' a.2) τ (by rw [pullback.lift_snd_assoc, hτ])
  have h1 : z ≫ (sigma1 f X' jY').1 =
      pullback.lift (xa f X' jY' t' a).1 τ (by have hra22 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (xa f X' jY' t' a).2; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra22); rw [hra22, hτ]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, sigma1_fst, pullback.lift_fst_assoc, pullback.lift_fst, xa_coe]
    · rw [Category.assoc, sigma1_snd, pullback.lift_snd, pullback.lift_snd]
  have h2 : z ≫ (sigma2 f X' jY').1 = (xa f X' jY' τ (rebase hτ a)).1 := by
    rw [sigma2_coe, xa_coe, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, DescentAction.flipMap_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        pullback.lift_fst]
      rfl
    · rw [Category.assoc, DescentAction.flipMap_snd, pullback.lift_snd, pullback.lift_snd]
  rw [actP_coe, ← h1, Category.assoc, hP1, h2]

section Lift

variable [IsLocalRing R] [IsLocalRing R'] [Module.Finite R R'] [IsOpenImmersion jY'.1]

omit [IsLocalRing R] [Module.Finite R R'] in
theorem exists_eq_xa
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R')) (x : SchemeHomOver t' g')
    (hgen : ∀ p : T, t'.base p ≠ IsLocalRing.closedPoint R') :
    ∃ a : SchemeHomOver (t' ≫ sMap R R') (X'.ι ≫ f), x = xa f X' jY' t' a := by
  have hrange : Set.range x.1.base ⊆ Set.range jY'.1.base := by
    rintro _ ⟨p, rfl⟩
    apply hjY'₁
    rw [← Scheme.Hom.comp_apply, x.2]
    exact hgen p
  let ℓ := IsOpenImmersion.lift jY'.1 x.1 hrange
  have hℓ : ℓ ≫ jY'.1 = x.1 := IsOpenImmersion.lift_fac _ _ _
  have hℓ₂ : ℓ ≫ pullback.snd (X'.ι ≫ f) (sMap R R') = t' := by
    rw [← x.2, ← hℓ, Category.assoc, jY'.2]
  refine ⟨⟨ℓ ≫ pullback.fst (X'.ι ≫ f) (sMap R R'), by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hℓ₂]⟩, ?_⟩
  apply Subtype.ext
  rw [xa_coe, ← hℓ]
  congr 1
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
  · rw [pullback.lift_snd, hℓ₂]

end Lift

section Pair

variable (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
  (U : (pullback f f).Opens) (hUW : U ≤ W)

theorem exists_pair_prod [IsLocalRing R]
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧
      (pullback.snd f f).base q ∈ X' ∧ m.1.base ⟨q, hUW hq⟩ ∈ X')
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (hgen : ∀ p : T, t.base p ≠
      IsLocalRing.closedPoint R)
    (a b : SchemeHomOver t (X'.ι ≫ f)) :
    ∃ (w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f)) (c : SchemeHomOver t (X'.ι ≫ f)),
      a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f ∧ b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f ∧
      c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 := by
  have hαf : (a.1 ≫ X'.ι) ≫ f = t := by rw [Category.assoc]; exact a.2
  have hβf : (b.1 ≫ X'.ι) ≫ f = t := by rw [Category.assoc]; exact b.2
  let pair : T ⟶ pullback f f := pullback.lift (a.1 ≫ X'.ι) (b.1 ≫ X'.ι) (hαf.trans hβf.symm)
  have hpair : pair ≫ pullback.fst f f ≫ f = t := by rw [pullback.lift_fst_assoc, hαf]
  have hrange : Set.range pair.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply hU₁
    rw [← Scheme.Hom.comp_apply, hpair]
    exact hgen z
  let wl : T ⟶ U := IsOpenImmersion.lift U.ι pair hrange
  have hwl : wl ≫ U.ι = pair := IsOpenImmersion.lift_fac _ _ _
  let w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f) := ⟨wl, by have hra23 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwl; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra23); rw [hra23, hpair]⟩
  have ha : a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f := by
    change _ = wl ≫ _
    have hra24 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwl; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra24); rw [hra24, pullback.lift_fst]
  have hb : b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f := by
    change _ = wl ≫ _
    have hra25 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hwl; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra25); rw [hra25, pullback.lift_snd]
  let cm : T ⟶ X := w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1
  have hrangec : Set.range cm.base ⊆ Set.range X'.ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hq : (U.ι.base (wl.base z)) ∈ U := (show U from wl z).property
    have h3 := (hU₂ _ hq).2.2
    have hpt : ((pullback f f).homOfLE hUW).base (wl.base z) =
        ⟨U.ι.base (wl.base z), hUW hq⟩ :=
      Scheme.homOfLE_apply' hUW (show U from wl z).val (show U from wl z).property
    change m.1.base (((pullback f f).homOfLE hUW).base (wl.base z)) ∈ X'
    rw [hpt]
    exact h3
  let cl : T ⟶ X' := IsOpenImmersion.lift X'.ι cm hrangec
  have hcl : cl ≫ X'.ι = cm := IsOpenImmersion.lift_fac _ _ _
  have hwW : (w.1 ≫ (pullback f f).homOfLE hUW) ≫ W.ι ≫ pullback.fst f f ≫ f = t := by
    rw [Category.assoc, Scheme.homOfLE_ι_assoc]
    exact w.2
  let c : SchemeHomOver t (X'.ι ≫ f) := ⟨cl, by
    have hra26 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hcl; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra26); rw [hra26]
    change (w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1) ≫ f = t
    rw [Category.assoc, Category.assoc, m.2, ← Category.assoc]
    exact hwW⟩
  exact ⟨w, c, ha, hb, hcl⟩

end Pair

section DVR

variable [IsDomain R] [IsDiscreteValuationRing R] [IsDomain R'] [IsDiscreteValuationRing R']
  [Module.Finite R R'] [Algebra.Etale R R']
  (K' : Type u) [Field K'] [Algebra R' K'] [IsFractionRing R' K']
  [Smooth f] [Smooth g'] [IsSeparated g'] [QuasiCompact g'] [IsOpenImmersion jY'.1]
  (LB' : RelativeGroupLaw R' g')

omit [Algebra.Etale R R'] [Smooth f] [Smooth g'] [IsSeparated g']
  [QuasiCompact g'] [IsOpenImmersion jY'.1] in
theorem fst_mem_range_sigma1
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (p : ↑(pullback (pullback.snd (g' ≫ sMap R R') (sMap R R')) (specGenericFibreInclusion R' K')))
      :
    (pullback.fst (pullback.snd (g' ≫ sMap R R') (sMap R R')) (specGenericFibreInclusion R'
      K')).base p ∈
      Set.range (sigma1 f X' jY').1.base :=
  mem_range_sigma1_of_ne f X' jY' hjY'₁ _ (by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact specGenericFibreInclusion_ne_closedPoint (R := R') K' _)

omit [Algebra.Etale R R'] [Smooth f] [Smooth g'] [IsSeparated g'] [QuasiCompact g'] in
theorem exists_phiK
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base) :
    ∃ φK : SchemeHomOver (pullback.snd (pullback.snd (g' ≫ sMap R R') (sMap R R'))
      (specGenericFibreInclusion R' K'))
        (pullback.snd g' (specGenericFibreInclusion R' K')),
      NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R' K' (pullback.snd (g' ≫ sMap R R') (sMap R R')) _ (sigma1 f X'
            jY')) φK =
        genericFibreRestrict R' K' g' _ (sigma2 f X' jY') := by
  let ℓ : pullback (pullback.snd (g' ≫ sMap R R') (sMap R R')) (specGenericFibreInclusion R' K') ⟶
      pullback (pullback.snd (X'.ι ≫ f) (sMap R R') ≫ sMap R R') (sMap R R') :=
    IsOpenImmersion.lift (sigma1 f X' jY').1
      (pullback.fst (pullback.snd (g' ≫ sMap R R') (sMap R R')) (specGenericFibreInclusion R' K'))
        (by
      rintro _ ⟨p, rfl⟩
      exact fst_mem_range_sigma1 f X' jY' K' hjY'₁ p)
  have hℓ : ℓ ≫ (sigma1 f X' jY').1 =
      pullback.fst (pullback.snd (g' ≫ sMap R R') (sMap R R')) (specGenericFibreInclusion R' K') :=
    IsOpenImmersion.lift_fac _ _ _
  have hcond : (ℓ ≫ (sigma2 f X' jY').1) ≫ g' =
      pullback.snd (pullback.snd (g' ≫ sMap R R') (sMap R R')) (specGenericFibreInclusion R' K') ≫
        specGenericFibreInclusion R' K' := by
    calc (ℓ ≫ (sigma2 f X' jY').1) ≫ g'
        = ℓ ≫ (sigma1 f X' jY').1 ≫ pullback.snd (g' ≫ sMap R R') (sMap R R') := by
          rw [Category.assoc, (sigma2 f X' jY').2, (sigma1 f X' jY').2]
      _ = pullback.fst (pullback.snd (g' ≫ sMap R R') (sMap R R')) (specGenericFibreInclusion R' K')
        ≫
            pullback.snd (g' ≫ sMap R R') (sMap R R') := by rw [← Category.assoc, hℓ]
      _ = _ := pullback.condition
  refine ⟨⟨pullback.lift (ℓ ≫ (sigma2 f X' jY').1) (pullback.snd _ _) hcond, pullback.lift_snd _ _
    _⟩, ?_⟩
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [NeronModelInfra.schemeHomOverComp_coe, Category.assoc, pullback.lift_fst,
      genericFibreRestrict_coe_comp_fst, ← Category.assoc]
    congr 1
    rw [← cancel_mono (sigma1 f X' jY').1, Category.assoc, hℓ, genericFibreRestrict_coe_comp_fst]
  · rw [NeronModelInfra.schemeHomOverComp_coe, Category.assoc, pullback.lift_snd,
      genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]

include K' LB' in
theorem exists_act
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (hjY'₂ : ∀ b : B', g'.base b = IsLocalRing.closedPoint R' →
      (∀ y : B', y ⤳ b → g'.base y = IsLocalRing.closedPoint R' → y = b) → b ∈ Set.range jY'.1.base)
        :
    ∃ Φ : SchemeHomOver (pullback.snd (g' ≫ sMap R R') (sMap R R')) g',
      (sigma1 f X' jY').1 ≫ Φ.1 = (sigma2 f X' jY').1 := by
  obtain ⟨φK, hcompat⟩ := exists_phiK f X' jY' K' hjY'₁
  obtain ⟨Φ, hΦ⟩ := exists_extension K' LB' (sigma1 f X' jY') (sigma2 f X' jY')
    (fun b hb hmax => mem_range_sigma1_of_maximal f X' jY' hjY'₂ b hb hmax) φK hcompat
  refine ⟨Φ, ?_⟩
  have h : NeronModelInfra.schemeHomOverComp (sigma1 f X' jY') Φ = sigma2 f X' jY' := by
    apply NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R' K' g'
      (pullback.snd (pullback.snd (X'.ι ≫ f) (sMap R R') ≫ sMap R R') (sMap R R'))
    rw [genericFibreRestrict_schemeHomOverComp, hΦ, hcompat]
  exact congrArg Subtype.val h

include K' in
omit [Algebra.Etale R R'] [Smooth f] [QuasiCompact g'] in
omit [IsDomain R] [IsDiscreteValuationRing R] [Module.Finite R R'] in
theorem unit_act
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (act : pullback (g' ≫ sMap R R') (sMap R R') ⟶ B')
    (hact : act ≫ g' = pullback.snd (g' ≫ sMap R R') (sMap R R'))
    (hP1 : (sigma1 f X' jY').1 ≫ act = (sigma2 f X' jY').1) :
    DescentAction.unitMap (sMap R R') g' ≫ act = 𝟙 B' := by
  let U₁ : SchemeHomOver g' g' :=
    ⟨DescentAction.unitMap (sMap R R') g' ≫ act, by rw [Category.assoc, hact,
      DescentAction.unitMap_snd]⟩
  suffices h : U₁ = schemeHomOverId g' from congrArg Subtype.val h
  apply NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R' K' g' g'
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst, schemeHomOverId_coe,
      Category.comp_id]
    let u := pullback.fst g' (specGenericFibreInclusion R' K')
    have hgen : ∀ p, (u ≫ g').base p ≠ IsLocalRing.closedPoint R' := fun p => by
      rw [pullback.condition, Scheme.Hom.comp_apply]
      exact specGenericFibreInclusion_ne_closedPoint (R := R') K' _
    obtain ⟨a, ha⟩ := exists_eq_xa f X' jY' hjY'₁ (u ≫ g') ⟨u, rfl⟩ hgen
    have hav : u = (xa f X' jY' (u ≫ g') a).1 := congrArg Subtype.val ha
    have key : actP act hact (u ≫ g') (u ≫ g') rfl ⟨u, rfl⟩ = xa f X' jY' (u ≫ g') (rebase rfl a)
      := by
      rw [ha]; exact act_xa f X' jY' act hact hP1 _ _ rfl a
    have hk : pullback.lift u (u ≫ g') (Category.assoc _ _ _).symm ≫ act = (xa f X' jY' (u ≫ g')
      a).1 :=
      congrArg Subtype.val key
    have hu : u ≫ DescentAction.unitMap (sMap R R') g' = pullback.lift u (u ≫ g') (Category.assoc _
      _ _).symm := by
      apply pullback.hom_ext
      · rw [Category.assoc, DescentAction.unitMap_fst, Category.comp_id, pullback.lift_fst]
      · rw [Category.assoc, DescentAction.unitMap_snd, pullback.lift_snd]
    change u ≫ DescentAction.unitMap (sMap R R') g' ≫ act = u
    rw [← Category.assoc, hu, hk]
    exact hav.symm
  · rw [genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]

omit [Algebra.Etale R R'] [Smooth f] [Smooth g'] [IsSeparated g'] [QuasiCompact g'] in
theorem comp_actMap_act
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (act : pullback (g' ≫ sMap R R') (sMap R R') ⟶ B')
    (hact : act ≫ g' = pullback.snd (g' ≫ sMap R R') (sMap R R'))
    (hP1 : (sigma1 f X' jY').1 ≫ act = (sigma2 f X' jY').1)
    {T : Scheme.{u}}
    (u : T ⟶ pullback (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R') (sMap R R'))
    (hu : ∀ p : T, (u ≫ pullback.snd (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R') (sMap R
      R')).base p ≠
      IsLocalRing.closedPoint R') :
    u ≫ DescentAction.actMap act hact ≫ act = u ≫ DescentAction.proj₁₃ (sMap R R') g' ≫ act := by
  have hστ : (u ≫ pullback.fst _ _ ≫ pullback.snd (g' ≫ sMap R R') (sMap R R')) ≫ sMap R R' =
      (u ≫ pullback.snd (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R') (sMap R R')) ≫ sMap
        R R' := by
    simp only [Category.assoc]
    rw [pullback.condition]
  have htσ : (u ≫ pullback.fst _ _ ≫ pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g') ≫ sMap R R' =
      (u ≫ pullback.fst _ _ ≫ pullback.snd (g' ≫ sMap R R') (sMap R R')) ≫ sMap R R' := by
    simp only [Category.assoc]
    rw [pullback.condition]
  have hσg : ∀ p, (u ≫ pullback.fst _ _ ≫ pullback.snd (g' ≫ sMap R R') (sMap R R')).base p ≠
      IsLocalRing.closedPoint R' := fun p => ne_closedPoint_of_comp_eq hστ p (hu p)
  have htg : ∀ p, (u ≫ pullback.fst _ _ ≫ pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g').base p ≠
      IsLocalRing.closedPoint R' := fun p => ne_closedPoint_of_comp_eq htσ p (hσg p)
  let x₀ : SchemeHomOver (u ≫ pullback.fst _ _ ≫ pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g') g'
    :=
    ⟨u ≫ pullback.fst _ _ ≫ pullback.fst (g' ≫ sMap R R') (sMap R R'), by simp only
      [Category.assoc]⟩
  obtain ⟨a, ha⟩ := exists_eq_xa f X' jY' hjY'₁ _ x₀ htg
  have eA : ∀ h, pullback.lift x₀.1 (u ≫ pullback.fst _ _ ≫ pullback.snd (g' ≫ sMap R R') (sMap R
    R')) h =
      u ≫ pullback.fst _ _ := fun h => by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
    · rw [pullback.lift_snd, Category.assoc]
  have hA : (actP act hact _ _ htσ x₀).1 = u ≫ pullback.fst _ _ ≫ act := by
    rw [actP_coe, eA, Category.assoc]
  have eB : ∀ h, pullback.lift (actP act hact _ _ htσ x₀).1
      (u ≫ pullback.snd (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R') (sMap R R')) h =
      u ≫ DescentAction.actMap act hact := fun h => by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hA, Category.assoc, DescentAction.actMap_fst]
    · rw [pullback.lift_snd, Category.assoc, DescentAction.actMap_snd]
  have hB : (actP act hact _ _ hστ (actP act hact _ _ htσ x₀)).1 = u ≫ DescentAction.actMap act hact
    ≫ act := by
    rw [actP_coe, eB, Category.assoc]
  have eC : ∀ h, pullback.lift x₀.1
      (u ≫ pullback.snd (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R') (sMap R R')) h =
      u ≫ DescentAction.proj₁₃ (sMap R R') g' := fun h => by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, DescentAction.proj₁₃_fst]
    · rw [pullback.lift_snd, Category.assoc, DescentAction.proj₁₃_snd]
  have hC : (actP act hact _ _ (htσ.trans hστ) x₀).1 = u ≫ DescentAction.proj₁₃ (sMap R R') g' ≫ act
    := by
    rw [actP_coe, eC, Category.assoc]
  have hD : actP act hact _ _ hστ (actP act hact _ _ htσ x₀) = actP act hact _ _ (htσ.trans hστ) x₀
    := by
    rw [ha, act_xa f X' jY' act hact hP1, act_xa f X' jY' act hact hP1, act_xa f X' jY' act hact
      hP1]
    rfl
  rw [← hB, ← hC, hD]

include K' in
omit [Smooth f] [QuasiCompact g'] in
theorem trans_act
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (act : pullback (g' ≫ sMap R R') (sMap R R') ⟶ B')
    (hact : act ≫ g' = pullback.snd (g' ≫ sMap R R') (sMap R R'))
    (hP1 : (sigma1 f X' jY').1 ≫ act = (sigma2 f X' jY').1) :
    DescentAction.actMap act hact ≫ act = DescentAction.proj₁₃ (sMap R R') g' ≫ act := by
  let T₁ : SchemeHomOver (pullback.snd (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R') (sMap
    R R')) g' :=
    ⟨DescentAction.actMap act hact ≫ act, by rw [Category.assoc, hact, DescentAction.actMap_snd]⟩
  let T₂ : SchemeHomOver (pullback.snd (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R') (sMap
    R R')) g' :=
    ⟨DescentAction.proj₁₃ (sMap R R') g' ≫ act, by rw [Category.assoc, hact,
      DescentAction.proj₁₃_snd]⟩
  suffices h : T₁ = T₂ from congrArg Subtype.val h
  apply NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R' K' g'
    (pullback.snd (pullback.snd (g' ≫ sMap R R') (sMap R R') ≫ sMap R R') (sMap R R'))
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst]
    change pullback.fst _ _ ≫ (DescentAction.actMap act hact ≫ act) =
      pullback.fst _ _ ≫ (DescentAction.proj₁₃ (sMap R R') g' ≫ act)
    apply comp_actMap_act f X' jY' hjY'₁ act hact hP1
    intro p
    rw [pullback.condition, Scheme.Hom.comp_apply]
    exact specGenericFibreInclusion_ne_closedPoint (R := R') K' _
  · rw [genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]

section Mul

variable (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
  (U : (pullback f f).Opens) (hUW : U ≤ W)

omit [Algebra.Etale R R'] [Smooth f] [Smooth g'] [IsSeparated g'] [QuasiCompact g'] in
theorem mul_actP_of_generic
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧
      (pullback.snd f f).base q ∈ X' ∧ m.1.base ⟨q, hUW hq⟩ ∈ X')
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (hres' : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ sMap R R') (U.ι ≫ pullback.fst f f ≫ f))
        (a b c : SchemeHomOver (t' ≫ sMap R R') (X'.ι ≫ f)),
      a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
      c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
      NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (sMap R R') c) jY' =
        LB'.mul t' (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (sMap
          R R') a) jY')
          (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (sMap R R') b)
            jY'))
    (act : pullback (g' ≫ sMap R R') (sMap R R') ⟶ B')
    (hact : act ≫ g' = pullback.snd (g' ≫ sMap R R') (sMap R R'))
    (hP1 : (sigma1 f X' jY').1 ≫ act = (sigma2 f X' jY').1)
    {T : Scheme.{u}} (τ t' : T ⟶ Spec (CommRingCat.of R')) (hτ : t' ≫ sMap R R' = τ ≫ sMap R R')
    (x y : SchemeHomOver t' g') (hgen : ∀ p : T, τ.base p ≠ IsLocalRing.closedPoint R') :
    actP act hact τ t' hτ (LB'.mul t' x y) = LB'.mul τ (actP act hact τ t' hτ x) (actP act hact τ t'
      hτ y) := by
  have hgen' : ∀ p : T, t'.base p ≠ IsLocalRing.closedPoint R' := fun p => ne_closedPoint_of_comp_eq
    hτ p (hgen p)
  have hgenR : ∀ p : T, (t' ≫ sMap R R').base p ≠ IsLocalRing.closedPoint R := fun p hp =>
    hgen' p ((sMap_base_eq_closedPoint_iff R R' _).1 (by rw [← Scheme.Hom.comp_apply]; exact hp))
  obtain ⟨a, rfl⟩ := exists_eq_xa f X' jY' hjY'₁ t' x hgen'
  obtain ⟨b, rfl⟩ := exists_eq_xa f X' jY' hjY'₁ t' y hgen'
  obtain ⟨w, c, ha, hb, hc⟩ := exists_pair_prod f X' W m U hUW hU₁ hU₂ (t' ≫ sMap R R') hgenR a b
  have H1 : xa f X' jY' t' c = LB'.mul t' (xa f X' jY' t' a) (xa f X' jY' t' b) := hres' t' w a b c
    ha hb hc
  have H2 : xa f X' jY' τ (rebase hτ c) = LB'.mul τ (xa f X' jY' τ (rebase hτ a)) (xa f X' jY' τ
    (rebase hτ b)) :=
    hres' τ (rebase hτ w) (rebase hτ a) (rebase hτ b) (rebase hτ c) ha hb hc
  rw [← H1, act_xa f X' jY' act hact hP1, act_xa f X' jY' act hact hP1, act_xa f X' jY' act hact
    hP1]
  exact H2

include K' in
omit [Smooth f] [QuasiCompact g'] in
theorem mul_actP
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧
      (pullback.snd f f).base q ∈ X' ∧ m.1.base ⟨q, hUW hq⟩ ∈ X')
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (hres' : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ sMap R R') (U.ι ≫ pullback.fst f f ≫ f))
        (a b c : SchemeHomOver (t' ≫ sMap R R') (X'.ι ≫ f)),
      a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
      c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
      NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (sMap R R') c) jY' =
        LB'.mul t' (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (sMap
          R R') a) jY')
          (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (sMap R R') b)
            jY'))
    (act : pullback (g' ≫ sMap R R') (sMap R R') ⟶ B')
    (hact : act ≫ g' = pullback.snd (g' ≫ sMap R R') (sMap R R'))
    (hP1 : (sigma1 f X' jY').1 ≫ act = (sigma2 f X' jY').1)
    {T : Scheme.{u}} (τ t' : T ⟶ Spec (CommRingCat.of R')) (hτ : t' ≫ sMap R R' = τ ≫ sMap R R')
    (x y : SchemeHomOver t' g') :
    actP act hact τ t' hτ (LB'.mul t' x y) = LB'.mul τ (actP act hact τ t' hτ x) (actP act hact τ t'
      hτ y) := by
  let qP := pullback.fst (pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g') g'
  let τ₀ : pullback (pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g') g' ⟶ Spec (CommRingCat.of R')
    :=
    qP ≫ pullback.snd (g' ≫ sMap R R') (sMap R R')
  let t₀ : pullback (pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g') g' ⟶ Spec (CommRingCat.of R')
    :=
    qP ≫ pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g'
  have hτ₀ : t₀ ≫ sMap R R' = τ₀ ≫ sMap R R' := by
    simp only [t₀, τ₀, Category.assoc]
    rw [pullback.condition]
  let x₀ : SchemeHomOver t₀ g' := ⟨qP ≫ pullback.fst (g' ≫ sMap R R') (sMap R R'), Category.assoc _
    _ _⟩
  let y₀ : SchemeHomOver t₀ g' :=
    ⟨pullback.snd (pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g') g', pullback.condition.symm⟩
  have : Flat τ₀ := inferInstanceAs
    (Flat (pullback.fst (pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g') g' ≫
      pullback.snd (g' ≫ sMap R R') (sMap R R')))
  have huniv : actP act hact τ₀ t₀ hτ₀ (LB'.mul t₀ x₀ y₀) =
      LB'.mul τ₀ (actP act hact τ₀ t₀ hτ₀ x₀) (actP act hact τ₀ t₀ hτ₀ y₀) := by
    apply NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R' K' g' τ₀
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst]
      have hg : ∀ p, (pullback.fst τ₀ (specGenericFibreInclusion R' K') ≫ τ₀).base p ≠
          IsLocalRing.closedPoint R' := fun p => by
        rw [pullback.condition, Scheme.Hom.comp_apply]
        exact specGenericFibreInclusion_ne_closedPoint (R := R') K' _
      have key := mul_actP_of_generic f X' jY' LB' W m U hUW hU₁ hU₂ hjY'₁ hres' act hact hP1
        (pullback.fst τ₀ (specGenericFibreInclusion R' K') ≫ τ₀)
        (pullback.fst τ₀ (specGenericFibreInclusion R' K') ≫ t₀)
        (by simp only [Category.assoc, hτ₀])
        (GoodReductionJacobian.schemeHomOverComp (pullback.fst τ₀ (specGenericFibreInclusion R' K'))
          rfl x₀)
        (GoodReductionJacobian.schemeHomOverComp (pullback.fst τ₀ (specGenericFibreInclusion R' K'))
          rfl y₀) hg
      rw [← LB'.mul_natural,
        ← comp_actP act hact (pullback.fst τ₀ (specGenericFibreInclusion R' K')) τ₀ t₀ hτ₀ _ _ rfl
          rfl,
        ← comp_actP act hact (pullback.fst τ₀ (specGenericFibreInclusion R' K')) τ₀ t₀ hτ₀ _ _ rfl
          rfl,
        ← comp_actP act hact (pullback.fst τ₀ (specGenericFibreInclusion R' K')) τ₀ t₀ hτ₀ _ _ rfl
          rfl,
        ← LB'.mul_natural] at key
      exact congrArg Subtype.val key
    · rw [genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]
  let qx : T ⟶ pullback (g' ≫ sMap R R') (sMap R R') := pullback.lift x.1 τ (by have hra27 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ x.2; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra27); rw [hra27,
    hτ])
  have hqx : qx ≫ pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g' = y.1 ≫ g' := by
    simp only [qx]
    rw [pullback.lift_fst_assoc, x.2, y.2]
  let q : T ⟶ pullback (pullback.fst (g' ≫ sMap R R') (sMap R R') ≫ g') g' := pullback.lift qx y.1
    hqx
  have hqτ : q ≫ τ₀ = τ := by
    simp only [τ₀, qP, q, qx]
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
  have hqt : q ≫ t₀ = t' := by
    simp only [t₀, qP, q, qx]
    rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, x.2]
  have hx : GoodReductionJacobian.schemeHomOverComp q hqt x₀ = x := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe]
    simp only [x₀, q, qP, qx]
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
  have hy : GoodReductionJacobian.schemeHomOverComp q hqt y₀ = y := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe]
    simp only [y₀, q]
    rw [pullback.lift_snd]
  have h1 := congrArg (GoodReductionJacobian.schemeHomOverComp q hqτ) huniv
  rw [comp_actP act hact q τ₀ t₀ hτ₀ τ t' hqτ hqt hτ, LB'.mul_natural, LB'.mul_natural,
    comp_actP act hact q τ₀ t₀ hτ₀ τ t' hqτ hqt hτ, comp_actP act hact q τ₀ t₀ hτ₀ τ t' hqτ hqt hτ,
      hx, hy] at h1
  exact h1

end Mul

end DVR

end Main

end Action

end AbelianVarieties.NOSProofs.EtaleDescentAction

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open AbelianVarieties.NOSProofs.EtaleDescentAction

universe u

theorem exists_descentAction_of_etale_groupLaw
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f
      f).base q ∈ X' ∧
      m.1.base ⟨q, hUW hq⟩ ∈ X')
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [Module.Finite R R'] [Algebra.Etale R R'] [Module.FaithfullyFlat R R']
    {B' : Scheme.{u}} (g' : B' ⟶ Spec (CommRingCat.of R')) (LB' : RelativeGroupLaw R' g')
    [Smooth g'] [IsSeparated g'] [LocallyOfFiniteType g'] [QuasiCompact g']
    (jY' : SchemeHomOver (pullback.snd (X'.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
      g') [IsOpenImmersion jY'.1]
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (hjY'₂ : ∀ b : B', g'.base b = IsLocalRing.closedPoint R' →
      (∀ y : B', y ⤳ b → g'.base y = IsLocalRing.closedPoint R' → y = b) → b ∈ Set.range jY'.1.base)
    (hres' : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
          pullback.fst f f ≫ f))
        (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (X'.ι ≫ f)),
      a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
      c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
      NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map
        (CommRingCat.ofHom (algebraMap R R'))) c) jY' =
        LB'.mul t' (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase
          (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a) jY')
          (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) b) jY')) :
    ∃ A : DescentAction (Spec.map (CommRingCat.ofHom (algebraMap R R'))) g',
      pullback.map (pullback.snd (X'.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R R')))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))
          (g' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map (CommRingCat.ofHom
            (algebraMap R R')))
          jY'.1 (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ← Category.assoc, jY'.2])
          (by rw [Category.comp_id, Category.id_comp]) ≫ A.act =
        (DescentAction.canonical (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (X'.ι ≫ f)).act ≫
          jY'.1 ∧
      (∀ {T : Scheme.{u}} (τ t' : T ⟶ Spec (CommRingCat.of R'))
          (hτ : t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) = τ ≫ Spec.map
            (CommRingCat.ofHom (algebraMap R R')))
          (x y : SchemeHomOver t' g'),
        NeronModelInfra.schemeHomOverComp
            (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R')))
              (⟨(LB'.mul t' x y).1, by have hra28 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (LB'.mul t' x y).2; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra28); rw [hra28, hτ]⟩ :
                SchemeHomOver (τ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
                  (g' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))))
            (⟨A.act, A.act_comp⟩ : SchemeHomOver
              (pullback.snd (g' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
                (Spec.map (CommRingCat.ofHom (algebraMap R R')))) g') =
          LB'.mul τ
            (NeronModelInfra.schemeHomOverComp
              (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R
                R')))
                (⟨x.1, by have hra29 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ x.2; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra29); rw [hra29, hτ]⟩ :
                  SchemeHomOver (τ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
                    (g' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))))
              (⟨A.act, A.act_comp⟩ : SchemeHomOver
                (pullback.snd (g' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
                  (Spec.map (CommRingCat.ofHom (algebraMap R R')))) g'))
            (NeronModelInfra.schemeHomOverComp
              (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R
                R')))
                (⟨y.1, by have hra30 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ y.2; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra30); rw [hra30, hτ]⟩ :
                  SchemeHomOver (τ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
                    (g' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))))
              (⟨A.act, A.act_comp⟩ : SchemeHomOver
                (pullback.snd (g' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
                  (Spec.map (CommRingCat.ofHom (algebraMap R R')))) g'))) := by
  obtain ⟨Φ, hP1⟩ := Action.exists_act f X' jY' (FractionRing R') LB' hjY'₁ hjY'₂
  refine ⟨⟨Φ.1, Φ.2, Action.unit_act f X' jY' (FractionRing R') hjY'₁ Φ.1 Φ.2 hP1,
    Action.trans_act f X' jY' (FractionRing R') hjY'₁ Φ.1 Φ.2 hP1⟩, hP1, ?_⟩
  intro T τ t' hτ x y
  exact Action.mul_actP f X' jY' (FractionRing R') LB' W m U hUW hU₁ hU₂ hjY'₁ hres' Φ.1 Φ.2 hP1 τ
    t' hτ x y

end NeronModelInfra
end

section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem exists_groupLaw_of_etale_groupLaw
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (_hXk : ∃ x : X, f.base x = IsLocalRing.closedPoint R)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (_hW₁ : ∀ p : ↑(pullback f f),
      (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W)
    (_hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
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
    (_hΦ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)))
    (_hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
        ((Category.assoc _ _ _).trans m.2.symm)).base)
    (_hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (_hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (_hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f
      f).base q ∈ X' ∧
      m.1.base ⟨q, hUW hq⟩ ∈ X')
    (_hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U}))
              ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈
              U})))
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [Module.Finite R R'] [Algebra.Etale R R'] [Module.FaithfullyFlat R R']
    {B' : Scheme.{u}} (g' : B' ⟶ Spec (CommRingCat.of R')) (LB' : RelativeGroupLaw R' g')
    [Smooth g'] [IsSeparated g'] [LocallyOfFiniteType g'] [QuasiCompact g']
    (jY' : SchemeHomOver (pullback.snd (X'.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
      g') [IsOpenImmersion jY'.1]
    (hjY'₁ : ∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base)
    (hjY'₂ : ∀ b : B', g'.base b = IsLocalRing.closedPoint R' →
      (∀ y : B', y ⤳ b → g'.base y = IsLocalRing.closedPoint R' → y = b) → b ∈ Set.range jY'.1.base)
    (hres' : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
        (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
          pullback.fst f f ≫ f))
        (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (X'.ι ≫ f)),
      a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
      c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
      NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map
        (CommRingCat.ofHom (algebraMap R R'))) c) jY' =
        LB'.mul t' (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase
          (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a) jY')
          (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) b) jY')) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (jY : SchemeHomOver (X'.ι ≫ f) g) (e' : SchemeHomOver (pullback.snd g
        (specGenericFibreInclusion R K)) gK),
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
        NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩) e ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
          (w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f)) (a b c : SchemeHomOver t (X'.ι ≫ f)),
        a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
        c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
        NeronModelInfra.schemeHomOverComp c jY =
          LB.mul t (NeronModelInfra.schemeHomOverComp a jY) (NeronModelInfra.schemeHomOverComp b
            jY)) := by
  obtain ⟨A, hA₁, hA₂⟩ :=
    exists_descentAction_of_etale_groupLaw
      f W m X' U hUW hU₁ hU₂ R' g' LB' jY' hjY'₁ hjY'₂ hres'
  have : HenselianLocalRing R' := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := R)
  have haff : ∀ S : Finset ↥B', ∃ V : B'.Opens, IsAffineOpen V ∧ ∀ x ∈ S, x ∈ V := fun S =>
    RelativeGroupLaw.exists_isAffineOpen_forall_mem_of_smooth_of_henselianLocalRing LB' S
  have hA : A.Effective := AlgebraicGeometry.DescentAction.effective_of_finiteEtale R R' A haff
  exact
    exists_groupLaw_of_effective_descent
      K LXK f e W m hmK X' U hUW hX'₁ hU₁ hU₂ R' g' LB' jY' hjY'₁ hjY'₂ hres' A hA₁ hA₂ hA

end NeronModelInfra
end

section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem exists_etale_groupLaw_of_dense_fibres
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
        (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f
      f).base q ∈ X' ∧
      m.1.base ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U}))
              ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈
              U}))) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
      Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (B' : Scheme.{u}) (g' : B' ⟶ Spec (CommRingCat.of R')) (LB' : RelativeGroupLaw R' g')
      (jY' : SchemeHomOver (pullback.snd (X'.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R
        R')))) g'),
      Smooth g' ∧ IsSeparated g' ∧ LocallyOfFiniteType g' ∧ QuasiCompact g' ∧
      IsOpenImmersion jY'.1 ∧
      (∀ b : B', g'.base b ≠ IsLocalRing.closedPoint R' → b ∈ Set.range jY'.1.base) ∧
      (∀ b : B', g'.base b = IsLocalRing.closedPoint R' →
        (∀ y : B', y ⤳ b → g'.base y = IsLocalRing.closedPoint R' → y = b) → b ∈ Set.range
          jY'.1.base) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
            pullback.fst f f ≫ f))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (X'.ι ≫
            f)),
        a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
        c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
        NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map
          (CommRingCat.ofHom (algebraMap R R'))) c) jY' =
          LB'.mul t' (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase
            (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a) jY')
            (NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.baseChangePointOfBase (Spec.map
              (CommRingCat.ofHom (algebraMap R R'))) b) jY')) := by
  classical
  obtain ⟨R', instCR, instDom, instDVR, instAlg, instFin, instEt, instFF, Y', y', ι, U', m',
      hsm, hsep, hloft, hqc, hιo, hgen, hmax, hU'₁, hU'₂, hΦ', hΦ'₁, hΦ'₂, hΨ', hΨ'₁, hΨ'₂, hassoc',
      hext, ⟨a', ha'⟩, hsq⟩ :=
    NeronModelInfra.exists_etale_translation_cover
      K LXK f hXk e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂ X' U hUW hX'₁ hX'₂ hU₁ hU₂ hU₃
  have : Smooth y' := hsm
  have : IsSeparated y' := hsep
  have : LocallyOfFiniteType y' := hloft
  have : QuasiCompact y' := hqc
  have : IsOpenImmersion ι.1 := hιo
  obtain ⟨L, hL⟩ :=
    exists_relativeGroupLaw_mul_eq_of_forall_dense_preimage_fibre_of_forall_mem_opens_of_section
      y' U' m' hU'₁ hU'₂ hΦ' hΦ'₁ hΦ'₂ hΨ' hΨ'₁ hΨ'₂ (fun t u v p q => hassoc' t u v p q) a' ha'
      (Scheme.Hom.opensRange ι.1)
      (fun p hp => (Scheme.Hom.mem_opensRange).2 (hmax p hp))
      (fun q h₁ h₂ => hsq q ((Scheme.Hom.mem_opensRange).1 h₁) ((Scheme.Hom.mem_opensRange).1 h₂))
  refine ⟨R', instCR, instDom, instDVR, instAlg, instFin, instEt, instFF, Y', y', L, ι,
    hsm, hsep, hloft, hqc, hιo, hgen, ?_, ?_⟩
  · intro b hb hbmax
    exact hmax b (fun p' hp' hy => hbmax p' hp' (hy.trans hb))
  · intro T t' w a b c ha hb hc
    obtain ⟨w', h₁, h₂, h₃⟩ := hext t' w a b c ha hb hc
    have key := hL t' w'
      (NeronModelInfra.schemeHomOverComp
        (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) a)
          ι)
      (NeronModelInfra.schemeHomOverComp
        (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) b)
          ι)
      (NeronModelInfra.schemeHomOverComp
        (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom (algebraMap R R'))) c)
          ι)
      (by rw [NeronModelInfra.schemeHomOverComp_coe, h₁])
      (by rw [NeronModelInfra.schemeHomOverComp_coe, h₂])
      (by rw [NeronModelInfra.schemeHomOverComp_coe, h₃])
    exact key.symm

end NeronModelInfra
end

section

namespace NeronModelInfra

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry hiding DescentAction
open NeronModelInfra
open GoodReductionJacobian

universe u

theorem exists_groupLaw_of_dense_fibres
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
        (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f
      f).base q ∈ X' ∧
      m.1.base ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U}))
              ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈
              U}))) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (jY : SchemeHomOver (X'.ι ≫ f) g) (e' : SchemeHomOver (pullback.snd g
        (specGenericFibreInclusion R K)) gK),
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
        NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (X'.ι ≫ f) ⟨X'.ι, rfl⟩) e ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
          (w : SchemeHomOver t (U.ι ≫ pullback.fst f f ≫ f)) (a b c : SchemeHomOver t (X'.ι ≫ f)),
        a.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.fst f f → b.1 ≫ X'.ι = w.1 ≫ U.ι ≫ pullback.snd f f →
        c.1 ≫ X'.ι = w.1 ≫ (pullback f f).homOfLE hUW ≫ m.1 →
        NeronModelInfra.schemeHomOverComp c jY =
          LB.mul t (NeronModelInfra.schemeHomOverComp a jY) (NeronModelInfra.schemeHomOverComp b
            jY)) := by
  obtain ⟨R', _, _, _, _, _, _, _, B', g', LB', jY', hg'₁, hg'₂, hg'₃, hg'₄, hjY', hjY'₁, hjY'₂,
    hres'⟩ :=
    exists_etale_groupLaw_of_dense_fibres
      K LXK f hXk e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂ X' U hUW hX'₁ hX'₂ hU₁ hU₂ hU₃
  have : Smooth g' := hg'₁
  have : IsSeparated g' := hg'₂
  have : LocallyOfFiniteType g' := hg'₃
  have : QuasiCompact g' := hg'₄
  have : IsOpenImmersion jY'.1 := hjY'
  exact
    exists_groupLaw_of_etale_groupLaw
      K LXK f hXk e W m hW₁ hW₂ hmK hΦ hΦ₂ hΨ hΨ₂ X' U hUW hX'₁ hX'₂ hU₁ hU₂ hU₃ R' g' LB' jY' hjY'₁
        hjY'₂ hres'

end NeronModelInfra
end

end Src_DotTwoNeronPort145

section Src_DotTwoTamePort086

noncomputable section

open Polynomial

namespace DiscreteValuationField
open ValuationTheory.DiscreteValuationField

universe u

theorem valuation_coeff_prod_X_sub_C_le_pow_card
    {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) (B : Γ) (hB : 1 ≤ B) (s : Multiset L)
    (hs : ∀ α ∈ s, w α ≤ B) (i : ℕ) :
    w (((s.map (fun α => Polynomial.X - Polynomial.C α)).prod).coeff i) ≤
      B ^ s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
      cases i <;> simp [Polynomial.coeff_one]
  | @cons α s ih =>
      have hα : w α ≤ B := hs α (Multiset.mem_cons_self α s)
      have hs' : ∀ β ∈ s, w β ≤ B := by
        intro β hβ
        exact hs β (Multiset.mem_cons_of_mem hβ)
      have hpow_step : B ^ s.card ≤ B ^ (s.card + 1) := by
        rw [pow_succ]
        calc
          B ^ s.card = B ^ s.card * 1 := (mul_one _).symm
          _ ≤ B ^ s.card * B := by
            simpa [mul_comm] using mul_le_mul_right hB (B ^ s.card)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      cases i with
      | zero =>
          have hq := ih hs' 0
          calc
            w (((Polynomial.X - Polynomial.C α) *
                (s.map (fun β => Polynomial.X - Polynomial.C β)).prod).coeff 0) =
                w α *
                  w (((s.map (fun β =>
                    Polynomial.X - Polynomial.C β)).prod).coeff 0) := by
              simp [Polynomial.coeff_zero_eq_eval_zero]
            _ ≤ B * B ^ s.card := mul_le_mul' hα hq
            _ = B ^ (s.card + 1) := by
              rw [pow_succ]
              ac_rfl
      | succ j =>
          rw [Polynomial.coeff_X_sub_C_mul]
          have hqj := ih hs' j
          have hqsucc := ih hs' (j + 1)
          have hterm :
              w (α * ((s.map (fun β =>
                Polynomial.X - Polynomial.C β)).prod).coeff (j + 1)) ≤
                B ^ (s.card + 1) := by
            rw [w.map_mul]
            calc
              w α * w (((s.map (fun β =>
                  Polynomial.X - Polynomial.C β)).prod).coeff (j + 1)) ≤
                  B * B ^ s.card := mul_le_mul' hα hqsucc
              _ = B ^ (s.card + 1) := by
                rw [pow_succ]
                ac_rfl
          calc
            w (((s.map (fun β => Polynomial.X - Polynomial.C β)).prod).coeff j -
                α * ((s.map (fun β =>
                  Polynomial.X - Polynomial.C β)).prod).coeff (j + 1)) ≤
                max
                  (w (((s.map (fun β =>
                    Polynomial.X - Polynomial.C β)).prod).coeff j))
                  (w (α * ((s.map (fun β =>
                    Polynomial.X - Polynomial.C β)).prod).coeff (j + 1))) := by
              exact
                w.map_sub
                  (((s.map (fun β =>
                    Polynomial.X - Polynomial.C β)).prod).coeff j)
                  (α * ((s.map (fun β =>
                    Polynomial.X - Polynomial.C β)).prod).coeff (j + 1))
            _ ≤ B ^ (s.card + 1) :=
              max_le (hqj.trans hpow_step) hterm

theorem valuation_multiset_prod_eq_pow_card_of_eq
    {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) (t : Γ) (s : Multiset L)
    (hs : ∀ α ∈ s, w α = t) :
    w s.prod = t ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.prod_zero, map_one, Multiset.card_zero, pow_zero]
  | @cons α s ih =>
      have hα : w α = t := hs α (Multiset.mem_cons_self α s)
      have hs' : ∀ β ∈ s, w β = t := by
        intro β hβ
        exact hs β (Multiset.mem_cons_of_mem hβ)
      simp only [Multiset.prod_cons, Multiset.card_cons, w.map_mul,
        hα, ih hs', pow_succ]
      ac_rfl

theorem esymm_cons_succ
    {R : Type*} [CommRing R] (a : R) (s : Multiset R) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons,
    Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_apply, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem valuation_esymm_le_pow
    {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) (t : Γ) (s : Multiset L)
    (hs : ∀ a ∈ s, w a ≤ t) (n : ℕ) :
    w (s.esymm n) ≤ t ^ n := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
      cases n with
      | zero =>
          rw [Multiset.esymm, Multiset.powersetCard_zero_left,
            Multiset.map_singleton, Multiset.prod_zero, Multiset.sum_singleton,
            w.map_one, pow_zero]
      | succ n =>
          rw [Multiset.esymm, Multiset.powersetCard_zero_right,
            Multiset.map_zero, Multiset.sum_zero, w.map_zero]
          exact zero_le
  | @cons a s ih =>
      cases n with
      | zero => simp [Multiset.esymm]
      | succ n =>
          rw [show n + 1 = n.succ by rfl, esymm_cons_succ]
          apply le_trans (w.map_add _ _) (max_le ?_ ?_)
          · exact ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) (n + 1)
          · rw [w.map_mul, pow_succ]
            simpa [mul_comm] using
              (mul_le_mul' (hs a (Multiset.mem_cons_self a s))
                (ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) n))

theorem valuation_esymm_lt_pow
    {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) (t : Γ) (ht : t ≠ 0) (s : Multiset L)
    (hs : ∀ a ∈ s, w a < t) {n : ℕ} (hn : 0 < n) :
    w (s.esymm n) < t ^ n := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      rw [Multiset.esymm, Multiset.powersetCard_zero_right,
        Multiset.map_zero, Multiset.sum_zero, w.map_zero]
      exact (zero_lt_iff).2 (pow_ne_zero (n + 1) ht)
  | @cons a s ih =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      change w ((a ::ₘ s).esymm (n + 1)) < t ^ (n + 1)
      rw [esymm_cons_succ]
      apply w.map_add_lt
      · exact ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) (Nat.succ_pos n)
      · rw [w.map_mul, pow_succ]
        simpa [mul_comm] using
          (mul_lt_mul_of_nonneg_of_pos (hs a (Multiset.mem_cons_self a s))
            (valuation_esymm_le_pow w t s
              (fun b hb => (hs b (Multiset.mem_cons_of_mem hb)).le) n)
            (zero_le : 0 ≤ w a) ((zero_lt_iff).2 (pow_ne_zero n ht)))

theorem valuation_multiset_prod_lt_one_of_mem_lt_one
    {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) (s : Multiset L) {a : L}
    (ha : a ∈ s) (halt : w a < 1)
    (hs : ∀ b ∈ s, w b ≤ 1) :
    w s.prod < 1 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.prod_cons, w.map_mul]
  have hprodle : ∀ u : Multiset L,
      (∀ b ∈ u, w b ≤ 1) → w u.prod ≤ 1 := by
    intro u hu
    induction u using Multiset.induction_on with
    | empty => simp only [Multiset.prod_zero, map_one, le_refl]
    | @cons b u ih =>
        rw [Multiset.prod_cons, w.map_mul]
        simpa using mul_le_mul' (hu b (Multiset.mem_cons_self b u))
          (ih (fun c hc => hu c (Multiset.mem_cons_of_mem hc)))
  have htprod : w t.prod ≤ 1 :=
    hprodle t (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
  exact mul_lt_one_of_lt_of_le halt htprod

theorem valuation_esymm_eq_pow_card_add_of_eq_of_lt
    {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) (t : Γ) (ht : t ≠ 0)
    (seq slt : Multiset L)
    (hseq : ∀ a ∈ seq, w a = t)
    (hslt : ∀ a ∈ slt, w a < t) :
    w ((seq + slt).esymm seq.card) = t ^ seq.card := by
  have hstrong : ∀ seq : Multiset L,
      (∀ a ∈ seq, w a = t) →
        (w ((seq + slt).esymm seq.card) = t ^ seq.card ∧
          ∀ n, seq.card < n →
            w ((seq + slt).esymm n) < t ^ n) := by
    intro seq
    induction seq using Multiset.induction_on with
    | empty =>
        intro _
        constructor
        · simp [Multiset.esymm]
        · intro n hn
          simpa using valuation_esymm_lt_pow w t ht slt hslt hn
    | @cons a s ih =>
        intro hs
        have ha : w a = t := hs a (Multiset.mem_cons_self a s)
        have hs' : ∀ b ∈ s, w b = t := by
          intro b hb
          exact hs b (Multiset.mem_cons_of_mem hb)
        rcases ih hs' with ⟨heq, hlt⟩
        constructor
        · simp only [Multiset.card_cons]
          rw [show (a ::ₘ s) + slt = a ::ₘ (s + slt) from Multiset.cons_add a s slt,
            esymm_cons_succ]
          have hfirst : w ((s + slt).esymm (s.card + 1)) <
              t ^ (s.card + 1) := hlt _ (Nat.lt_succ_self _)
          have hsecond : w (a * (s + slt).esymm s.card) =
              t ^ (s.card + 1) := by
            rw [w.map_mul, ha, heq, pow_succ]
            ac_rfl
          rw [w.map_add_of_distinct_val (ne_of_lt (hfirst.trans_eq hsecond.symm)),
            hsecond]
          exact max_eq_right hfirst.le
        · intro n hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
            (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))
          simp only [Multiset.card_cons, Nat.succ_eq_add_one] at hn
          change w (((a ::ₘ s) + slt).esymm (m + 1)) < t ^ (m + 1)
          rw [show (a ::ₘ s) + slt = a ::ₘ (s + slt) from Multiset.cons_add a s slt,
            esymm_cons_succ]
          apply w.map_add_lt
          · exact hlt _ (Nat.lt_trans (Nat.lt_succ_self _) hn)
          · rw [w.map_mul, ha, pow_succ]
            conv_rhs => rw [mul_comm]
            exact mul_lt_mul_of_pos_of_nonneg le_rfl (hlt m (by omega))
              ((zero_lt_iff).2 ht) (zero_le : 0 ≤ t ^ m)
  exact (hstrong seq hseq).1

open AlgebraicNumberTheory.Valuations in

theorem residue_ne_zero_of_isPrimitive_valuationSubring
    {K : Type u} [Field K] (V : ValuationSubring K)
    {p : Polynomial V} (hp : p.IsPrimitive) :
    p.map (IsLocalRing.residue V) ≠ 0 := by
  intro hzero
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hp0
  have hs :
      (henselFactorization_twoPolynomialCoeffFinset p 0).Nonempty := by
    refine ⟨p.coeff n, ?_⟩
    exact
      AlgebraicNumberTheory.Valuations.henselFactorization_mem_twoPolynomialCoeffFinset_left hn
  have hcoeffMax : ∀ i : ℕ, p.coeff i ∈ IsLocalRing.maximalIdeal V := by
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue V (p.coeff i) = 0
    rw [← Polynomial.coeff_map, hzero]
    exact Polynomial.coeff_zero i
  have hzeroCoeff : ∀ i : ℕ, (0 : Polynomial V).coeff i ∈
      IsLocalRing.maximalIdeal V := by
    intro i
    rw [Polynomial.coeff_zero]
    exact Ideal.zero_mem _
  rcases
      henselFactorization_exists_coeff_mem_ideal_dvd_all_two_polynomials
        (I := IsLocalRing.maximalIdeal V) hcoeffMax hzeroCoeff hs with
    ⟨π, hπmax, _hπcoeff, hπp, _hπzero⟩
  have hC : Polynomial.C π ∣ p :=
    (Polynomial.C_dvd_iff_dvd_coeff π p).2 hπp
  have hπunit : IsUnit π :=
    (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hp) π hC
  exact (IsLocalRing.mem_maximalIdeal π).mp hπmax hπunit

theorem valuation_coeff_prod_X_sub_C_lt_coeff_zero_of_one_lt
    {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) (s : Multiset L)
    (hs : ∀ α ∈ s, 1 < w α) (j : ℕ) (hj : 0 < j) :
    w (((s.map (fun α => Polynomial.X - Polynomial.C α)).prod).coeff j) <
      w (((s.map (fun α => Polynomial.X - Polynomial.C α)).prod).coeff 0) := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
      simp [Polynomial.coeff_one, Nat.ne_of_gt hj]
  | @cons α s ih =>
      have hα : 1 < w α := hs α (Multiset.mem_cons_self α s)
      have hs' : ∀ β ∈ s, 1 < w β := by
        intro β hβ
        exact hs β (Multiset.mem_cons_of_mem hβ)
      let q : Polynomial L :=
        (s.map (fun β => Polynomial.X - Polynomial.C β)).prod
      have hqzero : q.coeff 0 ≠ 0 := by
        have hprod : (s.map fun β => -β).prod ≠ 0 := by
          apply Multiset.prod_ne_zero
          intro hzero
          rcases Multiset.mem_map.mp hzero with ⟨β, hβ, hβzero⟩
          have hβne : β ≠ 0 := by
            intro h
            subst β
            simpa using hs' 0 hβ
          exact hβne (neg_eq_zero.mp hβzero)
        dsimp [q]
        rw [Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.eval_multiset_prod]
        simpa using hprod
      have hqzeroPos : 0 < w (q.coeff 0) :=
        (Valuation.pos_iff w).2 hqzero
      cases j with
      | zero => exact (Nat.lt_irrefl 0 hj).elim
      | succ k =>
          have hfirst :
              w (q.coeff k) < w α * w (q.coeff 0) := by
            cases k with
            | zero => exact lt_mul_of_one_lt_left hqzeroPos hα
            | succ k =>
                exact (ih hs' (k + 1) (Nat.succ_pos k)).trans
                  (lt_mul_of_one_lt_left hqzeroPos hα)
          have hsecond :
              w (α * q.coeff (k + 1)) <
                w α * w (q.coeff 0) := by
            rw [w.map_mul]
            exact mul_lt_mul_of_pos_left
              (ih hs' (k + 1) (Nat.succ_pos k)) (zero_lt_one.trans hα)
          simp only [Multiset.map_cons, Multiset.prod_cons]
          rw [Polynomial.coeff_X_sub_C_mul]
          have hadd := w.map_add (q.coeff k) (-α * q.coeff (k + 1))
          have hneg : w (-α * q.coeff (k + 1)) =
              w (α * q.coeff (k + 1)) := by rw [neg_mul, w.map_neg]
          have hcoeff :
              w (q.coeff k - α * q.coeff (k + 1)) <
                w α * w (q.coeff 0) := by
            calc
              w (q.coeff k - α * q.coeff (k + 1)) ≤
                  max (w (q.coeff k))
                    (w (-α * q.coeff (k + 1))) := by
                      simpa [sub_eq_add_neg] using hadd
              _ < w α * w (q.coeff 0) :=
                max_lt hfirst (hneg.trans_lt hsecond)
          simpa [q, Polynomial.coeff_zero_eq_eval_zero, w.map_mul] using hcoeff

theorem residue_root_of_integral_root
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (B : ValuationSubring L)
    [V.valuation.HasExtension B.valuation]
    {Q : Polynomial V} {β : L}
    (hβle : B.valuation β ≤ 1)
    (hroot : ((Q.map V.subtype).map (algebraMap K L)).IsRoot β) :
    ∃ ρ : IsLocalRing.ResidueField V →+* IsLocalRing.ResidueField B,
      ((Q.map (IsLocalRing.residue V)).map ρ).IsRoot
        (IsLocalRing.residue B
          (⟨β, (B.valuation_le_one_iff β).1 hβle⟩ : B)) := by
  let ι : V →+* B :=
    { toFun := fun x =>
        ⟨algebraMap K L (x : K),
          (B.valuation_le_one_iff _).1
            ((Valuation.HasExtension.val_map_le_one_iff
              V.valuation B.valuation (x : K)).2
                ((V.valuation_le_one_iff (x : K)).2 x.2))⟩
      map_zero' := Subtype.ext (map_zero (algebraMap K L))
      map_one' := Subtype.ext (map_one (algebraMap K L))
      map_add' x y := Subtype.ext (map_add (algebraMap K L) (x : K) (y : K))
      map_mul' x y := Subtype.ext (map_mul (algebraMap K L) (x : K) (y : K)) }
  let : Algebra V B := ι.toAlgebra
  have halg : algebraMap V B = ι := rfl
  let : IsLocalHom (algebraMap V B) :=
    IsLocalHom.mk fun x hx => by
      apply (V.valuation_eq_one_iff x).mpr
      apply (Valuation.HasExtension.val_map_eq_one_iff
        V.valuation B.valuation (x : K)).mp
      exact (B.valuation_eq_one_iff (algebraMap V B x)).mp hx
  let βB : B := ⟨β, (B.valuation_le_one_iff β).1 hβle⟩
  have hrootB : Q.eval₂ (algebraMap V B) βB = 0 := by
    apply B.subtype_injective
    simp only [map_zero]
    rw [Polynomial.eval₂_eq_eval_map]
    rw [← Polynomial.eval₂_at_apply]
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ (B.subtype.comp (algebraMap V B)) β Q = 0
    have hcomp : B.subtype.comp (algebraMap V B) =
        (algebraMap K L).comp V.subtype := by
      ext x
      rfl
    rw [hcomp]
    simpa [Polynomial.eval₂_eq_eval_map, Polynomial.map_map] using hroot
  let ρ : IsLocalRing.ResidueField V →+* IsLocalRing.ResidueField B :=
    IsLocalRing.ResidueField.map (algebraMap V B)
  refine ⟨ρ, ?_⟩
  change ((Q.map (IsLocalRing.residue V)).map
      ρ).eval
        (IsLocalRing.residue B βB) = 0
  dsimp [ρ]
  rw [Polynomial.eval_map, Polynomial.eval₂_map]
  rw [IsLocalRing.ResidueField.map_comp_residue]
  rw [← Polynomial.eval₂_map]
  rw [Polynomial.eval₂_at_apply]
  rw [← Polynomial.eval₂_eq_eval_map, hrootB, map_zero]

theorem exists_mixed_residual_minpoly_of_irreducible_roots_unequal
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    (V : ValuationSubring K) (B : ValuationSubring L)
    [V.valuation.HasExtension B.valuation]
    {p : Polynomial K} (hp : Irreducible p)
    (hsplit : (p.map (algebraMap K L)).Splits)
    {α β : L}
    (hα : α ∈ (p.map (algebraMap K L)).roots)
    (hβ : β ∈ (p.map (algebraMap K L)).roots)
    (hαβ : B.valuation α ≠ B.valuation β) :
    ∃ Q : Polynomial V,
      Q.Monic ∧ Irreducible (Q.map V.subtype) ∧
        (Q.map (IsLocalRing.residue V)).coeff 0 = 0 ∧
          ∃ (ρ : IsLocalRing.ResidueField V →+*
              IsLocalRing.ResidueField B)
            (b : IsLocalRing.ResidueField B),
            b ≠ 0 ∧ ((Q.map (IsLocalRing.residue V)).map ρ).IsRoot b := by
  classical
  let F : Polynomial L := p.map (algebraMap K L)
  let roots : Multiset L := F.roots
  have hF0 : F ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 hp.ne_zero
  have hrootsCard : roots.card = p.natDegree := by
    calc
      roots.card = F.natDegree := Polynomial.splits_iff_card_roots.mp hsplit
      _ = p.natDegree := Polynomial.natDegree_map_eq_of_injective
        (algebraMap K L).injective p
  have hroots0 : roots ≠ 0 := by
    intro hzero
    have hpdeg : 0 < p.natDegree := hp.natDegree_pos
    rw [hzero] at hrootsCard
    exact (Nat.ne_of_gt hpdeg) hrootsCard.symm
  obtain ⟨amax, hamax, hmax⟩ :=
    roots.exists_max_image B.valuation hroots0
  let t : B.ValueGroup := B.valuation amax
  have hα' : α ∈ roots := hα
  have hβ' : β ∈ roots := hβ
  have hαle : B.valuation α ≤ t := hmax α hα'
  have hβle : B.valuation β ≤ t := hmax β hβ'
  obtain ⟨γ, hγ, hγlt⟩ : ∃ γ ∈ roots, B.valuation γ < t := by
    by_cases hαt : B.valuation α = t
    · refine ⟨β, hβ', lt_of_le_of_ne hβle ?_⟩
      intro hβt
      exact hαβ (hαt.trans hβt.symm)
    · exact ⟨α, hα', lt_of_le_of_ne hαle hαt⟩
  have htpos : 0 < t := (zero_le : 0 ≤ B.valuation γ).trans_lt hγlt
  have ht0 : t ≠ 0 := ne_of_gt htpos
  let seq : Multiset L := roots.filter (fun x => B.valuation x = t)
  let slt : Multiset L := roots.filter (fun x => B.valuation x ≠ t)
  have hpart : seq + slt = roots := by
    simpa [seq, slt] using
      (Multiset.filter_add_not (fun x => B.valuation x = t) roots)
  have hseq : ∀ x ∈ seq, B.valuation x = t := by
    intro x hx
    exact (Multiset.mem_filter.mp hx).2
  have hslt : ∀ x ∈ slt, B.valuation x < t := by
    intro x hx
    have hxdata := Multiset.mem_filter.mp hx
    exact lt_of_le_of_ne (hmax x hxdata.1) hxdata.2
  let r : ℕ := seq.card
  have hrpos : 0 < r := by
    have : amax ∈ seq := by
      simp [seq, t, hamax]
    exact Multiset.card_pos.mpr (by
      intro hzero
      rw [hzero] at this
      exact Multiset.notMem_zero amax this)
  have hrle : r ≤ p.natDegree := by
    rw [← hrootsCard]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  have hboundary : B.valuation (roots.esymm r) = t ^ r := by
    rw [← hpart]
    exact valuation_esymm_eq_pow_card_add_of_eq_of_lt
      B.valuation t ht0 seq slt hseq hslt
  let k : ℕ := p.natDegree - r
  have hk : k ≤ F.natDegree := by
    rw [show F.natDegree = p.natDegree from
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective p]
    exact Nat.sub_le _ _
  have hsub : F.natDegree - k = r := by
    rw [show F.natDegree = p.natDegree from
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective p]
    exact Nat.sub_sub_self hrle
  have hcoeffF : F.coeff k =
      F.leadingCoeff * (-1) ^ r * roots.esymm r := by
    have h := Polynomial.coeff_eq_esymm_roots_of_splits hsplit hk
    change F.coeff k = F.leadingCoeff * (-1) ^ (F.natDegree - k) *
      roots.esymm (F.natDegree - k) at h
    rwa [hsub] at h
  have hleadF : F.leadingCoeff = algebraMap K L p.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective p
  have hleadF0 : F.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hF0
  let a : K := p.coeff k / p.leadingCoeff
  have hmapa : algebraMap K L a = (-1) ^ r * roots.esymm r := by
    dsimp [a]
    rw [map_div₀ (algebraMap K L)]
    rw [← Polynomial.coeff_map, show p.map (algebraMap K L) = F from rfl]
    rw [hcoeffF, ← hleadF]
    field_simp
  have hmapaVal : B.valuation (algebraMap K L a) = t ^ r := by
    rw [hmapa, B.valuation.map_mul, hboundary, map_pow,
      B.valuation.map_neg, map_one, one_pow, one_mul]
  have hmapa0 : algebraMap K L a ≠ 0 := by
    intro hzero
    have := congrArg B.valuation hzero
    rw [hmapaVal] at this
    simp [pow_ne_zero _ ht0] at this
  let z : L := amax ^ r / algebraMap K L a
  let zγ : L := γ ^ r / algebraMap K L a
  have hzval : B.valuation z = 1 := by
    dsimp [z]
    rw [B.valuation.map_div, B.valuation.map_pow, hmapaVal]
    exact div_self (pow_ne_zero r ht0)
  have hγpow : B.valuation γ ^ r < t ^ r :=
    pow_lt_pow_left₀ hγlt zero_le (Nat.ne_of_gt hrpos)
  have hzγval : B.valuation zγ < 1 := by
    dsimp [zγ]
    rw [B.valuation.map_div, B.valuation.map_pow, hmapaVal]
    exact (div_lt_one₀ ((zero_lt_iff).2 (pow_ne_zero r ht0))).2 hγpow
  have hamaxEval : (aeval amax) p = 0 := by
    simpa [aeval_def, F, roots] using (Polynomial.mem_roots hF0).1 hamax
  have hγEval : (aeval γ) p = 0 := by
    simpa [aeval_def, F, roots] using (Polynomial.mem_roots hF0).1 hγ
  have hminRoots : minpoly K amax = minpoly K γ := by
    rw [← minpoly.eq_of_irreducible hp hamaxEval,
      ← minpoly.eq_of_irreducible hp hγEval]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hminRoots
  have hσz : σ zγ = z := by
    have hσγ : σ γ = amax := hσ
    simp [zγ, z, hσγ]
  let q : Polynomial K := minpoly K z
  have hzint : IsIntegral K z :=
    (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hqmonic : q.Monic := minpoly.monic hzint
  have hqirr : Irreducible q := minpoly.irreducible hzint
  have hqsplit : (q.map (algebraMap K L)).Splits :=
    Normal.splits (inferInstance : Normal K L) z
  have hq0 : q ≠ 0 := hqirr.ne_zero
  have hqmap0 : q.map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 hq0
  have hqz : (q.map (algebraMap K L)).IsRoot z := by
    simpa [q, aeval_def] using minpoly.aeval K z
  have hqzγ : (q.map (algebraMap K L)).IsRoot zγ := by
    have hminσ : minpoly K (σ zγ) = minpoly K zγ := minpoly.algEquiv_eq σ zγ
    have hminzγ : minpoly K zγ = q := by
      rw [← hminσ, hσz]
    simpa [q, hminzγ, aeval_def] using minpoly.aeval K zγ
  let qroots : Multiset L := (q.map (algebraMap K L)).roots
  have hqrootsBound : ∀ δ ∈ qroots, B.valuation δ ≤ 1 := by
    intro δ hδ
    have hδeval : (aeval δ) q = 0 := by
      simpa [aeval_def, qroots] using (Polynomial.mem_roots hqmap0).1 hδ
    have hminδ : minpoly K δ = minpoly K z := by
      have h := minpoly.eq_of_irreducible hqirr hδeval
      simpa [q, hqmonic] using h.symm
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hminδ
    have hτroot : τ amax ∈ roots := by
      apply (Polynomial.mem_roots hF0).2
      change F.eval (τ amax) = 0
      have heval := (Polynomial.aeval_algHom_apply τ amax p).symm
      rw [hamaxEval, map_zero] at heval
      simpa [F, Polynomial.aeval_def] using heval.symm
    have hτle : B.valuation (τ amax) ≤ t := hmax _ hτroot
    have hτz0 : τ z = δ := hτ
    rw [← hτz0]
    have hτz : τ z = (τ amax) ^ r / algebraMap K L a := by
      simp [z]
    rw [hτz, B.valuation.map_div,
      B.valuation.map_pow, hmapaVal]
    apply (div_le_one₀ ((zero_lt_iff).2 (pow_ne_zero r ht0))).2
    exact pow_le_pow_left₀ zero_le hτle r
  have hqprod : q.map (algebraMap K L) =
      (qroots.map (fun x => Polynomial.X - Polynomial.C x)).prod := by
    calc
      q.map (algebraMap K L) =
          Polynomial.C (q.map (algebraMap K L)).leadingCoeff *
            (qroots.map (fun x => Polynomial.X - Polynomial.C x)).prod :=
        hqsplit.eq_prod_roots
      _ = (qroots.map (fun x => Polynomial.X - Polynomial.C x)).prod := by
        rw [(hqmonic.map (algebraMap K L)), Polynomial.C_1, one_mul]
  have hqcoeffTarget : ∀ i : ℕ,
      B.valuation (algebraMap K L (q.coeff i)) ≤ 1 := by
    intro i
    have hbound := valuation_coeff_prod_X_sub_C_le_pow_card
      B.valuation 1 le_rfl qroots hqrootsBound i
    rw [one_pow] at hbound
    calc
      B.valuation (algebraMap K L (q.coeff i)) =
          B.valuation ((q.map (algebraMap K L)).coeff i) := by
        rw [Polynomial.coeff_map]
      _ = B.valuation
          ((qroots.map (fun x => Polynomial.X - Polynomial.C x)).prod.coeff i) := by
        rw [hqprod]
      _ ≤ 1 := hbound
  have hqcoeffBase : ∀ i : ℕ, V.valuation (q.coeff i) ≤ 1 := by
    intro i
    exact (Valuation.HasExtension.val_map_le_one_iff
      V.valuation B.valuation (q.coeff i)).mp (hqcoeffTarget i)
  have hqlifts : q ∈ Polynomial.lifts V.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨q.coeff i,
      (V.valuation_le_one_iff (q.coeff i)).1 (hqcoeffBase i)⟩, rfl⟩
  rcases Polynomial.lifts_and_natDegree_eq_and_monic
      (f := V.subtype) hqlifts hqmonic with
    ⟨Q, hQmap, _hQdegree, hQmonic⟩
  have hQirr : Irreducible (Q.map V.subtype) := by
    rw [hQmap]
    exact hqirr
  have hzmem : z ∈ qroots := (Polynomial.mem_roots hqmap0).2 hqz
  have hzγmem : zγ ∈ qroots := (Polynomial.mem_roots hqmap0).2 hqzγ
  have hqconstTarget : B.valuation (algebraMap K L (q.coeff 0)) < 1 := by
    have hprodlt := valuation_multiset_prod_lt_one_of_mem_lt_one
      B.valuation qroots hzγmem hzγval hqrootsBound
    have hconst := hqsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots
    have hlead : (q.map (algebraMap K L)).leadingCoeff = 1 :=
      hqmonic.map (algebraMap K L)
    calc
      B.valuation (algebraMap K L (q.coeff 0)) =
          B.valuation ((q.map (algebraMap K L)).coeff 0) := by
        rw [Polynomial.coeff_map]
      _ = B.valuation
          (((-1) ^ (q.map (algebraMap K L)).natDegree) *
            (q.map (algebraMap K L)).leadingCoeff * qroots.prod) := by
        rw [hconst]
      _ = B.valuation qroots.prod := by
        rw [hlead, mul_one, map_mul, map_pow, B.valuation.map_neg,
          map_one, one_pow, one_mul]
      _ < 1 := hprodlt
  have hqconstBase : V.valuation (q.coeff 0) < 1 :=
    (Valuation.HasExtension.val_map_lt_one_iff
      V.valuation B.valuation (q.coeff 0)).mp hqconstTarget
  have hQconstMax : Q.coeff 0 ∈ IsLocalRing.maximalIdeal V := by
    apply (V.valuation_lt_one_iff (Q.coeff 0)).mpr
    have hcoeff := congrArg (fun f : Polynomial K => f.coeff 0) hQmap
    change (Q.map V.subtype).coeff 0 = q.coeff 0 at hcoeff
    rw [Polynomial.coeff_map] at hcoeff
    change (Q.coeff 0 : K) = q.coeff 0 at hcoeff
    rw [hcoeff]
    exact hqconstBase
  have hQbarConst : (Q.map (IsLocalRing.residue V)).coeff 0 = 0 := by
    rw [Polynomial.coeff_map]
    exact (IsLocalRing.residue_eq_zero_iff (Q.coeff 0)).2 hQconstMax
  have hzle : B.valuation z ≤ 1 := hzval.le
  have hrootQ : ((Q.map V.subtype).map (algebraMap K L)).IsRoot z := by
    rw [hQmap]
    exact hqz
  obtain ⟨ρ, hrootBar⟩ := residue_root_of_integral_root
    V B hzle hrootQ
  let zB : B := ⟨z, (B.valuation_le_one_iff z).1 hzle⟩
  let zbar : IsLocalRing.ResidueField B := IsLocalRing.residue B zB
  have hzBunit : IsUnit zB := by
    apply (B.valuation_eq_one_iff zB).mpr
    exact hzval
  have hzbar0 : zbar ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit zB).2 hzBunit
  refine ⟨Q, hQmonic, hQirr, hQbarConst, ρ, zbar, hzbar0, ?_⟩
  simpa [zbar, zB] using hrootBar

theorem not_all_roots_same_valuation_of_primitive_irreducible_endpoints_nonunit
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (B : ValuationSubring L)
    [V.valuation.HasExtension B.valuation]
    {p : Polynomial V}
    (hpprim : p.IsPrimitive)
    (hirr : Irreducible (p.map (algebraMap V K)))
    (hsplit :
      ((p.map (algebraMap V K)).map (algebraMap K L)).Splits)
    (hlead : ¬IsUnit p.leadingCoeff)
    (hconst : ¬IsUnit (p.coeff 0))
    {α : L}
    (hα : α ∈ ((p.map (algebraMap V K)).map
      (algebraMap K L)).roots) :
    ¬ ∀ β ∈ ((p.map (algebraMap V K)).map
      (algebraMap K L)).roots, B.valuation β = B.valuation α := by
  let pk : Polynomial K := p.map (algebraMap V K)
  let F : Polynomial L := pk.map (algebraMap K L)
  let roots : Multiset L := F.roots
  change F.Splits at hsplit
  change α ∈ roots at hα
  intro hall
  change ∀ β ∈ roots, B.valuation β = B.valuation α at hall
  have hpbar0 : p.map (IsLocalRing.residue V) ≠ 0 :=
    residue_ne_zero_of_isPrimitive_valuationSubring V hpprim
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hpbar0
  have hcoeffResidue : IsLocalRing.residue V (p.coeff i) ≠ 0 := by
    intro hzero
    exact (Polynomial.mem_support_iff.mp hi) (by
      rw [Polynomial.coeff_map]
      exact hzero)
  have hcoeffUnit : IsUnit (p.coeff i) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (p.coeff i)).mp hcoeffResidue
  have hcoeffBase : V.valuation (p.coeff i : K) = 1 :=
    (V.valuation_eq_one_iff (p.coeff i)).mp hcoeffUnit
  have hcoeffTarget :
      B.valuation (algebraMap K L (p.coeff i : K)) = 1 :=
    (Valuation.HasExtension.val_map_eq_one_iff
      V.valuation B.valuation (p.coeff i : K)).mpr hcoeffBase
  have hleadMax : p.leadingCoeff ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal p.leadingCoeff).mpr hlead
  have hconstMax : p.coeff 0 ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal (p.coeff 0)).mpr hconst
  have hleadBase : V.valuation (p.leadingCoeff : K) < 1 :=
    (V.valuation_lt_one_iff p.leadingCoeff).mp hleadMax
  have hconstBase : V.valuation (p.coeff 0 : K) < 1 :=
    (V.valuation_lt_one_iff (p.coeff 0)).mp hconstMax
  have hleadTarget :
      B.valuation (algebraMap K L (p.leadingCoeff : K)) < 1 :=
    (Valuation.HasExtension.val_map_lt_one_iff
      V.valuation B.valuation (p.leadingCoeff : K)).mpr hleadBase
  have hconstTarget :
      B.valuation (algebraMap K L (p.coeff 0 : K)) < 1 :=
    (Valuation.HasExtension.val_map_lt_one_iff
      V.valuation B.valuation (p.coeff 0 : K)).mpr hconstBase
  have hpk0 : pk ≠ 0 := hirr.ne_zero
  have hF0 : F ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hpk0
  have hinjVK : Function.Injective (algebraMap V K) := by
    intro x y hxy
    exact Subtype.ext hxy
  have halgVK (x : V) : algebraMap V K x = (x : K) := rfl
  have hleadF :
      F.leadingCoeff = algebraMap K L (p.leadingCoeff : K) := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective]
    rw [Polynomial.leadingCoeff_map_of_injective hinjVK]
    rw [halgVK]
  have hcoeffFactor (j : ℕ) :
      algebraMap K L (p.coeff j : K) =
        algebraMap K L (p.leadingCoeff : K) *
          ((roots.map (fun x =>
            Polynomial.X - Polynomial.C x)).prod).coeff j := by
    have hcoeffSplit := congrArg (fun q : Polynomial L => q.coeff j)
      hsplit.eq_prod_roots
    simp only [Polynomial.coeff_C_mul] at hcoeffSplit
    rw [hleadF] at hcoeffSplit
    simpa [roots, F, pk, Polynomial.coeff_map, halgVK] using hcoeffSplit
  let t : B.ValueGroup := B.valuation α
  have hroots : ∀ β ∈ roots, B.valuation β = t := by
    intro β hβ
    exact hall β (by simpa [roots, F, pk] using hβ)
  have hconstFactor :
      B.valuation (algebraMap K L (p.coeff 0 : K)) =
        B.valuation (algebraMap K L (p.leadingCoeff : K)) *
          t ^ roots.card := by
    calc
      B.valuation (algebraMap K L (p.coeff 0 : K)) =
          B.valuation (F.coeff 0) := by
        simp [F, pk, Polynomial.coeff_map]
      _ = B.valuation
          (((-1) ^ F.natDegree) * F.leadingCoeff * roots.prod) := by
        rw [hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots]
      _ = B.valuation (algebraMap K L (p.leadingCoeff : K)) *
          B.valuation roots.prod := by
        rw [B.valuation.map_mul, B.valuation.map_mul]
        rw [hleadF, map_pow, B.valuation.map_neg, map_one, one_pow, one_mul]
      _ = B.valuation (algebraMap K L (p.leadingCoeff : K)) *
          t ^ roots.card := by
        rw [valuation_multiset_prod_eq_pow_card_of_eq B.valuation t roots hroots]
  rcases le_total t 1 with ht | ht
  · have hprodCoeff :
        B.valuation
            (((roots.map (fun x =>
              Polynomial.X - Polynomial.C x)).prod).coeff i) ≤ 1 := by
      have := valuation_coeff_prod_X_sub_C_le_pow_card
        B.valuation 1 le_rfl roots
        (fun β hβ => (hroots β hβ).trans_le ht) i
      simpa using this
    have hlt :
        B.valuation
          (algebraMap K L (p.leadingCoeff : K) *
            ((roots.map (fun x =>
              Polynomial.X - Polynomial.C x)).prod).coeff i) < 1 := by
      rw [B.valuation.map_mul]
      exact mul_lt_one_of_lt_of_le hleadTarget hprodCoeff
    have hcoeffLt :
        B.valuation (algebraMap K L (p.coeff i : K)) < 1 := by
      rw [hcoeffFactor i]
      exact hlt
    rw [hcoeffTarget] at hcoeffLt
    exact lt_irrefl 1 hcoeffLt
  · have hprodCoeff :
        B.valuation
            (((roots.map (fun x =>
              Polynomial.X - Polynomial.C x)).prod).coeff i) ≤
          t ^ roots.card :=
      valuation_coeff_prod_X_sub_C_le_pow_card
        B.valuation t ht roots (fun β hβ => (hroots β hβ).le) i
    have hcoeffLe :
        B.valuation (algebraMap K L (p.coeff i : K)) ≤
          B.valuation (algebraMap K L (p.coeff 0 : K)) := by
      rw [hcoeffFactor i, B.valuation.map_mul, hconstFactor]
      simpa [mul_comm] using
        mul_le_mul_right hprodCoeff
          (B.valuation (algebraMap K L (p.leadingCoeff : K)))
    have :
        B.valuation (algebraMap K L (p.coeff i : K)) < 1 :=
      hcoeffLe.trans_lt hconstTarget
    rw [hcoeffTarget] at this
    exact lt_irrefl 1 this

def MonicResidualCoprimeFactorLifting
    {K : Type u} [Field K] (V : ValuationSubring K) : Prop :=
  ∀ {f : Polynomial V}
      {gbar hbar : Polynomial (IsLocalRing.ResidueField V)},
    f.Monic →
      gbar.Monic →
        hbar.Monic →
          f.map (IsLocalRing.residue V) = gbar * hbar →
            IsCoprime gbar hbar →
              ∃ G H : Polynomial V,
                G.Monic ∧ H.Monic ∧ f = G * H ∧
                  G.map (IsLocalRing.residue V) = gbar ∧
                    H.map (IsLocalRing.residue V) = hbar

theorem monicResidualCoprimeFactorLifting_of_henselFactorization
    {K : Type u} [Field K] {V : ValuationSubring K}
    (hhensel : HenselFactorizationProperty V) :
    MonicResidualCoprimeFactorLifting V := by
  intro f gbar hbar hf hgbar hhbar hfactor hcoprime
  have hprimitive : f.map (IsLocalRing.residue V) ≠ 0 :=
    (hf.map (IsLocalRing.residue V)).ne_zero
  rcases hhensel hprimitive hfactor hcoprime with
    ⟨G, H, hGdegree, _hHdegree, hGH, hGmap, hHmap⟩
  have hG0 : G ≠ 0 := by
    intro hzero
    rw [hzero] at hGmap
    exact hgbar.ne_zero (by simpa using hGmap.symm)
  have hH0 : H ≠ 0 := by
    intro hzero
    rw [hzero] at hHmap
    exact hhbar.ne_zero (by simpa using hHmap.symm)
  have hleadProduct : G.leadingCoeff * H.leadingCoeff = 1 := by
    calc
      G.leadingCoeff * H.leadingCoeff = (G * H).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul]
      _ = f.leadingCoeff := by rw [← hGH]
      _ = 1 := hf
  have hGleadResidue :
      IsLocalRing.residue V G.leadingCoeff = 1 := by
    change IsLocalRing.residue V (G.coeff G.natDegree) = 1
    rw [hGdegree]
    calc
      IsLocalRing.residue V (G.coeff gbar.natDegree) =
          (G.map (IsLocalRing.residue V)).coeff gbar.natDegree := by
        rw [Polynomial.coeff_map]
      _ = gbar.coeff gbar.natDegree := by rw [hGmap]
      _ = 1 := hgbar
  have hHleadResidue :
      IsLocalRing.residue V H.leadingCoeff = 1 := by
    have h := congrArg (IsLocalRing.residue V) hleadProduct
    simpa [map_mul, hGleadResidue] using h
  let G' : Polynomial V := Polynomial.C H.leadingCoeff * G
  let H' : Polynomial V := Polynomial.C G.leadingCoeff * H
  have hG' : G'.Monic := by
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    simpa [mul_comm] using hleadProduct
  have hH' : H'.Monic := by
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    exact hleadProduct
  have hfactor' : f = G' * H' := by
    have hC :
        Polynomial.C H.leadingCoeff * Polynomial.C G.leadingCoeff =
          (1 : Polynomial V) := by
      rw [← Polynomial.C_mul, mul_comm, hleadProduct, Polynomial.C_1]
    calc
      f = G * H := hGH
      _ = 1 * (G * H) := (one_mul (G * H)).symm
      _ = (Polynomial.C H.leadingCoeff * Polynomial.C G.leadingCoeff) *
          (G * H) := by rw [hC]
      _ = G' * H' := by
        dsimp [G', H']
        ring
  refine ⟨G', H', hG', hH', hfactor', ?_, ?_⟩
  · simp [G', Polynomial.map_mul, hGmap, hHleadResidue]
  · simp [H', Polynomial.map_mul, hHmap, hGleadResidue]

theorem not_irreducible_of_factor_natDegree_lt
    {K : Type u} [Field K] {f g h : Polynomial K}
    (hfactor : f = g * h)
    (hgpos : 0 < g.natDegree)
    (hglt : g.natDegree < f.natDegree) :
    ¬ Irreducible f := by
  intro hirr
  rcases hirr.isUnit_or_isUnit hfactor with hgunit | hhunit
  · exact (Nat.ne_of_gt hgpos) (Polynomial.natDegree_eq_zero_of_isUnit hgunit)
  · have hg0 : g ≠ 0 := by
      intro hzero
      rw [hzero, Polynomial.natDegree_zero] at hgpos
      exact (Nat.lt_irrefl 0) hgpos
    have hh0 : h ≠ 0 := hhunit.ne_zero
    have hdegree : f.natDegree = g.natDegree := by
      rw [hfactor, Polynomial.natDegree_mul hg0 hh0,
        Polynomial.natDegree_eq_zero_of_isUnit hhunit, Nat.add_zero]
    exact (Nat.ne_of_lt hglt) hdegree.symm

theorem MonicResidualCoprimeFactorLifting.not_irreducible_map
    {K : Type u} [Field K] {V : ValuationSubring K}
    (hlift : MonicResidualCoprimeFactorLifting V)
    {f : Polynomial V}
    {gbar hbar : Polynomial (IsLocalRing.ResidueField V)}
    (hf : f.Monic) (hgbar : gbar.Monic) (hhbar : hbar.Monic)
    (hfactor : f.map (IsLocalRing.residue V) = gbar * hbar)
    (hcoprime : IsCoprime gbar hbar)
    (hgpos : 0 < gbar.natDegree) (hhpos : 0 < hbar.natDegree) :
    ¬ Irreducible (f.map (algebraMap V K)) := by
  rcases hlift hf hgbar hhbar hfactor hcoprime with
    ⟨G, H, hG, _hH, hGH, hGmap, _hHmap⟩
  have hGdegree : G.natDegree = gbar.natDegree := by
    calc
      G.natDegree = (G.map (IsLocalRing.residue V)).natDegree :=
        (hG.natDegree_map (IsLocalRing.residue V)).symm
      _ = gbar.natDegree := by rw [hGmap]
  have hfdegree :
      f.natDegree = gbar.natDegree + hbar.natDegree := by
    calc
      f.natDegree = (f.map (IsLocalRing.residue V)).natDegree :=
        (hf.natDegree_map (IsLocalRing.residue V)).symm
      _ = (gbar * hbar).natDegree := by rw [hfactor]
      _ = gbar.natDegree + hbar.natDegree :=
        Polynomial.natDegree_mul hgbar.ne_zero hhbar.ne_zero
  let Gk : Polynomial K := G.map (algebraMap V K)
  let Hk : Polynomial K := H.map (algebraMap V K)
  have hinj : Function.Injective (algebraMap V K) := by
    intro x y hxy
    exact Subtype.ext hxy
  have hGkdegree : Gk.natDegree = gbar.natDegree := by
    calc
      Gk.natDegree = G.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj G
      _ = gbar.natDegree := hGdegree
  have hfkdegree : (f.map (algebraMap V K)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hinj f
  have hfieldFactor : f.map (algebraMap V K) = Gk * Hk := by
    rw [hGH, Polynomial.map_mul]
  apply not_irreducible_of_factor_natDegree_lt hfieldFactor
  · simpa [hGkdegree] using hgpos
  · rw [hGkdegree, hfkdegree, hfdegree]
    exact Nat.lt_add_of_pos_right hhpos

theorem MonicResidualCoprimeFactorLifting.irreducible_monic_reduction_coprime_factor_degree_zero
    {K : Type u} [Field K] {V : ValuationSubring K}
    (hlift : MonicResidualCoprimeFactorLifting V)
    {f : Polynomial V}
    {gbar hbar : Polynomial (IsLocalRing.ResidueField V)}
    (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap V K)))
    (hgbar : gbar.Monic) (hhbar : hbar.Monic)
    (hfactor : f.map (IsLocalRing.residue V) = gbar * hbar)
    (hcoprime : IsCoprime gbar hbar) :
    gbar.natDegree = 0 ∨ hbar.natDegree = 0 := by
  by_contra hdegree
  push Not at hdegree
  exact
    (hlift.not_irreducible_map hf hgbar hhbar hfactor hcoprime
      (Nat.pos_of_ne_zero hdegree.1) (Nat.pos_of_ne_zero hdegree.2)) hirr

theorem MonicResidualCoprimeFactorLifting.false_of_residue_constant_zero_and_nonzero_root
    {K : Type u} [Field K] {V : ValuationSubring K}
    (hlift : MonicResidualCoprimeFactorLifting V)
    {Q : Polynomial V} (hQmonic : Q.Monic)
    (hQirr : Irreducible (Q.map V.subtype))
    (hconst : (Q.map (IsLocalRing.residue V)).coeff 0 = 0)
    {k' : Type*} [Field k']
    (ρ : IsLocalRing.ResidueField V →+* k')
    {b : k'} (hb0 : b ≠ 0)
    (hroot : ((Q.map (IsLocalRing.residue V)).map ρ).IsRoot b) :
    False := by
  let qbar : Polynomial (IsLocalRing.ResidueField V) :=
    Q.map (IsLocalRing.residue V)
  have hqbarMonic : qbar.Monic := hQmonic.map (IsLocalRing.residue V)
  have hqbar0 : qbar ≠ 0 := hqbarMonic.ne_zero
  have hzeroRoot : qbar.IsRoot 0 := by
    simpa [qbar, Polynomial.IsRoot, Polynomial.coeff_zero_eq_eval_zero]
      using hconst
  obtain ⟨R, hfactor, hnotdiv⟩ :=
    qbar.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hqbar0 0
  let r : ℕ := qbar.rootMultiplicity 0
  have hrpos : 0 < r := by
    dsimp [r]
    exact (Polynomial.rootMultiplicity_pos hqbar0).2 hzeroRoot
  have hfactorX : qbar = Polynomial.X ^ r * R := by
    simpa [r] using hfactor
  have hnotX : ¬ Polynomial.X ∣ R := by
    simpa [r] using hnotdiv
  have hXmonic :
      (Polynomial.X ^ r : Polynomial (IsLocalRing.ResidueField V)).Monic :=
    Polynomial.monic_X_pow r
  have hRmonic : R.Monic :=
    hXmonic.of_mul_monic_left (hfactorX ▸ hqbarMonic)
  have hcoprime : IsCoprime (Polynomial.X ^ r) R := by
    have hcopX : IsCoprime
        (Polynomial.X : Polynomial (IsLocalRing.ResidueField V)) R :=
      (Polynomial.prime_X
        (R := IsLocalRing.ResidueField V)).coprime_iff_not_dvd.2 hnotX
    exact hcopX.pow_left
  have hfactorMap : qbar.map ρ =
      Polynomial.X ^ r * R.map ρ := by
    rw [hfactorX, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  have hRroot : (R.map ρ).IsRoot b := by
    have heval : b ^ r * (R.map ρ).eval b = 0 := by
      rw [Polynomial.IsRoot, hfactorMap, Polynomial.eval_mul] at hroot
      simpa using hroot
    rw [Polynomial.IsRoot]
    exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero r hb0)
  have hRpos : 0 < R.natDegree := by
    by_contra hnotpos
    have hRdegree : R.natDegree = 0 := Nat.eq_zero_of_not_pos hnotpos
    have hRone : R = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hRmonic hRdegree
    rw [hRone] at hRroot
    simp [Polynomial.IsRoot] at hRroot
  exact
    (hlift.not_irreducible_map hQmonic hXmonic hRmonic
      hfactorX hcoprime (by simpa using hrpos) hRpos) hQirr

theorem MonicResidualCoprimeFactorLifting.irreducible_roots_same_valuation
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    {V : ValuationSubring K} (B : ValuationSubring L)
    [V.valuation.HasExtension B.valuation]
    (hlift : MonicResidualCoprimeFactorLifting V)
    {p : Polynomial K} (hp : Irreducible p)
    (hsplit : (p.map (algebraMap K L)).Splits)
    {α β : L}
    (hα : α ∈ (p.map (algebraMap K L)).roots)
    (hβ : β ∈ (p.map (algebraMap K L)).roots) :
    B.valuation α = B.valuation β := by
  by_contra hαβ
  obtain ⟨Q, hQmonic, hQirr, hconst, ρ, b, hb0, hroot⟩ :=
    exists_mixed_residual_minpoly_of_irreducible_roots_unequal
      V B hp hsplit hα hβ hαβ
  exact hlift.false_of_residue_constant_zero_and_nonzero_root
    hQmonic hQirr hconst ρ hb0 hroot

theorem henselianRing_of_monicResidualCoprimeFactorLifting
    {K : Type u} [Field K] {V : ValuationSubring K}
    (hlift : MonicResidualCoprimeFactorLifting V) :
    HenselianRing V (IsLocalRing.maximalIdeal V) where
  jac := (IsLocalRing.ringJacobson_eq_maximalIdeal V).ge
  is_henselian := by
    intro f hf a0 hroot hsimple
    let fbar : Polynomial (IsLocalRing.ResidueField V) :=
      f.map (IsLocalRing.residue V)
    let abar : IsLocalRing.ResidueField V := IsLocalRing.residue V a0
    let lbar : Polynomial (IsLocalRing.ResidueField V) :=
      Polynomial.X - Polynomial.C abar
    let qbar : Polynomial (IsLocalRing.ResidueField V) := fbar /ₘ lbar
    have hlbar : lbar.Monic := Polynomial.monic_X_sub_C abar
    have hresidual : fbar = lbar * qbar := by
      symm
      exact residual_X_sub_C_mul_divByMonic_eq_map_of_eval_mem hroot
    have hfbar : fbar.Monic := hf.map (IsLocalRing.residue V)
    have hqbar : qbar.Monic :=
      hlbar.of_mul_monic_left (hresidual ▸ hfbar)
    have hcoprime : IsCoprime lbar qbar :=
      isCoprime_residual_X_sub_C_divByMonic_of_simpleRoot_mod hsimple
    rcases hlift hf hlbar hqbar hresidual hcoprime with
      ⟨G, H, hG, _hH, hfactor, hGmap, _hHmap⟩
    have hGdegree : G.natDegree = 1 := by
      calc
        G.natDegree = (G.map (IsLocalRing.residue V)).natDegree :=
          (hG.natDegree_map (IsLocalRing.residue V)).symm
        _ = lbar.natDegree := by rw [hGmap]
        _ = 1 := Polynomial.natDegree_X_sub_C abar
    let a : V := -G.coeff 0
    have hGshape : G = Polynomial.X - Polynomial.C a := by
      rw [hG.eq_X_add_C hGdegree]
      simp [a]
    have haRoot : f.IsRoot a := by
      rw [hfactor, hGshape, Polynomial.IsRoot, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]
    have hcoeffmap :
        IsLocalRing.residue V (G.coeff 0) = -abar := by
      have h := congrArg (fun p => p.coeff 0) hGmap
      simpa [lbar, Polynomial.coeff_map] using h
    have haresidue : IsLocalRing.residue V a = abar := by
      dsimp [a]
      rw [map_neg, hcoeffmap, neg_neg]
    refine ⟨a, haRoot, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change IsLocalRing.residue V (a - a0) = 0
    rw [map_sub, haresidue]
    exact sub_self abar

end DiscreteValuationField

end

end Src_DotTwoTamePort086
