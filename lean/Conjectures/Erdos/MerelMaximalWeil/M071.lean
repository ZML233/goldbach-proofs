import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Topology.Sober
import Conjectures.Erdos.MerelMaximalWeil.M004
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M024
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M058
import Conjectures.Erdos.MerelMaximalWeil.M063

section Src_DotTwoNeronPort126

section

namespace NeronModelInfra

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (range_specGenericFibreInclusion)

theorem exists_nhds_extension_of_isProper_of_smooth
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (η : T) (hηs : t.base η = IsLocalRing.closedPoint R)
    (hgen : ∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) :
    ∃ (U : T.Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ t) f),
      (genericFibreRestrict R K f (U.ι ≫ t) g).1 =
        pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 := by
  classical
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace t
  have : IsNoetherian T := {}
  have : IsReduced T := Smooth.isReduced_of_isReduced_of_isLocallyNoetherian t
  obtain ⟨hdom, hdvr⟩ :=
    AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R t η hηs hgen
  let ξ : T := (T.fromSpecStalk η).base ⟨⊥, Ideal.isPrime_bot⟩
  have hξη : ξ ⤳ η := by
    have : ξ ∈ Set.range (T.fromSpecStalk η).base := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact this
  have hξne : ξ ≠ η := by
    intro h
    have h2 : (T.fromSpecStalk η).base (IsLocalRing.closedPoint (T.presheaf.stalk η)) = η :=
      Scheme.fromSpecStalk_closedPoint
    have h3 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (T.presheaf.stalk η)) =
        IsLocalRing.closedPoint (T.presheaf.stalk η) :=
      (T.fromSpecStalk η).isEmbedding.injective (h.trans h2.symm)
    exact IsDiscreteValuationRing.not_a_field (T.presheaf.stalk η)
      (congrArg PrimeSpectrum.asIdeal h3).symm
  have hξt : t.base ξ ≠ IsLocalRing.closedPoint R := fun h => hξne (hgen ξ hξη h)
  have hcomp : ∀ Z ∈ irreducibleComponents T, η ∈ Z → Z = closure {ξ} := by
    intro Z hZ hηZ
    have hZirr : IsIrreducible Z := hZ.1
    have hZcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    have hz : IsGenericPoint hZirr.genericPoint Z := hZirr.isGenericPoint_genericPoint hZcl
    have hzmem : hZirr.genericPoint ∈ Set.range (T.fromSpecStalk η).base := by
      rw [Scheme.range_fromSpecStalk]; exact hz.specializes hηZ
    obtain ⟨q, hq⟩ := hzmem
    have hξz : ξ ⤳ hZirr.genericPoint := by
      rw [← hq]
      refine Specializes.map ?_ (T.fromSpecStalk η).base.hom.continuous
      exact (PrimeSpectrum.le_iff_specializes _ q).mp (show (⊥ : Ideal
          (T.presheaf.stalk η)) ≤ q.asIdeal from bot_le)
    have h1 : Z ⊆ closure {ξ} := by
      rw [← hz.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hξz))
        isClosed_closure
    exact h1.antisymm (hZ.2 isIrreducible_singleton.closure h1)
  have hZ₀ : irreducibleComponent η ∈ irreducibleComponents T :=
    irreducibleComponent_mem_irreducibleComponents η
  have hZ₀eq : irreducibleComponent η = closure {ξ} := hcomp _ hZ₀ mem_irreducibleComponent
  let U₀ : T.Opens := T.irreducibleComponentOpen (irreducibleComponent η)
  have hηU₀ : η ∈ U₀ := by
    change η ∈ (⋃₀ (irreducibleComponents T \ {irreducibleComponent η}))ᶜ
    rintro ⟨Z, ⟨hZ, hZne⟩, hηZ⟩
    exact hZne ((hcomp Z hZ hηZ).trans hZ₀eq.symm)
  have hξU₀ : ξ ∈ U₀ := hξη.mem_open U₀.2 hηU₀
  have hU₀Z₀ : (U₀ : Set T) ⊆ irreducibleComponent η := by
    rw [← closure_sUnion_irreducibleComponents_sdiff_singleton
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (irreducibleComponent η) hZ₀]
    exact subset_closure
  have hU₀irr : IsIrreducible (U₀ : Set T) :=
    ⟨⟨η, hηU₀⟩, hZ₀.1.2.open_subset U₀.2 hU₀Z₀⟩
  have : IrreducibleSpace U₀.toScheme := Subtype.irreducibleSpace hU₀irr
  have : IsIntegral U₀.toScheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨‹_›, inferInstance⟩
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have hY : ValuativeCriterion.Existence f := by
    have h : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let Ugen : T.Opens := (pullback.fst t (specGenericFibreInclusion R K)).opensRange
  have hmemUgen : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ Ugen := by
    intro x hx
    change x ∈ (pullback.fst t (specGenericFibreInclusion R K)).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst]
    change t.base x ∈ (specGenericFibreInclusion R K).opensRange
    change t.base x ∈ Set.range (specGenericFibreInclusion R K).base
    rw [range_specGenericFibreInclusion R K]
    exact hx
  let D : U₀.toScheme.Opens := U₀.ι ⁻¹ᵁ Ugen
  have hξD : (⟨ξ, hξU₀⟩ : U₀.toScheme) ∈ D := by
    change ξ ∈ Ugen
    exact hmemUgen ξ hξt
  have hDdense : Dense (D : Set U₀.toScheme) := D.2.dense ⟨⟨ξ, hξU₀⟩, hξD⟩
  have hDrange : Set.range (D.ι ≫ U₀.ι).base ⊆
      Set.range (pullback.fst t (specGenericFibreInclusion R K)).base := by
    rintro _ ⟨z, rfl⟩
    rw [← Scheme.Hom.coe_opensRange]
    exact z.2
  let f₀ : U₀.toScheme.PartialMap X :=
    { domain := D
      dense_domain := hDdense
      hom := IsOpenImmersion.lift (pullback.fst t (specGenericFibreInclusion R K)) (D.ι ≫
          U₀.ι) hDrange ≫
        uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K) }
  have hf₀ : f₀.hom ≫ f = f₀.domain.ι ≫ (U₀.ι ≫ t) := by
    change (IsOpenImmersion.lift (pullback.fst t (specGenericFibreInclusion R K)) (D.ι ≫
        U₀.ι) hDrange ≫
        uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)) ≫ f = D.ι ≫ U₀.ι ≫ t
    simp only [Category.assoc]
    have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ uK.2; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [pullback.condition, hra1, ← pullback.condition, IsOpenImmersion.lift_fac_assoc,
      Category.assoc]
  let η' : U₀.toScheme := ⟨η, hηU₀⟩
  have hιη : U₀.ι.base η' = η := rfl
  have : Smooth (U₀.ι ≫ t) := inferInstance
  have hη's : (U₀.ι ≫ t).base η' = IsLocalRing.closedPoint R := by
    change t.base (U₀.ι η') = _
    rw [hιη, hηs]
  have hgen' : ∀ y : U₀.toScheme, y ⤳ η' → (U₀.ι ≫ t).base y = IsLocalRing.closedPoint R →
      y = η' := by
    intro y hy hys
    apply U₀.ι.isOpenEmbedding.injective
    rw [hιη]
    apply hgen
    · rw [← hιη]; exact hy.map U₀.ι.base.hom.continuous
    · exact hys
  obtain ⟨hd', hdvr'⟩ := Smooth.isDiscreteValuationRing_stalk_of_forall_specializes
    R (U₀.ι ≫ t) η' hη's hgen'
  have hx : ValuationRing (U₀.toScheme.presheaf.stalk η') := inferInstance
  have hmem : η' ∈ f₀.toRationalMap.domain :=
    AlgebraicGeometry.Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk
      (U₀.ι ≫ t) f hY f₀ hf₀ η' hx
  let g₀ : U₀.toScheme.PartialMap X := f₀.toRationalMap.toPartialMap
  have hle : D ≤ g₀.domain := f₀.le_domain_toRationalMap
  have hres : U₀.toScheme.homOfLE hle ≫ g₀.hom = f₀.hom := by
    exact f₀.toPartialMap_toRationalMap_restrict
  have : IsDominant (U₀.toScheme.homOfLE hle) :=
      AlgebraicGeometry.Opens.isDominant_homOfLE hDdense hle
  have hg₀ : g₀.hom ≫ f = g₀.domain.ι ≫ U₀.ι ≫ t := by
    apply ext_of_isDominant (U₀.toScheme.homOfLE hle)
    have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hres; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra2); rw [hra2, hf₀, Scheme.homOfLE_ι_assoc]
  let U : T.Opens := U₀.ι ''ᵁ g₀.domain
  have hηU : η ∈ U := ⟨η', hmem, rfl⟩
  have hgU : ((U₀.ι.isoImage g₀.domain).inv ≫ g₀.hom) ≫ f = U.ι ≫ t := by
    rw [Category.assoc, hg₀, Scheme.Hom.isoImage_inv_ι_assoc]
  refine ⟨U, hηU, ⟨(U₀.ι.isoImage g₀.domain).inv ≫ g₀.hom, hgU⟩, ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, genericFibreRestrict_coe_comp_fst]
    have hθrange : Set.range (pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K) ≫ U.ι).base ⊆
        Set.range (D.ι ≫ U₀.ι).base := by
      rintro _ ⟨z, rfl⟩
      have hz : (pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K)).base z ∈
          (pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K)).opensRange := ⟨z, rfl⟩
      rw [Scheme.Hom.opensRange_pullbackFst] at hz
      obtain ⟨x, hx, hxe⟩ := ((pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K)).base z).2
      have hxD : x ∈ D := by
        change U₀.ι.base x ∈ (pullback.fst t (specGenericFibreInclusion R K)).opensRange
        rw [Scheme.Hom.opensRange_pullbackFst]
        exact (congrArg (fun y : T => y ∈ t ⁻¹ᵁ
            (specGenericFibreInclusion R K).opensRange) hxe).mpr hz
      exact ⟨⟨x, hxD⟩, hxe⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : pullback (U.ι ≫ t) (specGenericFibreInclusion R K) ⟶ D.toScheme,
        θ ≫ D.ι ≫ U₀.ι = pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K) ≫ U.ι :=
      ⟨IsOpenImmersion.lift (D.ι ≫ U₀.ι) _ hθrange, IsOpenImmersion.lift_fac _ _ _⟩
    have hA : pullback.fst (U.ι ≫ t) (specGenericFibreInclusion R K) ≫
        (U₀.ι.isoImage g₀.domain).inv =
        θ ≫ U₀.toScheme.homOfLE hle := by
      rw [← cancel_mono (g₀.domain.ι ≫ U₀.ι), Category.assoc, Scheme.Hom.isoImage_inv_ι,
        Category.assoc, Scheme.homOfLE_ι_assoc, hθ]
    have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hA; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra3); rw [hra3, hres]
    change θ ≫ (IsOpenImmersion.lift (pullback.fst t (specGenericFibreInclusion R K)) (D.ι ≫
        U₀.ι) hDrange ≫
        uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)) =
      pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t
          (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)
    rw [← Category.assoc θ]
    congr 1
    rw [← cancel_mono (pullback.fst t (specGenericFibreInclusion R K)), Category.assoc,
      IsOpenImmersion.lift_fac, hθ]
    simp only [pullback.map, pullback.lift_fst]
  · simp only [Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.map]
    rw [uK.2, pullback.lift_snd, Category.comp_id]

end NeronModelInfra
end

section

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (range_specGenericFibreInclusion)

universe u

theorem exists_nhds_extension_of_isIso_stalkMap_imageInc_fst
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK)
        (_he₁ : IsOpenImmersion e₁.1)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (_he₂ : IsIso e₂.1)
    (ξ₁ : ↥Y₁) (_hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (δ : pullback e₁.1 e₂.1 ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁
        (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂
        (specGenericFibreInclusion R K))
    (hopen : IsOpenImmersion δ.toImage)
    (hlocus : Set.range δ.toImage.base =
      {d | f₁.base ((pullback.fst f₁ f₂).base (δ.imageι.base d)) ≠ IsLocalRing.closedPoint R})
    (η : ↥δ.image) (hη₁ : (pullback.fst f₁ f₂).base (δ.imageι.base η) = ξ₁)
    (hiso : IsIso ((δ.imageι ≫ pullback.fst f₁ f₂).stalkMap η)) :
    ∃ (U : Y₁.Opens) (_ : ξ₁ ∈ U) (u : SchemeHomOver (U.ι ≫ f₁) f₂),
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).1 ≫ e₂.1 =
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).1 ≫ e₁.1 := by
  obtain ⟨_, _, hlft₁, _⟩ := hf₁
  obtain ⟨_, _, hlft₂, _⟩ := hf₂
  set p₁ := pullback.fst f₁ f₂ with hp₁
  set p₂ := pullback.snd f₁ f₂ with hp₂
  set F := δ.imageι ≫ p₁ with hF
  have : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  have : LocallyOfFiniteType F := by rw [hF]; infer_instance
  obtain ⟨W, hηW, hWimm⟩ :=
    AlgebraicGeometry.exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType F η
  set j := W.ι ≫ F with hj
  have hover : (j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₂) ≫ f₂ = j.opensRange.ι ≫ f₁ := by
    rw [Category.assoc, Category.assoc, Category.assoc, hp₂, ← pullback.condition, ← hp₁,
      ← Category.assoc δ.imageι, ← hF, ← Category.assoc W.ι, ← hj, ← Category.assoc,
      Scheme.Hom.isoOpensRange_inv_comp]
  have hover' : j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₂ ≫ f₂ = j.opensRange.ι ≫ f₁ := by
    simpa only [Category.assoc] using hover
  have hjU : j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₁ = j.opensRange.ι := by
    rw [← hF, ← hj, Scheme.Hom.isoOpensRange_inv_comp]
  refine ⟨j.opensRange, ⟨⟨η, hηW⟩, ?_⟩, ⟨j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₂, hover⟩, ?_⟩
  · change (W.ι ≫ δ.imageι ≫ p₁).base ⟨η, hηW⟩ = ξ₁
    exact hη₁
  set θ : pullback (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ⟶ δ.image :=
    pullback.fst (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ≫ j.isoOpensRange.inv ≫
        W.ι with hθ
  have hθF : θ ≫ δ.imageι ≫ p₁ = pullback.fst (j.opensRange.ι ≫ f₁)
      (specGenericFibreInclusion R K) ≫ j.opensRange.ι := by
    rw [hθ]; simp only [Category.assoc]; rw [hjU]
  have hθrange : Set.range θ.base ⊆ Set.range δ.toImage.base := by
    rintro _ ⟨q, rfl⟩
    rw [hlocus]
    change f₁.base (p₁.base (δ.imageι.base (θ.base q))) ≠ IsLocalRing.closedPoint R
    have hq : f₁.base (p₁.base (δ.imageι.base (θ.base q))) =
        (specGenericFibreInclusion R K).base ((pullback.snd (j.opensRange.ι ≫ f₁)
            (specGenericFibreInclusion R K)).base q) := by
      change (θ ≫ δ.imageι ≫ p₁ ≫ f₁).base q = (pullback.snd (j.opensRange.ι ≫ f₁)
          (specGenericFibreInclusion R K) ≫ (specGenericFibreInclusion R K)).base q
      have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hθF; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra4); rw [hra4, pullback.condition]
    rw [hq]
    exact (range_specGenericFibreInclusion R K).subset ⟨_, rfl⟩
  set θ' := IsOpenImmersion.lift δ.toImage θ hθrange with hθ'
  have hθ'τ : θ' ≫ δ.toImage = θ := IsOpenImmersion.lift_fac _ _ _
  have hθ'δ : θ' ≫ δ = θ ≫ δ.imageι := by
    rw [← hθ'τ, Category.assoc, Scheme.Hom.toImage_imageι]
  have hA : θ' ≫ pullback.fst e₁.1 e₂.1 ≫ pullback.fst f₁ (specGenericFibreInclusion R K) =
      pullback.fst (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ≫ j.opensRange.ι := by
    rw [← hδ₁, ← Category.assoc, hθ'δ, Category.assoc, hθF]
  have hB : θ' ≫ pullback.snd e₁.1 e₂.1 ≫ pullback.fst f₂ (specGenericFibreInclusion R K) =
      pullback.fst (j.opensRange.ι ≫ f₁) (specGenericFibreInclusion R K) ≫ (j.isoOpensRange.inv ≫
          W.ι ≫ δ.imageι ≫ p₂) := by
    rw [← hδ₂, ← Category.assoc, hθ'δ, hθ]; simp only [Category.assoc]
  have E1 : (genericFibreRestrict R K f₁ (j.opensRange.ι ≫ f₁) ⟨j.opensRange.ι, rfl⟩).1 =
      θ' ≫ pullback.fst e₁.1 e₂.1 := by
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst, Category.assoc, hA]
    · rw [genericFibreRestrict_coe_comp_snd, ← cancel_mono (specGenericFibreInclusion R K)]
      simp only [Category.assoc]
      have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hA; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra5); rw [← pullback.condition, ← pullback.condition, hra5]
  have E2 : (genericFibreRestrict R K f₂ (j.opensRange.ι ≫ f₁)
      ⟨j.isoOpensRange.inv ≫ W.ι ≫ δ.imageι ≫ p₂, hover⟩).1 = θ' ≫ pullback.snd e₁.1 e₂.1 := by
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst, Category.assoc, hB]
    · rw [genericFibreRestrict_coe_comp_snd, ← cancel_mono (specGenericFibreInclusion R K)]
      simp only [Category.assoc]
      have hra6 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hB; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra6); rw [← pullback.condition, ← pullback.condition, hra6, hover']
  rw [E1, E2, Category.assoc, Category.assoc, pullback.condition]

end NeronModelInfra
end

section

namespace NeronModelInfra

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (range_specGenericFibreInclusion)

theorem exists_opens_extension_of_forall_nhds_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)))
    (hloc : ∀ η : T, t.base η = IsLocalRing.closedPoint R →
      (∀ y : T, y ⤳ η → t.base y = IsLocalRing.closedPoint R → y = η) →
      ∃ (U : T.Opens) (_ : η ∈ U) (g : SchemeHomOver (U.ι ≫ t) f),
        (genericFibreRestrict R K f (U.ι ≫ t) g).1 =
          pullback.map (U.ι ≫ t) (specGenericFibreInclusion R K) t
              (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1) :
    ∃ (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f),
      (∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) ∧
      (∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
          x.1 ∈ V) ∧
      (genericFibreRestrict R K f (V.ι ≫ t) v).1 =
        pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 := by
  classical
  let Ts := {x : T // t.base x = IsLocalRing.closedPoint R}
  have hS : IsClosed {y : T | t.base y = IsLocalRing.closedPoint R} :=
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      (IsLocalRing.maximalIdeal.isMaximal R)).preimage t.base.hom.continuous
  have : QuasiSober Ts := hS.isClosedEmbedding_subtypeVal.quasiSober
  let ι := Option (irreducibleComponents Ts)
  have hZirr : ∀ Z : irreducibleComponents Ts, IsIrreducible (Z.1 : Set Ts) := fun Z => Z.2.1
  have hZcl : ∀ Z : irreducibleComponents Ts, IsClosed (Z.1 : Set Ts) := fun Z =>
    isClosed_of_mem_irreducibleComponents _ Z.2
  let ηZ : irreducibleComponents Ts → Ts := fun Z => (hZirr Z).genericPoint
  have hηZ : ∀ Z, IsGenericPoint (ηZ Z) (Z.1 : Set Ts) := fun Z =>
    (hZirr Z).isGenericPoint_genericPoint (hZcl Z)
  have hgenZ : ∀ Z : irreducibleComponents Ts, ∀ y : T, y ⤳ (ηZ Z).1 →
      t.base y = IsLocalRing.closedPoint R → y = (ηZ Z).1 := by
    intro Z y hy hys
    let y' : Ts := ⟨y, hys⟩
    have hInducing : Topology.IsInducing (Subtype.val : Ts → T) := ⟨rfl⟩
    have hy' : y' ⤳ ηZ Z := (hInducing.specializes_iff (x := y') (y := ηZ Z)).mp hy
    have h1 : (Z.1 : Set Ts) ⊆ closure {y'} := by
      rw [← (hηZ Z).def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hy'))
        isClosed_closure
    have h2 : closure {y'} ⊆ (Z.1 : Set Ts) := Z.2.2 isIrreducible_singleton.closure h1
    have h3 : IsGenericPoint y' (Z.1 : Set Ts) := isGenericPoint_def.mpr (h2.antisymm h1)
    exact congrArg Subtype.val (h3.eq (hηZ Z))
  choose U_ hηU g_ hg_ using fun Z : irreducibleComponents Ts =>
    hloc (ηZ Z).1 (ηZ Z).2 (hgenZ Z)
  let Ugen : T.Opens := (pullback.fst t (specGenericFibreInclusion R K)).opensRange
  let ggen : SchemeHomOver (Ugen.ι ≫ t) f :=
    ⟨(Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv ≫ uK.1 ≫
        pullback.fst f (specGenericFibreInclusion R K), by
      simp only [Category.assoc]
      have hra7 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ uK.2; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra7); rw [pullback.condition, hra7, ← pullback.condition,
        Scheme.Hom.isoOpensRange_inv_comp_assoc]⟩
  let U : ι → T.Opens := fun i => i.elim Ugen U_
  let g : ∀ i : ι, SchemeHomOver ((U i).ι ≫ t) f := fun i =>
    match i with
    | none => ggen
    | some Z => g_ Z
  let V : T.Opens := ⨆ i, U i
  have hgU : ∀ i, pullback.fst ((U i).ι ≫ t) (specGenericFibreInclusion R K) ≫ (g i).1 =
      pullback.map ((U i).ι ≫ t) (specGenericFibreInclusion R K) t
          (specGenericFibreInclusion R K) (U i).ι (𝟙 _) (𝟙 _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 ≫ pullback.fst f
            (specGenericFibreInclusion R K) := by
    intro i
    cases i with
    | none =>
      have hnone : pullback.fst (Ugen.ι ≫ t) (specGenericFibreInclusion R K) ≫
          (Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv =
          pullback.map (Ugen.ι ≫ t) (specGenericFibreInclusion R K) t
              (specGenericFibreInclusion R K) Ugen.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) := by
        rw [← cancel_mono (pullback.fst t (specGenericFibreInclusion R K))]
        simp only [Category.assoc, pullback.map, pullback.lift_fst]
        rw [Scheme.Hom.isoOpensRange_inv_comp]
      change pullback.fst (Ugen.ι ≫ t) (specGenericFibreInclusion R K) ≫
          ((Scheme.Hom.isoOpensRange (pullback.fst t (specGenericFibreInclusion R K))).inv ≫
              uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K)) = _
      have hra8 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hnone; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra8); rw [hra8]
      rfl
    | some Z =>
      change pullback.fst ((U_ Z).ι ≫ t) (specGenericFibreInclusion R K) ≫ (g_ Z).1 =
        pullback.map ((U_ Z).ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) (U_ Z).ι (𝟙 _) (𝟙 _) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1 ≫ pullback.fst f
              (specGenericFibreInclusion R K)
      rw [← genericFibreRestrict_coe_comp_fst (R := R) (K := K) f ((U_ Z).ι ≫ t) (g_ Z), hg_ Z,
        Category.assoc]
  let 𝒰 : V.toScheme.OpenCover := Scheme.Opens.iSupOpenCover U
  let jU (i : ι) : (U i).toScheme ⟶ V.toScheme := T.homOfLE (le_iSup U i)
  have (i : ι) : IsOpenImmersion (jU i) :=
    inferInstanceAs (IsOpenImmersion (T.homOfLE (le_iSup U i)))
  have hUι : ∀ k : ι, jU k ≫ (⨆ i, U i).ι = (U k).ι := fun k => Scheme.homOfLE_ι T (le_iSup U k)
  have hcompat : ∀ i j : ι, pullback.fst (jU i) (jU j) ≫ (g i).1 =
      pullback.snd (jU i) (jU j) ≫ (g j).1 := by
    intro i j
    let p : pullback (jU i) (jU j) ⟶ Spec (CommRingCat.of R) :=
      pullback.fst (jU i) (jU j) ≫ (U i).ι ≫ t
    have h12 : pullback.fst (jU i) (jU j) ≫ (U i).ι = pullback.snd (jU i) (jU j) ≫ (U j).ι := by
      rw [← hUι i, ← hUι j, pullback.condition_assoc]
    have hp₂ : pullback.snd (jU i) (jU j) ≫ (U j).ι ≫ t = p := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun k => k ≫ t) h12.symm).trans (Category.assoc _ _ _))
    have : Smooth p := inferInstance
    let a : SchemeHomOver p f := ⟨pullback.fst _ _ ≫ (g i).1, by
      rw [Category.assoc]; exact congrArg (fun h => pullback.fst (jU i) (jU j) ≫ h) (g i).2⟩
    let b : SchemeHomOver p f := ⟨pullback.snd _ _ ≫ (g j).1, by
      rw [Category.assoc]; exact (congrArg (fun h => pullback.snd (jU i) (jU j) ≫ h)
          (g j).2).trans hp₂⟩
    suffices hab : a = b from congrArg Subtype.val hab
    apply NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R K f p
    apply Subtype.ext
    apply pullback.hom_ext
    · simp only [genericFibreRestrict_coe_comp_fst]
      have key : ∀ (k : ι) (q : pullback (jU i) (jU j) ⟶ (U k).toScheme) (hq : q ≫ (U k).ι ≫
          t = p),
          pullback.fst p (specGenericFibreInclusion R K) ≫ q ≫ (g k).1 =
            pullback.lift (pullback.fst p (specGenericFibreInclusion R K) ≫ q ≫ (U k).ι)
                (pullback.snd p (specGenericFibreInclusion R K))
              (by rw [Category.assoc, Category.assoc, hq, pullback.condition]) ≫
                uK.1 ≫ pullback.fst f (specGenericFibreInclusion R K) := by
        intro k q hq
        have hm : pullback.fst p (specGenericFibreInclusion R K) ≫ q = pullback.map p
            (specGenericFibreInclusion R K) ((U k).ι ≫ t) (specGenericFibreInclusion R K) q
            (𝟙 _) (𝟙 _)
            (by rw [Category.comp_id, hq]) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              pullback.fst ((U k).ι ≫ t) (specGenericFibreInclusion R K) := by
          simp only [pullback.map, pullback.lift_fst]
        rw [← Category.assoc (pullback.fst p (specGenericFibreInclusion R K)), hm,
            Category.assoc, hgU k]
        simp only [← Category.assoc]
        congr 2
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
        · simp only [Category.assoc, pullback.map, pullback.lift_snd,
            Category.comp_id]
      change pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.fst (jU i) (jU j) ≫
          (g i).1 =
        pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.snd (jU i) (jU j) ≫ (g j).1
      refine (key i (pullback.fst _ _) rfl).trans ?_
      refine Eq.trans ?_ (key j (pullback.snd _ _) hp₂).symm
      have h12' : pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.fst (jU i) (jU j) ≫
          (U i).ι =
          pullback.fst p (specGenericFibreInclusion R K) ≫ pullback.snd (jU i) (jU j) ≫
              (U j).ι := by rw [h12]
      congr 2
    · simp only [genericFibreRestrict_coe_comp_snd]
  let v : V.toScheme ⟶ X := 𝒰.glueMorphisms (fun i => (g i).1) hcompat
  have hv : ∀ i : ι, jU i ≫ v = (g i).1 := fun i => 𝒰.ι_glueMorphisms _ _ i
  have hvf : v ≫ f = V.ι ≫ t := by
    apply 𝒰.hom_ext
    intro i
    change ι at i
    change jU i ≫ v ≫ f = jU i ≫ V.ι ≫ t
    have hra9 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ (hv i); (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra9); rw [hra9]
    refine ((g i).2).trans ?_
    change (U i).ι ≫ t = T.homOfLE (le_iSup U i) ≫ (⨆ i, U i).ι ≫ t
    rw [Scheme.homOfLE_ι_assoc]
  refine ⟨V, ⟨v, hvf⟩, ?_, ?_, ?_⟩
  · intro x hx
    have : x ∈ U none := by
      change x ∈ (pullback.fst t (specGenericFibreInclusion R K)).opensRange
      rw [Scheme.Hom.opensRange_pullbackFst]
      change t.base x ∈ (specGenericFibreInclusion R K).opensRange
      change t.base x ∈ Set.range (specGenericFibreInclusion R K).base
      rw [range_specGenericFibreInclusion R K]
      exact hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨none, this⟩
  · intro Z hZ
    exact ⟨ηZ ⟨Z, hZ⟩, (hηZ ⟨Z, hZ⟩).mem, TopologicalSpace.Opens.mem_iSup.mpr ⟨some ⟨Z, hZ⟩,
        hηU ⟨Z, hZ⟩⟩⟩
  · apply pullback.hom_ext
    · simp only [genericFibreRestrict_coe_comp_fst]
      have hrange : Set.range (pullback.fst (V.ι ≫ t)
          (specGenericFibreInclusion R K)).base ⊆ Set.range (jU none).base := by
        rintro _ ⟨z, rfl⟩
        have hz : (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base z ∈ Set.range
            (pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base :=
          ⟨z, rfl⟩
        rw [IsOpenImmersion.range_pullbackFst] at hz
        have h1 : Set.range (jU none).base = ((V.ι ⁻¹ᵁ (U none) : V.toScheme.Opens) : Set V) := by
          change Set.range (T.homOfLE (le_iSup U none)).base = _
          rw [← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE]
        rw [h1]
        change V.ι.base ((pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K)).base z) ∈
            (pullback.fst t (specGenericFibreInclusion R K)).opensRange
        rw [Scheme.Hom.opensRange_pullbackFst]
        exact hz
      let l := IsOpenImmersion.lift (jU none) (pullback.fst (V.ι ≫ t)
          (specGenericFibreInclusion R K)) hrange
      have hl : l ≫ jU none = pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K) :=
          IsOpenImmersion.lift_fac _ _ _
      have hkey : l ≫ (Scheme.Hom.isoOpensRange (pullback.fst t
          (specGenericFibreInclusion R K))).inv =
          pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t
              (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
            ((Category.comp_id _).trans (Category.id_comp _).symm) := by
        apply (cancel_mono (pullback.fst t (specGenericFibreInclusion R K))).mp
        calc
          _ = l ≫ Ugen.ι := (Category.assoc _ _ _).trans
            (congrArg (l ≫ ·) (Scheme.Hom.isoOpensRange_inv_comp _))
          _ = (l ≫ jU none) ≫ V.ι :=
            (congrArg (l ≫ ·) (hUι none).symm).trans (Category.assoc _ _ _).symm
          _ = pullback.fst (V.ι ≫ t) (specGenericFibreInclusion R K) ≫ V.ι :=
            congrArg (· ≫ V.ι) hl
          _ = _ := (pullback.lift_fst _ _ _).symm
      rw [← hl, Category.assoc, hv none]
      change l ≫ ((Scheme.Hom.isoOpensRange (pullback.fst t
          (specGenericFibreInclusion R K))).inv ≫ uK.1 ≫ pullback.fst f
          (specGenericFibreInclusion R K)) = _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun h => h ≫ uK.1 ≫ pullback.fst f
          (specGenericFibreInclusion R K)) hkey).trans (Category.assoc _ _ _).symm)
    · simp only [Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.map]
      rw [uK.2, pullback.lift_snd, Category.comp_id]

end NeronModelInfra
end

section

namespace NeronModelInfra

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (range_specGenericFibreInclusion)

theorem exists_opens_extension_of_isProper_of_smooth
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] [QuasiCompact t]
    (uK : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃ (V : T.Opens) (v : SchemeHomOver (V.ι ≫ t) f),
      (∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) ∧
      (∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
          x.1 ∈ V) ∧
      (genericFibreRestrict R K f (V.ι ≫ t) v).1 =
        pullback.map (V.ι ≫ t) (specGenericFibreInclusion R K) t
            (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ uK.1  := by
  apply exists_opens_extension_of_forall_nhds_extension R K f t uK
  intro η hηs hgen
  exact exists_nhds_extension_of_isProper_of_smooth R K f t uK η hηs hgen

end NeronModelInfra
end

end Src_DotTwoNeronPort126

section Src_DotTwoNeronPort163

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal

local instance presheafSectionsModule {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule

noncomputable section

namespace AlgebraicGeometry
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r1 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r2 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r3 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

namespace PullbackTensorSections

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local instance : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint

local instance : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint

end PullbackTensorSections
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
end ProofImplementation

noncomputable section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r3_s2d3 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection.AlgebraicGeometry
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection.AlgebraicGeometry.Scheme
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection.AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance s2dAnon4 : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint
local instance s2dAnon5 : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint
abbrev AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.adj (Z : Scheme.{u})
  : Modules.sheafify Z ⊣
    SheafOfModules.toPMod Z.sheaf.obj Z.ringCatSheaf.property :=
  SheafOfModules.sheafifyAdj Z.sheaf.obj Z.ringCatSheaf.property

end

section ProofImplementation
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r3_s2d6 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace PullbackTensorSections
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance s2dAnon7 : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint
local instance s2dAnon8 : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint
end PullbackTensorSections
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.PullbackTensorSections
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r4 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace PullbackTensorSections
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance s2rAnon5 : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint
local instance s2rAnon6 : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint

abbrev ι (Z : Scheme.{u}) : Z.Modules ⥤ Z.PresheafOfModules :=
  SheafOfModules.toPMod Z.sheaf.obj Z.ringCatSheaf.property

end PullbackTensorSections
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
end ProofImplementation

noncomputable section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.PullbackTensorSections
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r4_s2d9 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection.AlgebraicGeometry
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection.AlgebraicGeometry.Scheme
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection.AlgebraicGeometry.Scheme.Modules
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection.AlgebraicGeometry.Scheme.Modules.PullbackTensorSections
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance s2rAnon5_s2d10 : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint
local instance s2rAnon6_s2d11 : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint
abbrev AlgebraicGeometry.Scheme.Modules.PullbackTensorSections.pf :
  X.PresheafOfModules ⥤ Y.PresheafOfModules :=
  PresheafOfModules.PullbackMonoidal.pf (TopologicalSpace.Opens.map f.base)
  (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

end

section ProofImplementation
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.PullbackTensorSections
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r4_s2d12 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace PullbackTensorSections
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance s2rAnon5_s2d13 : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint
local instance s2rAnon6_s2d14 : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint
end PullbackTensorSections
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.PullbackTensorSections
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r7 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace PullbackTensorSections
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance s2rAnon8 : (PresheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint
local instance s2rAnon9 : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Modules.pullbackPushforwardAdjunction f).isRightAdjoint

local instance : (pf f).LaxMonoidal :=
  PresheafOfModules.pushforward_laxMonoidal
    (F := TopologicalSpace.Opens.map f.base) (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

abbrev adj₀ : pullback₀ f ⊣ pf f := PresheafOfModules.PullbackMonoidal.adj
  (TopologicalSpace.Opens.map f.base)
  (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

abbrev e : Modules.sheafify Y ⋙ Modules.pullback f ≅ pullback₀ f ⋙ Modules.sheafify X :=
  SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom

def pb₀Section (P : Y.PresheafOfModules) (V : Y.Opens) (s : P.obj (op V)) :
    ((pullback₀ f).obj P).obj (op (f ⁻¹ᵁ V)) :=
  ((adj₀ f).unit.app P).app (op V) s

def shUnit {Z : Scheme.{u}} (A : Z.PresheafOfModules) (W : Z.Opens) (a : A.obj (op W)) :
    Γ((Modules.sheafify Z).obj A, W) :=
  ((adj Z).unit.app A).app (op W) a

lemma sheafify_map_app_shUnit {Z : Scheme.{u}} {A A' : Z.PresheafOfModules} (g : A ⟶ A') (W :
  Z.Opens)
    (z : A.obj (op W)) :
    Scheme.Modules.Hom.app ((Modules.sheafify Z).map g) W (shUnit A W z) = shUnit A' W (g.app (op
      W) z) := by
  have h := (adj Z).unit.naturality g
  exact ((congrArg (fun zq => zq.app (op W) z) h.symm) :)

lemma counit_app_shUnit (L : Y.Modules) (V : Y.Opens) (s : Γ(L, V)) :
    Scheme.Modules.Hom.app ((adj Y).counit.app L) V (shUnit ((ι Y).obj L) V s) = s := by
  have h := (adj Y).right_triangle_components L
  exact ((congrArg (fun zq => zq.app (op V) s) h) :)

lemma homEquiv_symm_app_pb₀Section {A : Y.PresheafOfModules} {B : X.PresheafOfModules}
    (k : A ⟶ (pf f).obj B) (V : Y.Opens) (z : A.obj (op V)) :
    (((adj₀ f).homEquiv A B).symm k).app (op (f ⁻¹ᵁ V)) (pb₀Section f A V z) =
      (k.app (op V) z : B.obj (op (f ⁻¹ᵁ V))) := by
  have h1 := (adj₀ f).homEquiv_unit (X := A) (Y := B) (f := ((adj₀ f).homEquiv A B).symm k)
  have h := (((adj₀ f).homEquiv A B).apply_symm_apply k).symm.trans h1
  exact ((congrArg (fun zq => zq.app (op V) z) h.symm) :)

lemma e_hom_app_pullbackLocalSection (P : Y.PresheafOfModules) (V : Y.Opens) (s : P.obj (op V)) :
    Scheme.Modules.Hom.app ((e f).hom.app P) (f ⁻¹ᵁ V) (pullbackLocalSection f (shUnit P V s)) =
      shUnit ((pullback₀ f).obj P) (f ⁻¹ᵁ V) (pb₀Section f P V s) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).comp
      (SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom))
    ((PresheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom.hom).comp
      (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj))) P
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at h
  exact ((congrArg (fun zq => zq.app (op V) s) h) :)

lemma e_inv_app_shUnit (P : Y.PresheafOfModules) (V : Y.Opens) (s : P.obj (op V)) :
    Scheme.Modules.Hom.app ((e f).inv.app P) (f ⁻¹ᵁ V) (shUnit ((pullback₀ f).obj P) (f ⁻¹ᵁ V)
      (pb₀Section f P V s)) =
      pullbackLocalSection f (shUnit P V s) := by
  rw [← e_hom_app_pullbackLocalSection]
  change Scheme.Modules.Hom.app ((e f).hom.app P ≫ (e f).inv.app P) (f ⁻¹ᵁ V) _ = _
  rw [Iso.hom_inv_id_app]
  rfl

lemma pb₀_δ_eq (P Q : Y.PresheafOfModules) :
    δ (pullback₀ f) P Q = ((adj₀ f).homEquiv _ _).symm
      (((adj₀ f).unit.app P ⊗ₘ (adj₀ f).unit.app Q) ≫ μ (pf f) _ _) := by
  exact Adjunction.leftAdjointOplaxMonoidal_δ (adj₀ f) P Q

lemma pb₀_δ_app_pb₀Section_tmul (P Q : Y.PresheafOfModules) (V : Y.Opens) (x : P.obj (op V)) (y :
  Q.obj (op V)) :
    (δ (pullback₀ f) P Q).app (op (f ⁻¹ᵁ V)) (pb₀Section f (P ⊗ Q) V (x ⊗ₜ[Γ(Y, V)] y)) =
      (pb₀Section f P V x ⊗ₜ[Γ(X, f ⁻¹ᵁ V)] pb₀Section f Q V y :
        TensorProduct (Γ(X, f ⁻¹ᵁ V))
          (((pullback₀ f).obj P).obj (op (f ⁻¹ᵁ V)))
          (((pullback₀ f).obj Q).obj (op (f ⁻¹ᵁ V)))) := by
  rw [pb₀_δ_eq]
  refine (homEquiv_symm_app_pb₀Section f
    (((adj₀ f).unit.app P ⊗ₘ (adj₀ f).unit.app Q) ≫ μ (pf f) _ _) V (x ⊗ₜ[Γ(Y, V)] y)).trans ?_
  change (μ (pf f) ((pullback₀ f).obj P) ((pullback₀ f).obj Q)).app (op V)
    ((((adj₀ f).unit.app P ⊗ₘ (adj₀ f).unit.app Q)).app (op V) (x ⊗ₜ[Γ(Y, V)] y)) = _
  erw [PresheafOfModules.PullbackMonoidal.tensorHom_app_tmul]
  erw [PresheafOfModules.PullbackMonoidal.pf_μ_app_tmul]
  rfl

lemma sheafify_δ_app_shUnit_tmul (A B : X.PresheafOfModules) (W : X.Opens) (a : A.obj (op W)) (b :
  B.obj (op W)) :
    (δ (Modules.sheafify X) A B).app W (shUnit (A ⊗ B) W (a ⊗ₜ[Γ(X, W)] b)) =
      Modules.tensorSections (L := (Modules.sheafify X).obj A) (M := (Modules.sheafify X).obj B)
        (shUnit A W a) (shUnit B W b) := by
  have h := Modules.sheafify_mu_app_tensorSections A B a b
  have h2 := (congrArg (fun zq => zq.app W
    (Modules.tensorSections (L := (Modules.sheafify X).obj A) (M := (Modules.sheafify X).obj B)
      (shUnit A W a) (shUnit B W b))) (Functor.Monoidal.μ_δ (Modules.sheafify X) A B))
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h2
  change (δ (Modules.sheafify X) A B).app W ((μ (Modules.sheafify X) A B).app W _) = _ at h2
  erw [h] at h2
  exact h2

lemma e_hom_app_tensor_comp_δ (P Q : Y.PresheafOfModules) :
    (e f).hom.app (P ⊗ Q) ≫ δ (pullback₀ f ⋙ Modules.sheafify X) P Q =
      δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q ≫ ((e f).hom.app P ⊗ₘ (e f).hom.app Q) := by
  have : MorphismProperty.ContainsIdentities (C := Y.PresheafOfModules)
      (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj) :=
    MorphismProperty.ContainsIdentities.inverseImage
      (P := (Opens.grothendieckTopology Y).W (A := AddCommGrpCat.{u}))
      (PresheafOfModules.toPresheaf (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
  let := SheafOfModules.presheafW_isMonoidal
    (J := Opens.grothendieckTopology Y) Y.sheaf.obj Y.ringCatSheaf.property
  have hmon : NatTrans.IsMonoidal (F₁ := Modules.sheafify Y ⋙ Modules.pullback f)
      (F₂ := pullback₀ f ⋙ Modules.sheafify X) (e f).hom :=
    Localization.Monoidal.lifting_isMonoidal (Modules.sheafify Y)
      (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj)
      (Modules.pullback f) (pullback₀ f ⋙ Modules.sheafify X)
  have T := hmon.tensor P Q
  calc (e f).hom.app (P ⊗ Q) ≫ δ (pullback₀ f ⋙ Modules.sheafify X) P Q
      = (δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q ≫ μ (Modules.sheafify Y ⋙ Modules.pullback
        f) P Q) ≫
          (e f).hom.app (P ⊗ Q) ≫ δ (pullback₀ f ⋙ Modules.sheafify X) P Q := by
        rw [Functor.Monoidal.δ_μ, Category.id_comp]
    _ = δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q ≫
          (((e f).hom.app P ⊗ₘ (e f).hom.app Q) ≫ μ (pullback₀ f ⋙ Modules.sheafify X) P Q) ≫
            δ (pullback₀ f ⋙ Modules.sheafify X) P Q := by
        rw [← T]; simp only [Category.assoc]
    _ = δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q ≫ ((e f).hom.app P ⊗ₘ (e f).hom.app Q) := by
        rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

def cmpIso (L M : Y.Modules) : (Modules.sheafify Y).obj ((ι Y).obj L ⊗ (ι Y).obj M) ≅ L ⊗ M :=
  (Functor.Monoidal.μIso (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M)).symm ≪≫
    (SheafOfModules.sheafifyCounitIso Y.sheaf.obj Y.ringCatSheaf.property L ⊗ᵢ
      SheafOfModules.sheafifyCounitIso Y.sheaf.obj Y.ringCatSheaf.property M)

lemma cmpIso_hom (L M : Y.Modules) :
    (cmpIso L M).hom = δ (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M) ≫
      ((adj Y).counit.app L ⊗ₘ (adj Y).counit.app M) := rfl

lemma tensorSections_eq (L M : Y.Modules) (V : Y.Opens) (s : Γ(L, V)) (t : Γ(M, V)) :
    Modules.tensorSections s t = Scheme.Modules.Hom.app (cmpIso L M).hom V
      (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op
        V)))) := rfl

lemma δ_sheafify_comp_pullback_eq (P Q : Y.PresheafOfModules) :
    δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q =
      (e f).hom.app (P ⊗ Q) ≫
        ((Modules.sheafify X).map (δ (pullback₀ f) P Q) ≫
          δ (Modules.sheafify X) ((pullback₀ f).obj P) ((pullback₀ f).obj Q)) ≫
        ((e f).inv.app P ⊗ₘ (e f).inv.app Q) := by
  rw [← Functor.OplaxMonoidal.comp_δ, ← Category.assoc, e_hom_app_tensor_comp_δ, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
    MonoidalCategory.id_tensorHom_id, Category.comp_id]

lemma δ_sheafify_comp_pullback_app_shUnit_tmul (P Q : Y.PresheafOfModules) (V : Y.Opens)
    (x : P.obj (op V)) (y : Q.obj (op V)) :
    Scheme.Modules.Hom.app (δ (Modules.sheafify Y ⋙ Modules.pullback f) P Q) (f ⁻¹ᵁ V)
      (pullbackLocalSection f (shUnit (P ⊗ Q) V (x ⊗ₜ[Γ(Y, V)] y))) =
      Modules.tensorSections (pullbackLocalSection f (shUnit P V x))
        (pullbackLocalSection f (shUnit Q V y)) := by
  let invTensor : Γ((Modules.sheafify X).obj ((pullback₀ f).obj P) ⊗
      (Modules.sheafify X).obj ((pullback₀ f).obj Q), f ⁻¹ᵁ V) →
      Γ((Modules.pullback f).obj ((Modules.sheafify Y).obj P) ⊗
        (Modules.pullback f).obj ((Modules.sheafify Y).obj Q), f ⁻¹ᵁ V) :=
    Scheme.Modules.Hom.app ((e f).inv.app P ⊗ₘ (e f).inv.app Q) (f ⁻¹ᵁ V)
  let shDelta : Γ((Modules.sheafify X).obj ((pullback₀ f).obj P ⊗ (pullback₀ f).obj Q), f ⁻¹ᵁ V) →
      Γ((Modules.sheafify X).obj ((pullback₀ f).obj P) ⊗
        (Modules.sheafify X).obj ((pullback₀ f).obj Q), f ⁻¹ᵁ V) :=
    Scheme.Modules.Hom.app (δ (Modules.sheafify X) ((pullback₀ f).obj P) ((pullback₀ f).obj Q)) (f
      ⁻¹ᵁ V)
  let shMap : Γ((Modules.sheafify X).obj ((pullback₀ f).obj (P ⊗ Q)), f ⁻¹ᵁ V) →
      Γ((Modules.sheafify X).obj ((pullback₀ f).obj P ⊗ (pullback₀ f).obj Q), f ⁻¹ᵁ V) :=
    Scheme.Modules.Hom.app ((Modules.sheafify X).map (δ (pullback₀ f) P Q)) (f ⁻¹ᵁ V)
  have hE := e_hom_app_pullbackLocalSection f (P ⊗ Q) V (x ⊗ₜ[Γ(Y, V)] y)
  have hMap := sheafify_map_app_shUnit (δ (pullback₀ f) P Q) (f ⁻¹ᵁ V)
    (pb₀Section f (P ⊗ Q) V (x ⊗ₜ[Γ(Y, V)] y))
  have hPB := pb₀_δ_app_pb₀Section_tmul f P Q V x y
  have hDelta := sheafify_δ_app_shUnit_tmul ((pullback₀ f).obj P) ((pullback₀ f).obj Q)
    (f ⁻¹ᵁ V) (pb₀Section f P V x) (pb₀Section f Q V y)
  have hInv := Modules.tensorHom_app_tensorSections ((e f).inv.app P) ((e f).inv.app Q)
    (shUnit ((pullback₀ f).obj P) (f ⁻¹ᵁ V) (pb₀Section f P V x))
    (shUnit ((pullback₀ f).obj Q) (f ⁻¹ᵁ V) (pb₀Section f Q V y))
  rw [δ_sheafify_comp_pullback_eq]
  change invTensor (shDelta (shMap (Scheme.Modules.Hom.app ((e f).hom.app (P ⊗ Q))
    (f ⁻¹ᵁ V) (pullbackLocalSection f (shUnit (P ⊗ Q) V (x ⊗ₜ[Γ(Y, V)] y)))))) = _
  refine (congrArg (fun z => invTensor (shDelta (shMap z))) hE).trans ?_
  refine (congrArg (fun z => invTensor (shDelta z)) hMap).trans ?_
  refine (congrArg (fun z => invTensor (shDelta (shUnit ((pullback₀ f).obj P ⊗
    (pullback₀ f).obj Q) (f ⁻¹ᵁ V) z))) hPB).trans ?_
  refine (congrArg invTensor hDelta).trans ?_
  refine hInv.trans ?_
  exact congrArg₂ (fun a : Γ((Modules.pullback f).obj ((Modules.sheafify Y).obj P), f ⁻¹ᵁ V) =>
      fun b : Γ((Modules.pullback f).obj ((Modules.sheafify Y).obj Q), f ⁻¹ᵁ V) =>
        Modules.tensorSections a b)
    (e_inv_app_shUnit f P V x) (e_inv_app_shUnit f Q V y)

theorem pullbackTensorObjIso_hom_app_pullbackLocalSection_tensorSections (L M : Y.Modules) (V :
  Y.Opens)
    (s : Γ(L, V)) (t : Γ(M, V)) :
    ((pullbackTensorObjIso f L M).hom.app (f ⁻¹ᵁ V)) (pullbackLocalSection f
      (Modules.tensorSections s t)) =
      Modules.tensorSections (pullbackLocalSection f s) (pullbackLocalSection f t) := by
  have hnat := Functor.OplaxMonoidal.δ_natural (Modules.pullback f)
    ((adj Y).counit.app L) ((adj Y).counit.app M)
  have key := δ_sheafify_comp_pullback_app_shUnit_tmul f ((ι Y).obj L) ((ι Y).obj M) V s t
  calc ((pullbackTensorObjIso f L M).hom.app (f ⁻¹ᵁ V)) (pullbackLocalSection f
    (Modules.tensorSections s t))
      = Scheme.Modules.Hom.app (δ (Modules.pullback f) L M) (f ⁻¹ᵁ V)
          (Scheme.Modules.Hom.app ((Modules.pullback f).map ((adj Y).counit.app L ⊗ₘ (adj
            Y).counit.app M))
              (f ⁻¹ᵁ V)
            (Scheme.Modules.Hom.app ((Modules.pullback f).map
                (δ (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M))) (f ⁻¹ᵁ V)
              (pullbackLocalSection f (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V
                ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V))))))) := by
        rw [tensorSections_eq, cmpIso_hom]
        have a1 := pullbackLocalSection_app f ((adj Y).counit.app L ⊗ₘ (adj Y).counit.app M)
          (Scheme.Modules.Hom.app (δ (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M)) V
            (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V
              ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V)))))
        have a2 := pullbackLocalSection_app f (δ (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M))
          (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V
            ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V))))
        change (pullbackTensorObjIso f L M).hom.app (f ⁻¹ᵁ V) (pullbackLocalSection f
          (Scheme.Modules.Hom.app ((adj Y).counit.app L ⊗ₘ (adj Y).counit.app M) V
            (Scheme.Modules.Hom.app (δ (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M)) V
              (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V
                ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V))))))) = _
        refine (congrArg (fun w => (pullbackTensorObjIso f L M).hom.app (f ⁻¹ᵁ V) w)
          (a1.trans (congrArg (fun w => Scheme.Modules.Hom.app
            ((Modules.pullback f).map ((adj Y).counit.app L ⊗ₘ (adj Y).counit.app M)) (f ⁻¹ᵁ V) w)
              a2))).trans ?_
        rfl
    _ = Scheme.Modules.Hom.app ((Modules.pullback f).map ((adj Y).counit.app L) ⊗ₘ
            (Modules.pullback f).map ((adj Y).counit.app M)) (f ⁻¹ᵁ V)
          (Scheme.Modules.Hom.app (δ (Modules.pullback f) _ _) (f ⁻¹ᵁ V)
            (Scheme.Modules.Hom.app ((Modules.pullback f).map
                (δ (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M))) (f ⁻¹ᵁ V)
              (pullbackLocalSection f (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V
                ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V))))))) :=
        ((congrArg (fun zq => zq.app (f ⁻¹ᵁ V) (Scheme.Modules.Hom.app ((Modules.pullback f).map
                (δ (Modules.sheafify Y) ((ι Y).obj L) ((ι Y).obj M))) (f ⁻¹ᵁ V)
              (pullbackLocalSection f (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V
                ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V))))))) hnat.symm) :)
    _ = Scheme.Modules.Hom.app ((Modules.pullback f).map ((adj Y).counit.app L) ⊗ₘ
            (Modules.pullback f).map ((adj Y).counit.app M)) (f ⁻¹ᵁ V)
          (Scheme.Modules.Hom.app (δ (Modules.sheafify Y ⋙ Modules.pullback f) ((ι Y).obj L) ((ι
            Y).obj M))
              (f ⁻¹ᵁ V)
            (pullbackLocalSection f (shUnit ((ι Y).obj L ⊗ (ι Y).obj M) V
              ((s : L.val.obj (op V)) ⊗ₜ[Γ(Y, V)] (t : M.val.obj (op V)))))) := by
        rw [Functor.OplaxMonoidal.comp_δ]
        rfl
    _ = Scheme.Modules.Hom.app ((Modules.pullback f).map ((adj Y).counit.app L) ⊗ₘ
            (Modules.pullback f).map ((adj Y).counit.app M)) (f ⁻¹ᵁ V)
          (Modules.tensorSections (pullbackLocalSection f (shUnit ((ι Y).obj L) V s))
            (pullbackLocalSection f (shUnit ((ι Y).obj M) V t))) := by rw [key]
    _ = Modules.tensorSections (pullbackLocalSection f s) (pullbackLocalSection f t) := by
        erw [Modules.tensorHom_app_tensorSections]
        have hL := (pullbackLocalSection_app f ((adj Y).counit.app L)
          (shUnit ((ι Y).obj L) V s)).symm.trans
            (congrArg (pullbackLocalSection f) (counit_app_shUnit L V s))
        have hM := (pullbackLocalSection_app f ((adj Y).counit.app M)
          (shUnit ((ι Y).obj M) V t)).symm.trans
            (congrArg (pullbackLocalSection f) (counit_app_shUnit M V t))
        exact congrArg₂ (fun a : Γ((Modules.pullback f).obj L, f ⁻¹ᵁ V) =>
          fun b : Γ((Modules.pullback f).obj M, f ⁻¹ᵁ V) => Modules.tensorSections a b) hL hM

end PullbackTensorSections
end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r10 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

end Modules
end Scheme
end AlgebraicGeometry
end
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r11 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
noncomputable section

end

end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
end ProofImplementation

section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Sheaves
open AlgebraicCurves.Geometry.Sheaves.Proofs
open AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r11_s2d15 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
open AlgebraicGeometry AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  AlgebraicGeometry.Scheme.Modules in
theorem AlgebraicGeometry.Scheme.Modules.pullbackTensorObjIso_hom_app_pullbackLocalSection
  {X Y : AlgebraicGeometry.Scheme.{u}} (φ : X ⟶ Y) {L M : Y.Modules} {U : Y.Opens}
    (s : Γ(L, U)) (t : Γ(M, U)) :
    (AlgebraicGeometry.Scheme.Modules.pullbackTensorObjIso φ L M).hom.app (φ ⁻¹ᵁ U)
        (AlgebraicGeometry.Scheme.Modules.pullbackLocalSection φ
          (AlgebraicGeometry.Scheme.Modules.tensorSections s t)) =
      AlgebraicGeometry.Scheme.Modules.tensorSections
        (AlgebraicGeometry.Scheme.Modules.pullbackLocalSection φ s)
        (AlgebraicGeometry.Scheme.Modules.pullbackLocalSection φ t) :=
  PullbackTensorSections.pullbackTensorObjIso_hom_app_pullbackLocalSection_tensorSections φ L M U s
    t

end

section ProofImplementation
section
open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TensorProduct
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.OplaxMonoidal
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
namespace Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
universe u
local instance presheafSectionsModule_s2r11_s2d16 {Z : Scheme.{u}}
    (P : Z.PresheafOfModules) (U : Z.Opens) :
    Module Γ(Z, U) (P.obj (op U)) := (P.obj (op U)).isModule
end Scheme_Modules_pullbackTensorObjIso_hom_app_pullbackLocalSection
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end
namespace AlgebraicCurves
namespace Geometry
namespace Sheaves
namespace Proofs
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
end ProofImplementation

end Src_DotTwoNeronPort163

section Src_DotTwoNeronPort217

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Sheaves.Proofs
namespace OModulePresheaf_exists_basicOpen_sections_free_of_isIntegral

universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

noncomputable section

section
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace GenericFreenessAux

theorem support_vanishingIdeal' {V : Scheme.{u}} (Z : Closeds V) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z :=
  SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)

end AlgebraicGeometry.OModulePresheaf.GenericFreenessAux
end

section

open CategoryTheory
open TopologicalSpace
open Opposite

namespace AlgebraicGeometry
namespace OModulePresheaf
open OModulePresheaf
namespace GenericFreenessAux

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

theorem eq_zero_of_res_basicOpen_eq_zero {F : OModulePresheaf π} (hF : F.IsQuasicoherent)
    (U : V.affineOpens) {ι : Type*} [Finite ι] (h : ι → Γ(V, U.1))
    (hcov : U.1 ≤ ⨆ j, V.basicOpen (h j)) (x : F.obj U.1)
    (hx : ∀ j, F.res (V.basicOpen_le (h j)) x = 0) : x = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  choose n hn using fun j => (hF U (h j)).2 x (hx j)
  have hspan : Ideal.span (Set.range fun j => (h j) ^ (n j + 1)) = ⊤ := by
    rw [← U.2.self_le_iSup_basicOpen_iff]
    exact (hcov.trans (iSup_mono fun j =>
        (V.basicOpen_pow (h j) (n j).succ_pos).ge)).trans
      (iSup_le fun j => le_iSup_of_le ⟨_, j, rfl⟩ le_rfl)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : Γ(V, U.1)) ∈ Ideal.span _ from hspan ▸ Submodule.mem_top)
  calc x = (1 : Γ(V, U.1)) • x := (one_smul _ x).symm
    _ = (∑ j, c j * (h j) ^ (n j + 1)) • x := by rw [hc]
    _ = ∑ j, c j • ((h j) ^ (n j + 1) • x) := by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    _ = 0 := Finset.sum_eq_zero fun j _ => by
        rw [pow_succ', mul_smul, hn j, smul_zero, smul_zero]

end AlgebraicGeometry.OModulePresheaf.GenericFreenessAux

end

end

end OModulePresheaf_exists_basicOpen_sections_free_of_isIntegral
end Proofs
end Sheaves
end Cohomology
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Sheaves AlgebraicCurves.Cohomology.Sheaves.Proofs AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_exists_basicOpen_sections_free_of_isIntegral
universe u
open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite
open AlgebraicCurves.Cohomology.Sheaves.Proofs in
open AlgebraicGeometry.OModulePresheaf
  OModulePresheaf_exists_basicOpen_sections_free_of_isIntegral.AlgebraicGeometry.OModulePresheaf
  AlgebraicGeometry.OModulePresheaf.GenericFreenessAux in
theorem AlgebraicGeometry.OModulePresheaf.exists_basicOpen_sections_free_of_isIntegral
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    {Z₀ : TopologicalSpace.Closeds V} (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (H : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hc : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsCoherent)
    (hq : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsQuasicoherent) :
    ∃ (U₀ : V.affineOpens) (f : Γ(V, U₀.1)), ((V.basicOpen f : Set V) ∩ Z₀).Nonempty ∧
      ∃ (r : ℕ) (y : Fin r → H.obj ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ⁻¹ᵁ U₀.1)),
        ∀ (W : V.Opens) (hW : W ≤ V.basicOpen f), IsAffineOpen W →
          Function.Bijective (fun m : Fin r →
              Γ((Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme,
                (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ⁻¹ᵁ W) =>
            (∑ i, m i • H.res ((TopologicalSpace.Opens.map
                (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base).monotone
                  (hW.trans (V.basicOpen_le f))) (y i) :
              H.obj ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ⁻¹ᵁ W))) := by
  let Z₀S := (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme
  let iZ := (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
  let G : OModulePresheaf π := OModulePresheaf.pushforward π iZ H
  let O : OModulePresheaf π := OModulePresheaf.pushforwardUnit π iZ
  have := hint
  have : IsProper (iZ ≫ π) := inferInstance
  have hOq : O.IsQuasicoherent := isQuasicoherent_pushforwardUnit iZ
  have hZ₀_ne := hZ₀
  change ∃ (U₀ : V.affineOpens) (f : Γ(V, U₀.1)),
      ((V.basicOpen f : Set V) ∩ Z₀).Nonempty ∧
      ∃ (r : ℕ) (y : Fin r → H.obj (iZ ⁻¹ᵁ U₀.1)),
        ∀ (W : V.Opens) (hW : W ≤ V.basicOpen f), IsAffineOpen W →
          Function.Bijective (fun m : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W) =>
            (∑ i, m i • H.res ((Opens.map iZ.base).monotone
              (hW.trans (V.basicOpen_le f))) (y i) : H.obj (iZ ⁻¹ᵁ W)))
  have hrange : Set.range iZ.base = (Z₀ : Set V) :=
    (Scheme.IdealSheafData.range_subschemeι _).trans
      (congrArg SetLike.coe (support_vanishingIdeal' Z₀))
  obtain ⟨z₀, hz₀⟩ := hZ₀_ne
  obtain ⟨z₀', hz₀'⟩ := (Set.ext_iff.mp hrange z₀).mpr hz₀
  obtain ⟨U₀o, hU₀mem, hz₀U₀, -⟩ := (Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens)
    (show z₀ ∈ (⊤ : V.Opens) from trivial)
  refine ⟨⟨U₀o, hU₀mem⟩, ?_⟩
  set U₀ : V.affineOpens := ⟨U₀o, hU₀mem⟩
  have hZU₀aff : IsAffineOpen (iZ ⁻¹ᵁ U₀.1) := U₀.2.preimage iZ
  have : Nonempty (iZ ⁻¹ᵁ U₀.1) :=
    ⟨⟨z₀', show iZ.base z₀' ∈ U₀.1 from hz₀'.symm ▸ hz₀U₀⟩⟩
  let A := Γ(Z₀S, iZ ⁻¹ᵁ U₀.1)
  let M := H.obj (iZ ⁻¹ᵁ U₀.1)
  have hAdom : IsDomain A := IsIntegral.component_integral _
  have : IsNoetherian Z₀S := LocallyOfFiniteType.isNoetherian (iZ ≫ π)
  have : IsLocallyNoetherian Z₀S := inferInstance
  have hAnoeth : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian ⟨iZ ⁻¹ᵁ U₀.1, hZU₀aff⟩
  let : Module Γ(V, U₀.1) M := Module.compHom _ (iZ.appLE U₀.1 (iZ ⁻¹ᵁ U₀.1) le_rfl).hom
  have hMfin : Module.Finite A M := by
    obtain ⟨s, hs⟩ : (⊤ : Submodule Γ(V, U₀.1) M).FG := (hc U₀).fg_top
    refine ⟨⟨s, top_unique fun x _ => Submodule.span_induction
      (p := fun a _ => a ∈ Submodule.span A (↑s : Set M))
      (fun a ha => Submodule.subset_span ha) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun c a _ ha => Submodule.smul_mem _ ((iZ.appLE U₀.1 _ le_rfl).hom c) ha)
      (hs ▸ (Submodule.mem_top : x ∈ ⊤))⟩⟩
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite _ _
  have : Module.Finite (FractionRing A) (LocalizedModule (nonZeroDivisors A) M) :=
    Module.Finite.of_isLocalizedModule (Rₚ := FractionRing A)
      (nonZeroDivisors A) (LocalizedModule.mkLinearMap (nonZeroDivisors A) M)
  have : Module.Free (FractionRing A) (LocalizedModule (nonZeroDivisors A) M) :=
    Module.free_of_finite_type_torsion_free'
  obtain ⟨g, hg_nzd, hfree, hrank⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers
      (R := A) (M := M) (nonZeroDivisors A)
      (LocalizedModule.mkLinearMap (nonZeroDivisors A) M) (FractionRing A)
  set r := Module.finrank (FractionRing A) (LocalizedModule (nonZeroDivisors A) M)
  have hg_ne : g ≠ 0 := nonZeroDivisors.ne_zero hg_nzd
  obtain ⟨f, hf⟩ := iZ.app_surjective U₀.1 U₀.2 g
  refine ⟨f, ?_, r, ?_⟩
  · have hbo : iZ ⁻¹ᵁ V.basicOpen f = Z₀S.basicOpen g :=
      (Scheme.preimage_basicOpen iZ f).trans (by rw [hf])
    have hgne : (Z₀S.basicOpen g : Set Z₀S).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      exact fun he => hg_ne ((basicOpen_eq_bot_iff g).mp (SetLike.ext' he))
    rw [← hrange, ← Set.image_preimage_eq_inter_range]
    exact Set.image_nonempty.mpr
      (show (iZ ⁻¹ᵁ V.basicOpen f : Set Z₀S).Nonempty from hbo ▸ hgne)
  have : Module.Finite (Localization (.powers g)) (LocalizedModule (.powers g) M) :=
    Module.Finite.of_isLocalizedModule (Rₚ := Localization (.powers g))
      (.powers g) (LocalizedModule.mkLinearMap _ M)
  have : Nontrivial (Localization (.powers g)) :=
    (IsLocalization.injective (M := .powers g) (Localization (.powers g))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hg_ne)).nontrivial
  let b' := Module.finBasisOfFinrankEq (Localization (.powers g))
    (LocalizedModule (.powers g) M) hrank
  choose ys hys using fun i => IsLocalizedModule.surj (.powers g)
    (LocalizedModule.mkLinearMap (.powers g) M) (b' i)
  let y : Fin r → M := fun i => (ys i).1
  let bY := b'.isUnitSMul fun i => IsLocalization.map_units (M := .powers g) _ (ys i).2
  have hbY_apply : ∀ i, bY i = LocalizedModule.mkLinearMap (.powers g) M (y i) := fun i =>
    (b'.isUnitSMul_apply _ i).trans ((algebraMap_smul (Localization (.powers g))
      ((ys i).2 : A) (b' i)).trans (hys i))
  refine ⟨y, fun W hW hWaff => ?_⟩
  have hWU₀ : W ≤ U₀.1 := hW.trans (V.basicOpen_le f)
  let ψW : ∀ ⦃W'⦄, W' ≤ U₀.1 → (Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W')) → H.obj (iZ ⁻¹ᵁ W') :=
    fun W' hW' m => ∑ i, m i • H.res ((Opens.map iZ.base).monotone hW') (y i)
  have hψnat : ∀ ⦃W₁ W₂⦄ (h12 : W₁ ≤ W₂) (h2U : W₂ ≤ U₀.1) (m),
      H.res ((Opens.map iZ.base).monotone h12) (ψW h2U m)
        = ψW (h12.trans h2U) (fun i => (Z₀S.presheaf.map
            (homOfLE ((Opens.map iZ.base).monotone h12)).op).hom (m i)) :=
    fun W₁ W₂ h12 h2U m => (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ =>
      (H.res_smul _ _ _).trans
        (congrArg _ (LinearMap.congr_fun (H.res_comp _ _).symm (y i))))
  choose f' hf'le hf'mem using
    fun p : W => U₀.2.exists_basicOpen_le (V := W) p (hWU₀ p.2)
  obtain ⟨t, ht⟩ := hWaff.isCompact.elim_finite_subcover
    (fun p : W => (V.basicOpen (f' p) : Set V)) (fun p => (V.basicOpen (f' p)).2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hf'mem ⟨x, hx⟩⟩)
  let f'' : t → Γ(V, W) := fun p => (V.presheaf.map (homOfLE hWU₀).op).hom (f' p.1)
  have hDeq : ∀ p : t, V.basicOpen (f'' p) = V.basicOpen (f' p.1) := fun p =>
    (Scheme.basicOpen_res _ _ _).trans (inf_eq_right.mpr (hf'le p.1))
  have hcov : W ≤ ⨆ p : t, V.basicOpen (f'' p) := fun x hx => by
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Opens.mem_iSup.mpr ⟨⟨p, hp⟩, (hDeq ⟨p, hp⟩).symm ▸ hxp⟩
  have hψbasic : ∀ p : t,
      Function.Bijective (ψW ((V.basicOpen_le (f'' p)).trans hWU₀)) := fun p => by
    obtain ⟨hGs, hGa⟩ := hq U₀ (f' p.1)
    let hp : A := (iZ.app U₀.1).hom (f' p.1)
    have hpow : ∀ n (w : M), ((f' p.1 : Γ(V, U₀.1)) ^ n) • (show G.obj U₀.1 from w)
        = (hp ^ n : A) • w := fun n w => by
      change (iZ.appLE U₀.1 _ le_rfl).hom (f' p.1 ^ n) • w = _
      rw [map_pow, Scheme.Hom.appLE_eq_app]
    have hbo₀ : iZ ⁻¹ᵁ V.basicOpen (f' p.1) = Z₀S.basicOpen hp :=
      Scheme.preimage_basicOpen iZ (f' p.1)
    have hle_g : Z₀S.basicOpen hp ≤ Z₀S.basicOpen g := hbo₀.ge.trans
      (((Opens.map iZ.base).monotone ((hf'le p.1).trans hW)).trans
        ((Scheme.preimage_basicOpen iZ f).trans (congrArg Z₀S.basicOpen hf)).le)
    suffices ∀ (Wz) (hWz : Wz ≤ iZ ⁻¹ᵁ U₀.1), Wz = Z₀S.basicOpen hp →
        Function.Bijective (fun m : Fin r → Γ(Z₀S, Wz) =>
          (∑ i, m i • H.res hWz (y i) : H.obj Wz)) from
      this _ _ ((congrArg (iZ ⁻¹ᵁ ·) (hDeq p)).trans hbo₀)
    rintro _ hWz rfl
    have := hZU₀aff.isLocalization_basicOpen hp
    let : Module A (H.obj (Z₀S.basicOpen hp)) :=
      Module.compHom _ (algebraMap A Γ(Z₀S, Z₀S.basicOpen hp))
    have : IsScalarTower A Γ(Z₀S, Z₀S.basicOpen hp) (H.obj (Z₀S.basicOpen hp)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let Hres : M →ₗ[A] H.obj (Z₀S.basicOpen hp) :=
      { toFun := H.res hWz, map_add' := map_add _, map_smul' := H.res_smul hWz }
    have hres_fac : ∀ w, Hres w = H.res hbo₀.ge (G.res (V.basicOpen_le (f' p.1)) w) :=
      fun w => LinearMap.congr_fun (H.res_comp hbo₀.ge _) w
    have hge_le : ∀ z, H.res hbo₀.ge (H.res hbo₀.le z) = z := fun z =>
      (LinearMap.congr_fun (H.res_comp hbo₀.ge hbo₀.le).symm z).trans
        (LinearMap.congr_fun (H.res_refl _) z)
    have hle_ge : ∀ z, H.res hbo₀.le (H.res hbo₀.ge z) = z := fun z =>
      (LinearMap.congr_fun (H.res_comp hbo₀.le hbo₀.ge).symm z).trans
        (LinearMap.congr_fun (H.res_refl _) z)
    have : IsLocalizedModule (.powers hp) Hres := by
      refine ⟨fun s => (IsLocalization.map_units (M := .powers hp)
          Γ(Z₀S, Z₀S.basicOpen hp) s).map (Algebra.lsmul A _ _), fun z => ?_, fun hz => ?_⟩
      · obtain ⟨n, w, hw⟩ := hGs (H.res hbo₀.le z)
        refine ⟨⟨w, hp ^ n, n, rfl⟩, ((hres_fac w).trans ((congrArg _ hw).trans
          ((H.res_smul hbo₀.ge _ _).trans ?_))).symm⟩
        refine (congrArg₂ (· • · : Γ(Z₀S, Z₀S.basicOpen hp) → _ → _) ?_ (hge_le z) :)
        change (Z₀S.presheaf.map (homOfLE hbo₀.ge).op).hom
            ((iZ.appLE (V.basicOpen (f' p.1)) _ le_rfl).hom
              ((V.presheaf.map (homOfLE (V.basicOpen_le (f' p.1))).op).hom (f' p.1 ^ n)))
          = algebraMap A Γ(Z₀S, Z₀S.basicOpen hp) (hp ^ n)
        rw [← CommRingCat.comp_apply (f := V.presheaf.map _), Scheme.Hom.map_appLE,
          ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, map_pow, map_pow]
        rfl
      · obtain ⟨n, hn⟩ := hGa _ ((hle_ge _).symm.trans ((congrArg (H.res hbo₀.le)
          ((hres_fac _).symm.trans ((map_sub Hres _ _).trans (sub_eq_zero.mpr hz)))).trans
            (map_zero _)))
        exact ⟨⟨hp ^ n, n, rfl⟩,
          sub_eq_zero.mp ((smul_sub _ _ _).symm.trans ((hpow n _).symm.trans hn))⟩
    have hgB : IsUnit (algebraMap A Γ(Z₀S, Z₀S.basicOpen hp) g) := by
      have := hZU₀aff.isLocalization_basicOpen g
      change IsUnit ((Z₀S.presheaf.map (homOfLE (Z₀S.basicOpen_le hp)).op).hom g)
      rw [show (homOfLE (Z₀S.basicOpen_le hp) : (Z₀S.basicOpen hp : Z₀S.Opens) ⟶ _)
          = homOfLE hle_g ≫ homOfLE (Z₀S.basicOpen_le g) from (homOfLE_comp _ _).symm,
        op_comp, Functor.map_comp, CommRingCat.comp_apply]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Γ(Z₀S, Z₀S.basicOpen g)) g).map _
    have hψBlin : ∀ (b : Γ(Z₀S, Z₀S.basicOpen hp)) m,
        (fun m : Fin r → _ => ∑ i, m i • H.res hWz (y i)) (b • m)
          = b • (fun m => ∑ i, m i • H.res hWz (y i)) m := fun b m =>
      (Finset.sum_congr rfl fun i _ => show (b * m i) • H.res hWz (y i) = _ from
        mul_smul _ _ _).trans Finset.smul_sum.symm
    refine ⟨fun m₁ m₂ hm => funext fun i => ?_, fun z => ?_⟩
    · obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers hp) (m₁ - m₂)
      choose a ha using hs
      have hψ0 : (∑ j, (m₁ - m₂) j • H.res hWz (y j)) = 0 :=
        (Finset.sum_congr rfl fun j _ => sub_smul (m₁ j) (m₂ j) _).trans
          ((Finset.sum_sub_distrib ..).trans (sub_eq_zero.mpr hm))
      have h0 : Hres (∑ i, a i • y i) = 0 := by
        rw [map_sum]
        refine Eq.trans (Finset.sum_congr rfl fun j _ => (Hres.map_smul (a j) (y j)).trans
          (show (algebraMap A Γ(Z₀S, Z₀S.basicOpen hp) (a j)) • H.res hWz (y j)
              = algebraMap A Γ(Z₀S, Z₀S.basicOpen hp) (↑s : A)
                • (m₁ - m₂) j • H.res hWz (y j) by
            rw [ha j]; exact mul_smul _ _ _)) ?_
        rw [← Finset.smul_sum, hψ0, smul_zero]
      obtain ⟨⟨c, hc'⟩, hc⟩ := (IsLocalizedModule.eq_iff_exists (.powers hp) Hres).mp
        (h0.trans (map_zero Hres).symm)
      have hbY0 : ∀ j, algebraMap A (Localization (.powers g)) (c * a j) = 0 := fun j =>
        linearIndependent_iff'.mp bY.linearIndependent Finset.univ _
          ((Finset.sum_congr rfl fun j _ => (algebraMap_smul (Localization (.powers g))
              (c * a j) (bY j)).trans ((mul_smul c (a j) (bY j)).trans
                (congrArg (c • ·) ((hbY_apply j).symm ▸
                  (LocalizedModule.mkLinearMap (.powers g) M).map_smul (a j) (y j) |>.symm))))
            |>.trans (by rw [← Finset.smul_sum, ← map_sum, ← map_smul,
              show (c : A) • ∑ j, a j • y j = 0 from
                (Submonoid.smul_def _ _).symm.trans (hc.trans (smul_zero _)), map_zero]))
          j (Finset.mem_univ _)
      obtain ⟨⟨_, l, rfl⟩, hd⟩ :=
        (IsLocalization.map_eq_zero_iff (.powers g) (Localization (.powers g)) _).mp (hbY0 i)
      refine sub_eq_zero.mp ((((hgB.pow l).mul (IsLocalization.map_units (M := .powers hp)
        Γ(Z₀S, Z₀S.basicOpen hp) ⟨c, hc'⟩)).mul (IsLocalization.map_units (M := .powers hp)
          _ s)).mul_left_cancel (Eq.trans ?_ (mul_zero _).symm))
      rw [mul_assoc _ _ (m₁ i - m₂ i), ← map_pow,
        show algebraMap A Γ(Z₀S, Z₀S.basicOpen hp) (↑s : A) * (m₁ i - m₂ i)
          = algebraMap A _ (a i) from
            (Algebra.smul_def _ _).symm.trans ((Submonoid.smul_def _ _).symm.trans (ha i).symm),
        ← map_mul, ← map_mul, show g ^ l * c * a i = (0 : A) from
          (mul_assoc _ _ _).trans hd, map_zero]
    · obtain ⟨⟨w, s⟩, hw⟩ := IsLocalizedModule.surj (.powers hp) Hres z
      obtain ⟨c, hcc⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers g)
        (fun i => bY.repr (LocalizedModule.mkLinearMap (.powers g) M w) i)
      choose a ha using hcc
      have hmk_eq : LocalizedModule.mkLinearMap (.powers g) M ((c : A) • w)
          = LocalizedModule.mkLinearMap (.powers g) M (∑ j, a j • y j) := by
        rw [map_smul, map_sum]
        refine (congrArg ((c : A) • ·) (bY.sum_repr _).symm).trans
          (Finset.smul_sum.trans (Finset.sum_congr rfl fun j _ => ?_))
        rw [← algebraMap_smul (Localization (.powers g)) (c : A), smul_smul,
          show algebraMap A _ (↑c : A) * bY.repr _ j = algebraMap A _ (a j) from
            (Algebra.smul_def _ _).symm.trans ((Submonoid.smul_def c _).symm.trans (ha j).symm),
          algebraMap_smul, hbY_apply, ← map_smul]
      obtain ⟨d, hd⟩ :=
        (IsLocalizedModule.eq_iff_exists (.powers g) (LocalizedModule.mkLinearMap _ M)).mp
          hmk_eq
      obtain ⟨k, hck⟩ := c.2; obtain ⟨l, hdl⟩ := d.2
      have hu : IsUnit (algebraMap A Γ(Z₀S, Z₀S.basicOpen hp)
          ((d : A) * (c : A) * (s : A))) := by
        rw [map_mul, map_mul, ← hdl, ← hck, map_pow, map_pow]
        exact ((hgB.pow l).mul (hgB.pow k)).mul (IsLocalization.map_units (M := .powers hp) _ s)
      refine ⟨fun i => ↑hu.unit⁻¹ * algebraMap A _ ((d : A) * a i), (hψBlin _ _).trans ?_⟩
      have hSumEq : (∑ j, ((d : A) * a j) • y j) = ((d : A) * (c : A)) • w :=
        (Finset.sum_congr rfl fun j _ => mul_smul _ _ _).trans (Finset.smul_sum.symm.trans
          (((Submonoid.smul_def d _).symm.trans hd.symm).trans
            ((Submonoid.smul_def d _).trans (smul_smul _ _ _))))
      have key : (∑ j, (algebraMap A (Z₀S.presheaf.obj (op (Z₀S.basicOpen hp))) ((d : A) * a j))
          • H.res hWz (y j))
            = algebraMap A (Z₀S.presheaf.obj (op (Z₀S.basicOpen hp))) ((d : A) * (c : A) * (s :
              A)) • z :=
        (Finset.sum_congr rfl fun j _ => (Hres.map_smul ((d : A) * a j) (y j)).symm).trans
          ((map_sum Hres _ _).symm.trans (by
            rw [hSumEq, Hres.map_smul, ← hw, Submonoid.smul_def, smul_smul]; rfl))
      change (↑hu.unit⁻¹ : Γ(Z₀S, Z₀S.basicOpen hp)) • (∑ j, (algebraMap A _ ((d : A) * a j))
        • H.res hWz (y j)) = z
      rw [key, ← mul_smul, hu.val_inv_mul, one_smul]
  refine ⟨fun m₁ m₂ hm => funext fun i => sub_eq_zero.mp ?_, fun x => ?_⟩
  · refine GenericFreenessAux.eq_zero_of_res_basicOpen_eq_zero hOq ⟨W, hWaff⟩ f'' hcov (m₁ i - m₂
    i) fun p => ?_
    have hm0 := (hψbasic p).1 ((hψnat (V.basicOpen_le (f'' p)) hWU₀ m₁).symm.trans
      ((congrArg (H.res _) hm).trans (hψnat (V.basicOpen_le (f'' p)) hWU₀ m₂)))
    exact (map_sub (O.res (V.basicOpen_le (f'' p))) (m₁ i) (m₂ i)).trans
      (sub_eq_zero.mpr (congrFun hm0 i))
  · let x' : G.obj W := x
    have hψΓlin : ∀ (b : Γ(V, W)) (m : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W)),
        ψW hWU₀ ((iZ.appLE W _ le_rfl).hom b • m)
          = (iZ.appLE W _ le_rfl).hom b • ψW hWU₀ m :=
      fun b m => (Finset.sum_congr rfl fun i _ => mul_smul _ _ _).trans Finset.smul_sum.symm
    have hOrq := isQuasicoherent_pow r hOq
    have step : ∀ p : t, ∃ (Np : ℕ) (m' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W)),
        ((f'' p) ^ Np : Γ(V, W)) • x' = ψW hWU₀ m' := fun p => by
      obtain ⟨mp, hmp⟩ := (hψbasic p).2
        (H.res ((Opens.map iZ.base).monotone (V.basicOpen_le (f'' p))) x)
      obtain ⟨np, mp'₀, hmp'⟩ := (hOrq ⟨W, hWaff⟩ (f'' p)).1 mp
      let mp' : Fin r → Γ(Z₀S, iZ ⁻¹ᵁ W) := mp'₀
      let ψWmp' : G.obj W := ψW hWU₀ mp'
      obtain ⟨kp, hkp⟩ := (hq ⟨W, hWaff⟩ (f'' p)).2
        (ψWmp' - ((f'' p : Γ(V, W)) ^ np) • x') (by
          refine (map_sub (G.res (V.basicOpen_le (f'' p))) _ _).trans (sub_eq_zero.mpr ?_)
          refine ((hψnat (V.basicOpen_le (f'' p)) hWU₀ mp').trans ?_).trans
            (G.res_smul (V.basicOpen_le (f'' p)) _ x).symm
          refine (congrArg (ψW ((V.basicOpen_le (f'' p)).trans hWU₀))
            (funext fun i => congrFun hmp' i)).trans ?_
          exact ((Finset.sum_congr rfl fun i _ => mul_smul _ _ _).trans
            Finset.smul_sum.symm).trans (congrArg _ hmp))
      refine ⟨kp + np, (iZ.appLE W _ le_rfl).hom ((f'' p) ^ kp) • mp',
        (?_ : _ = (f'' p ^ kp : Γ(V, W)) • ψWmp').trans (hψΓlin (f'' p ^ kp) mp').symm⟩
      rw [pow_add, mul_smul]
      exact (sub_eq_zero.mp ((smul_sub _ _ _).symm.trans hkp)).symm
    choose N m' hm' using step
    have hspan : Ideal.span (Set.range fun p : t => (f'' p) ^ (N p + 1)) = ⊤ := by
      rw [← hWaff.self_le_iSup_basicOpen_iff]
      exact (hcov.trans (iSup_mono fun p => (V.basicOpen_pow (f'' p) (N p).succ_pos).ge)).trans
        (iSup_le fun p => le_iSup_of_le ⟨_, p, rfl⟩ le_rfl)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
      (show (1 : Γ(V, W)) ∈ Ideal.span _ from hspan ▸ Submodule.mem_top)
    refine ⟨∑ p, (iZ.appLE W _ le_rfl).hom (c p * f'' p) • m' p,
      ((Finset.sum_congr rfl fun i _ =>
        (congrArg (fun a => a • H.res ((Opens.map iZ.base).monotone hWU₀) (y i))
          (Finset.sum_apply i Finset.univ
            (fun p : t => (iZ.appLE W (iZ ⁻¹ᵁ W) le_rfl).hom (c p * f'' p) • m' p))).trans
          Finset.sum_smul).trans
        Finset.sum_comm).trans ?_⟩
    refine (Finset.sum_congr rfl fun p _ => (hψΓlin (c p * f'' p) (m' p)).trans
        (show (c p * f'' p : Γ(V, W)) • (show G.obj W from ψW hWU₀ (m' p))
          = (c p * (f'' p) ^ (N p + 1)) • x' from by
          rw [← hm' p, smul_smul, mul_assoc, ← pow_succ'])).trans ?_
    exact (Finset.sum_smul (x := x')).symm.trans (hc ▸ one_smul _ x')
end
end ProofImplementation

end Src_DotTwoNeronPort217

section Src_DotTwoTamePort082

noncomputable section

open Polynomial
open UniqueFactorizationMonoid

namespace AlgebraicNumberTheory
namespace Valuations

open ValuationTheory.Valuations

universe u

open ValuationTheory.DiscreteValuationField.Valuation
  (integralClosure_mem_valuationSubring_of_hasExtension) in

theorem monic_splits_in_extension_valuationSubring
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (F : Polynomial V) (hFmonic : F.Monic)
    (hsplit : (F.map ((algebraMap K L).comp V.subtype)).Splits) :
    (F.map (valuationSubringMapOfHasExtension V W hW)).Splits := by
  let ιVW : V →+* W := valuationSubringMapOfHasExtension V W hW
  let FW : Polynomial W := F.map ιVW
  have hmap : FW.map W.subtype =
      F.map ((algebraMap K L).comp V.subtype) := by
    ext i
    simp only [FW, Polynomial.coeff_map, Function.comp_apply,
      RingHom.coe_comp, ιVW]
    rfl
  have hsplit_map : (FW.map W.subtype).Splits := by
    rw [hmap]
    exact hsplit
  apply Polynomial.Splits.of_splits_map_of_injective W.subtype_injective hsplit_map
  intro α hα
  have hαroot : (F.map ((algebraMap K L).comp V.subtype)).eval α = 0 := by
    rw [← hmap]
    exact (Polynomial.mem_roots
      ((Polynomial.map_ne_zero_iff W.subtype_injective).2
        (hFmonic.map ιVW).ne_zero)).1 hα
  have hαint : IsIntegral V α := by
    refine ⟨F, hFmonic, ?_⟩
    have hVL : (algebraMap V L) =
        (algebraMap K L).comp V.subtype := by
      ext x
      rfl
    rw [hVL]
    rw [Polynomial.eval_map] at hαroot
    exact hαroot
  have hαmem : α ∈ W := by
    have hαint' : IsIntegral V.valuation.valuationSubring α := by
      rw [ValuationSubring.valuationSubring_valuation]
      exact hαint
    have hz : α ∈ W.valuation.valuationSubring :=
      integralClosure_mem_valuationSubring_of_hasExtension
        (L := L) V.valuation W.valuation ⟨α, hαint'⟩
    simpa [ValuationSubring.valuationSubring_valuation] using hz
  exact ⟨⟨α, hαmem⟩, rfl⟩

theorem monic_eq_prod_monic_irreducible_map_factors
    {K : Type*} [Field K] (V : ValuationSubring K)
    (f : Polynomial V) (hf : f.Monic) :
    ∃ factors : Multiset (Polynomial V),
      (∀ Q ∈ factors, Q.Monic ∧ Irreducible (Q.map V.subtype)) ∧
        factors.prod = f := by
  classical
  let fk : Polynomial K := f.map V.subtype
  let S : Multiset (Polynomial K) := normalizedFactors fk
  have hfk : fk.Monic := hf.map V.subtype
  have hlift : ∀ q : Polynomial K, q ∈ S →
      ∃ Q : Polynomial V, Q.Monic ∧ Q.map V.subtype = q := by
    intro q hq
    have hqdata := (Polynomial.mem_normalizedFactors_iff hfk.ne_zero).1 hq
    obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd
      (K := K) hf hqdata.2.2
    have hAlgebraMap : algebraMap V K = V.subtype := by
      ext x
      exact V.algebraMap_apply x
    have hQmap : Q.map V.subtype = q := by
      simpa [hAlgebraMap, hqdata.2.1] using hQ
    have hQmonic : Q.Monic := by
      apply (V.subtype_injective.monic_map_iff).2
      rw [hQmap]
      exact hqdata.2.1
    exact ⟨Q, hQmonic, hQmap⟩
  choose lift hlift_monic hlift_map using hlift
  let factors : Multiset (Polynomial V) :=
    S.attach.map (fun q => lift q.1 q.2)
  have hfactors : ∀ Q ∈ factors,
      Q.Monic ∧ Irreducible (Q.map V.subtype) := by
    intro Q hQ
    rcases Multiset.mem_map.mp hQ with ⟨q, hq, rfl⟩
    have hqmem : q.1 ∈ S := q.2
    refine ⟨hlift_monic q.1 hqmem, ?_⟩
    rw [hlift_map q.1 hqmem]
    exact (Polynomial.mem_normalizedFactors_iff hfk.ne_zero).1 hqmem |>.1
  have hmapFactors : factors.map (Polynomial.map V.subtype) = S := by
    simp [factors, hlift_map]
  have hSprod : S.prod = fk := by
    have hprod := Polynomial.leadingCoeff_mul_prod_normalizedFactors fk
    simpa [S, hfk.leadingCoeff] using hprod
  refine ⟨factors, hfactors, ?_⟩
  apply Polynomial.map_injective V.subtype V.subtype_injective
  rw [Polynomial.map_multiset_prod, hmapFactors, hSprod]

theorem residueFieldMapOfHasExtension_residue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) (x : V) :
    residueFieldMapOfHasExtension V W hW (IsLocalRing.residue V x) =
      IsLocalRing.residue W (valuationSubringMapOfHasExtension V W hW x) := by
  let : IsLocalHom (valuationSubringMapOfHasExtension V W hW) :=
    valuationSubringMapOfHasExtension_isLocalHom V W hW
  exact IsLocalRing.ResidueField.map_residue
    (valuationSubringMapOfHasExtension V W hW) x

theorem monic_reduction_splits_in_extension_residueField
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (F : Polynomial V) (hFmonic : F.Monic)
    (hsplit : (F.map ((algebraMap K L).comp V.subtype)).Splits) :
    ((F.map (IsLocalRing.residue V)).map
      (residueFieldMapOfHasExtension V W hW)).Splits := by
  have hsplitW :
      (F.map (valuationSubringMapOfHasExtension V W hW)).Splits :=
    monic_splits_in_extension_valuationSubring V W F hFmonic hsplit
  have hsplitResidue := hsplitW.map (IsLocalRing.residue W)
  have hpoly :
      (F.map (IsLocalRing.residue V)).map
          (residueFieldMapOfHasExtension V W hW) =
        (F.map (valuationSubringMapOfHasExtension V W hW)).map
          (IsLocalRing.residue W) := by
    ext i
    simp only [Polynomial.coeff_map]
    exact residueFieldMapOfHasExtension_residue V W hW (F.coeff i)
  rw [hpoly]
  exact hsplitResidue

theorem residues_of_irreducible_roots_are_conjugate
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (F : Polynomial V)
    (hirr : Irreducible (F.map V.subtype))
    {a b : W}
    (ha : (F.map (valuationSubringMapOfHasExtension V W hW)).eval a = 0)
    (hb : (F.map (valuationSubringMapOfHasExtension V W hW)).eval b = 0) :
    ∃ σ : L ≃ₐ[K] L,
      residueFieldEquivOfUniqueExtension V W hW huniq σ
          (IsLocalRing.residue W b) =
        IsLocalRing.residue W a := by
  let p : Polynomial K := F.map V.subtype
  let ιVW : V →+* W := valuationSubringMapOfHasExtension V W hW
  have hmap :
      (F.map ιVW).map W.subtype =
        p.map (algebraMap K L) := by
    ext i
    simp only [Polynomial.coeff_map, p, ιVW]
    rfl
  have haL : (p.map (algebraMap K L)).eval (a : L) = 0 := by
    rw [← hmap]
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ W.subtype (W.subtype a) (F.map ιVW) = 0
    rw [Polynomial.eval₂_hom]
    exact congrArg W.subtype ha
  have hbL : (p.map (algebraMap K L)).eval (b : L) = 0 := by
    rw [← hmap]
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ W.subtype (W.subtype b) (F.map ιVW) = 0
    rw [Polynomial.eval₂_hom]
    exact congrArg W.subtype hb
  have haeval : (aeval (a : L)) p = 0 := by
    simpa [aeval_def, Polynomial.eval_map] using haL
  have hbeval : (aeval (b : L)) p = 0 := by
    simpa [aeval_def, Polynomial.eval_map] using hbL
  have hmin : minpoly K (a : L) = minpoly K (b : L) := by
    rw [← minpoly.eq_of_irreducible hirr haeval,
      ← minpoly.eq_of_irreducible hirr hbeval]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hmin
  refine ⟨σ, ?_⟩
  rw [residueFieldEquivOfUniqueExtension_residue]
  congr 1
  ext
  exact hσ

theorem irreducible_monic_reduction_coprime_factor_degree_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (F : Polynomial V) (hFmonic : F.Monic)
    (hirr : Irreducible (F.map V.subtype))
    [IsSplittingField K L (F.map V.subtype)]
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hfactor : F.map (IsLocalRing.residue V) = gbar * hbar)
    (hcoprime : IsCoprime gbar hbar) :
    gbar.natDegree = 0 ∨ hbar.natDegree = 0 := by
  let : Normal K L := Normal.of_isSplittingField (F.map V.subtype)
  by_contra hdegrees
  push Not at hdegrees
  have hgpos : 0 < gbar.natDegree := Nat.pos_of_ne_zero hdegrees.1
  have hhpos : 0 < hbar.natDegree := Nat.pos_of_ne_zero hdegrees.2
  let k := IsLocalRing.ResidueField V
  let l := IsLocalRing.ResidueField W
  let φ : k →+* l := residueFieldMapOfHasExtension V W hW
  let Fbar : Polynomial k := F.map (IsLocalRing.residue V)
  let FW : Polynomial W := F.map (valuationSubringMapOfHasExtension V W hW)
  have hsplitL :
      (F.map ((algebraMap K L).comp V.subtype)).Splits := by
    have hs := IsSplittingField.splits L (F.map V.subtype)
    simpa [Polynomial.map_map] using hs
  have hsplitW : FW.Splits := by
    exact monic_splits_in_extension_valuationSubring V W F hFmonic hsplitL
  have hpolyResidue :
      Fbar.map φ = FW.map (IsLocalRing.residue W) := by
    ext i
    simp only [Fbar, FW, Polynomial.coeff_map, φ]
    exact residueFieldMapOfHasExtension_residue V W hW (F.coeff i)
  have hsplitBar : (Fbar.map φ).Splits := by
    rw [hpolyResidue]
    exact hsplitW.map (IsLocalRing.residue W)
  have hFbar0 : Fbar.map φ ≠ 0 :=
    (hFmonic.map (IsLocalRing.residue V)).map φ |>.ne_zero
  have hfactorMap : Fbar.map φ = gbar.map φ * hbar.map φ := by
    rw [← Polynomial.map_mul, ← hfactor]
  have hgSplit : (gbar.map φ).Splits :=
    hsplitBar.of_dvd hFbar0 (by
      rw [hfactorMap]
      exact dvd_mul_right _ _)
  have hhSplit : (hbar.map φ).Splits :=
    hsplitBar.of_dvd hFbar0 (by
      rw [hfactorMap]
      exact dvd_mul_left _ _)
  have hgRootsNe : (gbar.map φ).roots ≠ 0 := by
    intro hz
    have hc := hgSplit.natDegree_eq_card_roots
    rw [hz] at hc
    have : gbar.natDegree = 0 := by
      simpa [Polynomial.natDegree_map] using hc
    exact hdegrees.1 this
  have hhRootsNe : (hbar.map φ).roots ≠ 0 := by
    intro hz
    have hc := hhSplit.natDegree_eq_card_roots
    rw [hz] at hc
    have : hbar.natDegree = 0 := by
      simpa [Polynomial.natDegree_map] using hc
    exact hdegrees.2 this
  obtain ⟨γ, hγg⟩ := Multiset.exists_mem_of_ne_zero hgRootsNe
  obtain ⟨δ, hδh⟩ := Multiset.exists_mem_of_ne_zero hhRootsNe
  have hprod0 : gbar.map φ * hbar.map φ ≠ 0 := by
    rw [← hfactorMap]
    exact hFbar0
  have hg0 : gbar.map φ ≠ 0 := left_ne_zero_of_mul hprod0
  have hh0 : hbar.map φ ≠ 0 := right_ne_zero_of_mul hprod0
  have hγF : γ ∈ (Fbar.map φ).roots := by
    rw [hfactorMap, Polynomial.roots_mul hprod0]
    simp [hγg]
  have hδF : δ ∈ (Fbar.map φ).roots := by
    rw [hfactorMap, Polynomial.roots_mul hprod0]
    simp [hδh]
  have hγFW : γ ∈ (FW.map (IsLocalRing.residue W)).roots := by
    rwa [← hpolyResidue]
  have hδFW : δ ∈ (FW.map (IsLocalRing.residue W)).roots := by
    rwa [← hpolyResidue]
  have hrootsMap :
      FW.roots.map (IsLocalRing.residue W) =
        (FW.map (IsLocalRing.residue W)).roots :=
    (hFmonic.map (valuationSubringMapOfHasExtension V W hW)).roots_map_of_card_eq_natDegree
      (IsLocalRing.residue W) hsplitW.natDegree_eq_card_roots.symm
  rw [← hrootsMap] at hγFW hδFW
  obtain ⟨a, haRoot, haResidue⟩ := Multiset.mem_map.mp hγFW
  obtain ⟨b, hbRoot, hbResidue⟩ := Multiset.mem_map.mp hδFW
  have haEval : FW.eval a = 0 :=
    (Polynomial.mem_roots (hFmonic.map
      (valuationSubringMapOfHasExtension V W hW)).ne_zero).1 haRoot
  have hbEval : FW.eval b = 0 :=
    (Polynomial.mem_roots (hFmonic.map
      (valuationSubringMapOfHasExtension V W hW)).ne_zero).1 hbRoot
  obtain ⟨σ, hσres⟩ :=
    residues_of_irreducible_roots_are_conjugate V W hW huniq F hirr hbEval haEval
  let τ : l ≃+* l := residueFieldEquivOfUniqueExtension V W hW huniq σ
  have hτγδ : τ γ = δ := by
    dsimp [τ]
    rw [← haResidue, ← hbResidue]
    exact hσres
  have hτcoeff : (gbar.map φ).map τ.toRingHom = gbar.map φ := by
    ext i
    simp only [Polynomial.coeff_map, φ, τ]
    exact residueFieldEquivOfUniqueExtension_algebraMap
      V W huniq σ (gbar.coeff i)
  have hγeval : (gbar.map φ).eval γ = 0 :=
    (Polynomial.mem_roots hg0).1 hγg
  have hδg : (gbar.map φ).eval δ = 0 := by
    calc
      (gbar.map φ).eval δ = (gbar.map φ).eval (τ γ) := by rw [hτγδ]
      _ = ((gbar.map φ).map τ.toRingHom).eval (τ γ) := by rw [hτcoeff]
      _ = τ ((gbar.map φ).eval γ) := by
        change ((gbar.map φ).map τ.toRingHom).eval (τ.toRingHom γ) = _
        exact Polynomial.eval_map_apply (p := gbar.map φ) (f := τ.toRingHom) γ
      _ = 0 := by rw [hγeval, map_zero]
  have hδeval : (hbar.map φ).eval δ = 0 :=
    (Polynomial.mem_roots hh0).1 hδh
  have hcoprimeMap : IsCoprime (gbar.map φ) (hbar.map φ) := by
    simpa using hcoprime.map (Polynomial.mapRingHom φ)
  rcases hcoprimeMap with ⟨A, B, hbez⟩
  have hbezEval := congrArg (Polynomial.eval δ) hbez
  simp [hδg, hδeval] at hbezEval

theorem irreducible_monic_reduction_dvd_left_or_right_of_coprime
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (Q : Polynomial V) (hQmonic : Q.Monic)
    (hQirr : Irreducible (Q.map V.subtype))
    [IsSplittingField K L (Q.map V.subtype)]
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hcoprime : IsCoprime gbar hbar)
    (hQdvd : Q.map (IsLocalRing.residue V) ∣ gbar * hbar) :
    Q.map (IsLocalRing.residue V) ∣ gbar ∨
      Q.map (IsLocalRing.residue V) ∣ hbar := by
  obtain ⟨q₁, q₂, hq₁g, hq₂h, hQfactor⟩ :=
    exists_dvd_and_dvd_of_dvd_mul hQdvd
  have hqcoprime : IsCoprime q₁ q₂ := by
    rcases hcoprime with ⟨A, B, hbez⟩
    obtain ⟨g', hg'⟩ := hq₁g
    obtain ⟨h', hh'⟩ := hq₂h
    refine ⟨A * g', B * h', ?_⟩
    calc
      (A * g') * q₁ + (B * h') * q₂ =
          A * (q₁ * g') + B * (q₂ * h') := by ring
      _ = A * gbar + B * hbar := by rw [← hg', ← hh']
      _ = 1 := hbez
  have hdegrees :=
    irreducible_monic_reduction_coprime_factor_degree_zero
      V W huniq Q hQmonic hQirr q₁ q₂ hQfactor hqcoprime
  have hQbar0 : Q.map (IsLocalRing.residue V) ≠ 0 :=
    (hQmonic.map (IsLocalRing.residue V)).ne_zero
  have hqprod0 : q₁ * q₂ ≠ 0 := by
    rw [← hQfactor]
    exact hQbar0
  have hq₁0 : q₁ ≠ 0 := left_ne_zero_of_mul hqprod0
  have hq₂0 : q₂ ≠ 0 := right_ne_zero_of_mul hqprod0
  rcases hdegrees with hq₁deg | hq₂deg
  · right
    have hq₁unit : IsUnit q₁ := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,
        Polynomial.degree_eq_natDegree hq₁0, hq₁deg]
      rfl
    have hassoc : Associated (q₁ * q₂) q₂ := by
      exact associated_unit_mul_left q₂ q₁ hq₁unit
    rw [hQfactor]
    exact hassoc.dvd_iff_dvd_left.mpr hq₂h
  · left
    have hq₂unit : IsUnit q₂ := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,
        Polynomial.degree_eq_natDegree hq₂0, hq₂deg]
      rfl
    have hassoc : Associated (q₁ * q₂) q₁ := by
      exact associated_mul_unit_left q₁ q₂ hq₂unit
    rw [hQfactor]
    exact hassoc.dvd_iff_dvd_left.mpr hq₁g

theorem partition_monic_irreducible_factors_along_coprime_reduction
    {K : Type u} [Field K] (V : ValuationSubring K)
    (hunique : ∀ (E : Type u) [Field E] [Algebra K E]
      [Algebra.IsAlgebraic K E],
        ∃! W : ValuationSubring E,
          V.valuation.HasExtension W.valuation)
    (factors : Multiset (Polynomial V))
    (hfactors : ∀ Q ∈ factors,
      Q.Monic ∧ Irreducible (Q.map V.subtype))
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hgmonic : gbar.Monic) (hhmonic : hbar.Monic)
    (hproduct :
      (factors.map (fun Q => Q.map (IsLocalRing.residue V))).prod =
        gbar * hbar)
    (hcoprime : IsCoprime gbar hbar) :
    ∃ G H : Polynomial V,
      G.Monic ∧ H.Monic ∧ factors.prod = G * H ∧
        G.map (IsLocalRing.residue V) = gbar ∧
          H.map (IsLocalRing.residue V) = hbar := by
  classical
  induction factors using Multiset.induction_on generalizing gbar hbar with
  | empty =>
      have hgh : gbar * hbar = 1 := by simpa using hproduct.symm
      have hgunit : IsUnit gbar :=
        isUnit_iff_exists_inv'.2 ⟨hbar, by simpa [mul_comm] using hgh⟩
      have hhunit : IsUnit hbar :=
        isUnit_iff_exists_inv'.2 ⟨gbar, hgh⟩
      have hg : gbar = 1 := hgmonic.isUnit_iff.1 hgunit
      have hh : hbar = 1 := hhmonic.isUnit_iff.1 hhunit
      subst gbar
      subst hbar
      exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one,
        (one_mul 1).symm, Polynomial.map_one _, Polynomial.map_one _⟩
  | cons Q factors ih =>
      have hQdata : Q.Monic ∧ Irreducible (Q.map V.subtype) :=
        hfactors Q (Multiset.mem_cons_self Q factors)
      have htail : ∀ R ∈ factors,
          R.Monic ∧ Irreducible (R.map V.subtype) := by
        intro R hR
        exact hfactors R (by simp [hR])
      let qbar : Polynomial (IsLocalRing.ResidueField V) :=
        Q.map (IsLocalRing.residue V)
      have hQbarMonic : qbar.Monic := hQdata.1.map (IsLocalRing.residue V)
      have hproduct' :
          qbar * (factors.map
            (fun R => R.map (IsLocalRing.residue V))).prod = gbar * hbar := by
        simpa [qbar] using hproduct
      have hQdvd : qbar ∣ gbar * hbar := by
        rw [← hproduct']
        exact dvd_mul_right _ _
      let E : Type u := (Q.map V.subtype).SplittingField
      obtain ⟨W, hW, hWuniq⟩ := hunique E
      let : V.valuation.HasExtension W.valuation := hW
      have hside : qbar ∣ gbar ∨ qbar ∣ hbar :=
        irreducible_monic_reduction_dvd_left_or_right_of_coprime
          V W hWuniq Q hQdata.1 hQdata.2 gbar hbar hcoprime hQdvd
      rcases hside with hQg | hQh
      · obtain ⟨g', hg'⟩ := hQg
        have hg'monic : g'.Monic := by
          apply hQbarMonic.of_mul_monic_left
          rw [← hg']
          exact hgmonic
        have hg'coprime : IsCoprime g' hbar := by
          rcases hcoprime with ⟨A, B, hbez⟩
          refine ⟨A * qbar, B, ?_⟩
          calc
            (A * qbar) * g' + B * hbar =
                A * (qbar * g') + B * hbar := by ring
            _ = A * gbar + B * hbar := by rw [← hg']
            _ = 1 := hbez
        have hrest :
            (factors.map
              (fun R => R.map (IsLocalRing.residue V))).prod =
              g' * hbar := by
          apply mul_left_cancel₀ hQbarMonic.ne_zero
          calc
            qbar * (factors.map
                (fun R => R.map (IsLocalRing.residue V))).prod =
                gbar * hbar := hproduct'
            _ = (qbar * g') * hbar := by rw [← hg']
            _ = qbar * (g' * hbar) := by ring
        obtain ⟨G, H, hGmonic, hHmonic, hfactorGH, hGbar, hHbar⟩ :=
          ih htail g' hbar hg'monic hhmonic hrest hg'coprime
        refine ⟨Q * G, H, hQdata.1.mul hGmonic, hHmonic, ?_, ?_, hHbar⟩
        · simp only [Multiset.prod_cons, hfactorGH]
          ring
        · rw [Polynomial.map_mul, hGbar]
          exact hg'.symm
      · obtain ⟨h', hh'⟩ := hQh
        have hh'monic : h'.Monic := by
          apply hQbarMonic.of_mul_monic_left
          rw [← hh']
          exact hhmonic
        have hh'coprime : IsCoprime gbar h' := by
          rcases hcoprime with ⟨A, B, hbez⟩
          refine ⟨A, B * qbar, ?_⟩
          calc
            A * gbar + (B * qbar) * h' =
                A * gbar + B * (qbar * h') := by ring
            _ = A * gbar + B * hbar := by rw [← hh']
            _ = 1 := hbez
        have hrest :
            (factors.map
              (fun R => R.map (IsLocalRing.residue V))).prod =
              gbar * h' := by
          apply mul_left_cancel₀ hQbarMonic.ne_zero
          calc
            qbar * (factors.map
                (fun R => R.map (IsLocalRing.residue V))).prod =
                gbar * hbar := hproduct'
            _ = gbar * (qbar * h') := by rw [← hh']
            _ = qbar * (gbar * h') := by ring
        obtain ⟨G, H, hGmonic, hHmonic, hfactorGH, hGbar, hHbar⟩ :=
          ih htail gbar h' hgmonic hh'monic hrest hh'coprime
        refine ⟨G, Q * H, hGmonic, hQdata.1.mul hHmonic, ?_, hGbar, ?_⟩
        · simp only [Multiset.prod_cons, hfactorGH]
          ring
        · rw [Polynomial.map_mul, hHbar]
          exact hh'.symm

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort082
