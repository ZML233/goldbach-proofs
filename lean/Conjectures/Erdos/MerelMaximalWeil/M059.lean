import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.Pretopology
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Set
import Mathlib.Topology.Sober
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M024
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M035
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M047
import Conjectures.Erdos.MerelMaximalWeil.M048
import Conjectures.Erdos.MerelMaximalWeil.M050
import Conjectures.Erdos.MerelMaximalWeil.M052

section Src_DotTwoNeronPort087

section

namespace AbelianVarieties
namespace NOSProofs
namespace DifferenceDescent

universe u

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

namespace Descent

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_exists_extension_of_diagonal_difference_extension_of_dense
open GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DESC
  (Zop Zop_le_W Zop_le_snd pZ pZ_def aZ aZ_ι cZ cZ_ι
    aZ_fst aZ_snd tZ tZ_eq dZ vZ rZ rZ_base comp_rZ_eq_of_fst)

section Main

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f)
  (t : T ⟶ Spec (CommRingCat.of R))
  (V : T.Opens)
  (W : (pullback t t).Opens)

scoped instance pZ_smooth [Smooth t] : Smooth (pZ t V W) := by
  rw [pZ_def]; infer_instance

theorem pZ_surjective [Smooth t]
    (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
        x.1 ∈ V)
    (hW : ∀ x : T, (pullback.diagonal t).base x ∈ W) :
    Function.Surjective (pZ t V W).base := by
  intro x
  obtain ⟨ξ, hξV, hξt, hξx⟩ : ∃ ξ : T, ξ ∈ V ∧ t.base ξ = t.base x ∧ ξ ⤳ x := by
    by_cases hx : t.base x = IsLocalRing.closedPoint R
    · let S := {y : T // t.base y = IsLocalRing.closedPoint R}
      have hSc : IsClosed {y : T | t.base y = IsLocalRing.closedPoint R} :=
        (IsLocalRing.isClosed_singleton_closedPoint R).preimage (Scheme.Hom.continuous t)
      have : QuasiSober S := hSc.isClosedEmbedding_subtypeVal.quasiSober
      let x' : S := ⟨x, hx⟩
      have hC : irreducibleComponent x' ∈ irreducibleComponents S :=
        irreducibleComponent_mem_irreducibleComponents x'
      obtain ⟨ξ', hξ'⟩ : ∃ ξ' : S, IsGenericPoint ξ' (irreducibleComponent x') :=
        QuasiSober.sober isIrreducible_irreducibleComponent isClosed_irreducibleComponent
      obtain ⟨z, hzC, hzV⟩ := hVs _ hC
      have hUo : IsOpen {y : S | y.1 ∈ V} := V.2.preimage continuous_subtype_val
      have hξ'V : ξ' ∈ {y : S | y.1 ∈ V} := (hξ'.mem_open_set_iff hUo).mpr ⟨z, hzC, hzV⟩
      refine ⟨ξ'.1, hξ'V, by rw [ξ'.2, hx], ?_⟩
      exact (hξ'.specializes mem_irreducibleComponent).map continuous_subtype_val
    · exact ⟨x, hVη x hx, rfl, specializes_rfl⟩
  set s₀ := t.base x with hs₀
  let ιs := t.fiberι s₀
  let πs := t.fiberToSpecResidueField s₀
  let jx : Spec (T.residueField x) ⟶ Spec ((Spec (CommRingCat.of R)).residueField s₀) :=
    Spec.map (t.residueFieldMap x)
  have : Flat jx := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    change (t.residueFieldMap x).hom.Flat
    unfold RingHom.Flat
    let : Algebra ((Spec (CommRingCat.of R)).residueField s₀) (T.residueField x) :=
      (t.residueFieldMap x).hom.toAlgebra
    infer_instance
  have hnat : T.fromSpecResidueField x ≫ t = jx ≫ (Spec
      (CommRingCat.of R)).fromSpecResidueField s₀ :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField t x).symm
  let l : Spec (T.residueField x) ⟶ t.fiber s₀ := pullback.lift (T.fromSpecResidueField x) jx hnat
  have hl : l ≫ ιs = T.fromSpecResidueField x := pullback.lift_fst _ _ _
  have hl' : l ≫ πs = jx := pullback.lift_snd _ _ _
  let F := pullback πs jx
  let pr : F ⟶ t.fiber s₀ := pullback.fst πs jx
  have hm : (pullback.snd πs jx ≫ T.fromSpecResidueField x) ≫ t = (pr ≫ ιs) ≫ t := by
    rw [Category.assoc, hnat, ← pullback.condition_assoc, Category.assoc]
    exact (congrArg (fun k => pr ≫ k) (pullback.condition (f := t)
      (g := (Spec (CommRingCat.of R)).fromSpecResidueField s₀))).symm
  let m : F ⟶ pullback t t := pullback.lift (pullback.snd πs jx ≫ T.fromSpecResidueField x) (pr ≫
      ιs) hm
  have hm1 : m ≫ pullback.fst t t = pullback.snd πs jx ≫ T.fromSpecResidueField x :=
      pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd t t = pr ≫ ιs := pullback.lift_snd _ _ _
  let σ : Spec (T.residueField x) ⟶ F := pullback.lift l (𝟙 _) (by rw [hl', Category.id_comp])
  have hσm : σ ≫ m = T.fromSpecResidueField x ≫ pullback.diagonal t := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm1, ← Category.assoc, pullback.lift_snd, Category.id_comp,
        Category.assoc,
        pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, hm2, ← Category.assoc, pullback.lift_fst, hl, Category.assoc,
        pullback.diagonal_snd, Category.comp_id]
  have hσpr : σ ≫ pr ≫ ιs = T.fromSpecResidueField x := by
    rw [← Category.assoc, pullback.lift_fst, hl]
  let pt : Spec (T.residueField x) := IsLocalRing.closedPoint (T.residueField x)
  have hpt : (T.fromSpecResidueField x).base pt = x := Scheme.fromSpecResidueField_apply x pt
  let φ₀ : F := σ.base pt
  have hφ₀W : m.base φ₀ ∈ W := by
    have : m.base φ₀ = (pullback.diagonal t).base x := by
      rw [← hpt, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hσm]
    rw [this]; exact hW x
  have hy₀ : ιs.base (pr.base φ₀) = x := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hσpr, hpt]
  obtain ⟨yξ, hyξ⟩ : ξ ∈ Set.range ιs.base := by
    rw [Scheme.Hom.range_fiberι]; exact hξt
  have hspec : yξ ⤳ pr.base φ₀ := by
    rw [← (IsPreimmersion.isEmbedding ιs).isInducing.specializes_iff, hyξ, hy₀]
    exact hξx
  obtain ⟨φ₁, hφ₁, hprφ₁⟩ := Flat.generalizingMap pr hspec
  have hwW : m.base φ₁ ∈ W := (hφ₁.map (Scheme.Hom.continuous m)).mem_open W.2 hφ₀W
  have hwsnd : (pullback.snd t t).base (m.base φ₁) = ξ := by
    rw [← Scheme.Hom.comp_apply, hm2, Scheme.Hom.comp_apply, hprφ₁, hyξ]
  have hwfst : (pullback.fst t t).base (m.base φ₁) = x := by
    rw [← Scheme.Hom.comp_apply, hm1, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x _
  have hwZ : m.base φ₁ ∈ Zop t V W := by
    rw [Zop, TopologicalSpace.Opens.mem_inf]
    exact ⟨hwW, by rw [Scheme.Hom.mem_preimage, hwsnd]; exact hξV⟩
  refine ⟨(⟨m.base φ₁, hwZ⟩ : (Zop t V W : Scheme.{u})), ?_⟩
  exact hwfst

theorem isReduced_kernelPair [Smooth t] :
    IsReduced (pullback (pZ t V W) (pZ t V W))  :=
  Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
    (pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W ≫ t)

theorem dense_kernelPair_fstV [Smooth t]
    (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) :
    Dense (((pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W) ⁻¹ᵁ V : (pullback (pZ t V W)
        (pZ t V W)).Opens) :
      Set ↥(pullback (pZ t V W) (pZ t V W))) := by
  intro k
  let g := pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W ≫ t
  have : Flat g := inferInstance
  let η : ↥(Spec (CommRingCat.of R)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
  have hη : η ⤳ g.base k :=
    (PrimeSpectrum.le_iff_specializes (x := η) (y := g.base k)).mp bot_le
  obtain ⟨k', hk', hgk'⟩ := Flat.generalizingMap g hη
  have hne : η ≠ IsLocalRing.closedPoint R := by
    intro h
    have := congrArg PrimeSpectrum.asIdeal h
    exact IsDiscreteValuationRing.not_a_field R (by exact this.symm)
  have hk'V : k' ∈ ((pullback.fst (pZ t V W) (pZ t V W) ≫ pZ t V W) ⁻¹ᵁ V) := by
    rw [Scheme.Hom.mem_preimage]
    apply hVη
    rw [← Scheme.Hom.comp_apply]
    change g.base k' ≠ _
    rw [hgk']; exact hne
  exact closure_mono (Set.singleton_subset_iff.mpr hk'V) hk'.mem_closure

end Main

theorem main
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
        x.1 ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by
              rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by
            rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 := by
  set p := pZ t V W with hp
  set r := rZ G t V v W d with hr
  have hsurj : Function.Surjective p.base := pZ_surjective R t V W hVη hVs hd.1
  have : Surjective p := ⟨hsurj⟩
  let K := pullback p p
  have hcompat : pullback.fst p p ≫ r.1 = pullback.snd p p ≫ r.1 := by
    have : IsReduced K := isReduced_kernelPair R t V W
    let KV : K.Opens := (pullback.fst p p ≫ p) ⁻¹ᵁ V
    have : IsDominant KV.ι := by
      rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
      exact dense_kernelPair_fstV R t V W hVη
    have hfg : (pullback.fst p p ≫ r.1) ≫ f = (pullback.snd p p ≫ r.1) ≫ f := by
      rw [Category.assoc, Category.assoc, hr, rZ_base, ← hp, pullback.condition_assoc]
    refine ext_of_isDominant_of_isSeparated f hfg KV.ι ?_
    let b : (KV : Scheme.{u}) ⟶ (V : Scheme.{u}) := (pullback.fst p p ≫ p).resLE V KV le_rfl
    have hb : b ≫ V.ι = KV.ι ≫ pullback.fst p p ≫ p := Scheme.Hom.resLE_comp_ι _ _
    have h1 : (KV.ι ≫ pullback.fst p p) ≫ r.1 = b ≫ v.1 :=
      comp_rZ_eq_of_fst G t V v W d hd.2 _ b (by rw [hb, Category.assoc])
    have h2 : (KV.ι ≫ pullback.snd p p) ≫ r.1 = b ≫ v.1 :=
      comp_rZ_eq_of_fst G t V v W d hd.2 _ b (by rw [hb, Category.assoc, ← pullback.condition])
    rw [← Category.assoc, ← Category.assoc, h1, h2]
  have hmem : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology.{u} T := by
    have h := (Scheme.Hom.cover.{u, 0} (P := @Flat ⊓ @LocallyOfFinitePresentation) p
      ⟨inferInstance, inferInstance⟩).mem_grothendieckTopology
    dsimp only [Scheme.Hom.cover, Precoverage.ZeroHypercover.singleton,
        PreZeroHypercover.singleton] at h
    rw [Sieve.ofArrows, Presieve.ofArrows_pUnit] at h
    exact h
  have hSA : Presieve.IsSheaf Scheme.fppfTopology.{u} (yoneda.obj A) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hSB : Presieve.IsSheaf Scheme.fppfTopology.{u} (yoneda.obj (Spec (CommRingCat.of R))) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hsheafA : Presieve.IsSheafFor (yoneda.obj A) (Presieve.singleton p) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact hSA _ hmem
  have hsheafB : Presieve.IsSheafFor (yoneda.obj (Spec (CommRingCat.of R)))
      (Presieve.singleton p) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact hSB _ hmem
  rw [Presieve.isSheafFor_singleton] at hsheafA hsheafB
  have hcompat' : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ ↑(Zop t V W)), p₁ ≫ p = p₂ ≫ p →
      (yoneda.obj A).map p₁.op r.1 = (yoneda.obj A).map p₂.op r.1 := by
    intro Z p₁ p₂ h12
    change p₁ ≫ r.1 = p₂ ≫ r.1
    rw [← pullback.lift_fst p₁ p₂ h12, Category.assoc, hcompat, ← Category.assoc, pullback.lift_snd]
  obtain ⟨φ₁, hφ₁, huniq⟩ := hsheafA r.1 hcompat'
  change p ≫ φ₁ = r.1 at hφ₁
  have hover : φ₁ ≫ f = t := by
    have hcB : ∀ {Z : Scheme.{u}} (p₁ p₂ : Z ⟶ ↑(Zop t V W)), p₁ ≫ p = p₂ ≫ p →
        (yoneda.obj (Spec (CommRingCat.of R))).map p₁.op (p ≫ t) =
          (yoneda.obj (Spec (CommRingCat.of R))).map p₂.op (p ≫ t) := by
      intro Z p₁ p₂ h12
      change p₁ ≫ p ≫ t = p₂ ≫ p ≫ t
      rw [← Category.assoc, h12, Category.assoc]
    obtain ⟨ψ, hψ, hψuniq⟩ := hsheafB (p ≫ t) hcB
    have e1 : φ₁ ≫ f = ψ := hψuniq (φ₁ ≫ f) (by
      change p ≫ φ₁ ≫ f = p ≫ t
      rw [← Category.assoc, hφ₁, hr, rZ_base])
    have e2 : t = ψ := hψuniq t rfl
    rw [e1, ← e2]
  refine ⟨⟨φ₁, hover⟩, ?_⟩
  let e : (V : Scheme.{u}) ⟶ pullback t t := pullback.lift V.ι V.ι rfl
  have he : e = V.ι ≫ pullback.diagonal t := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have herange : Set.range e.base ⊆ Set.range (Zop t V W).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    change e.base y ∈ Zop t V W
    rw [Zop, TopologicalSpace.Opens.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [he, Scheme.Hom.comp_apply]; exact hd.1 _
    · rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, pullback.lift_snd]; exact y.2
  let δ : (V : Scheme.{u}) ⟶ ↑(Zop t V W) := IsOpenImmersion.lift (Zop t V W).ι e herange
  have hδ : δ ≫ (Zop t V W).ι = e := IsOpenImmersion.lift_fac _ _ _
  have hδp : δ ≫ p = 𝟙 _ ≫ V.ι := by
    rw [hp, pZ_def, ← Category.assoc, hδ, pullback.lift_fst, Category.id_comp]
  have hrec := comp_rZ_eq_of_fst G t V v W d hd.2 δ (𝟙 _) hδp
  rw [Category.id_comp] at hrec
  have hδp' : δ ≫ p = V.ι := by rw [hδp, Category.id_comp]
  change V.ι ≫ φ₁ = v.1
  calc V.ι ≫ φ₁ = (δ ≫ p) ≫ φ₁ := by rw [hδp']
    _ = δ ≫ r.1 := by rw [Category.assoc, hφ₁]
    _ = v.1 := hrec

end Descent

end

end DifferenceDescent
end NOSProofs
end AbelianVarieties

namespace GoodReductionJacobian
namespace RelativeGroupLaw

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.DifferenceDescent

theorem exists_extension_of_diagonal_difference_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
        x.1 ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hd : (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by
              rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by
            rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)) :
    ∃ φ : SchemeHomOver t f, V.ι ≫ φ.1 = v.1 :=
  Descent.main R G t V hVη hVs v W d hd

end RelativeGroupLaw
end GoodReductionJacobian
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace MaximalDifferenceDomain

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_exists_isGreatest_opens_difference_extension_of_dense
open GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DOM
  (exists_glue_of_eq_on_dense)

open GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DOM
  (prodOpen mem_prodOpen_iff prFst prSnd bD_ι cD_ι pt₁ pt₂ diffMap recovery_core)

noncomputable section
namespace DifferenceDomain
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open TopologicalSpace
open Topology

section Main2
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {T : Scheme.{u}}

theorem dense_of_generic_fibre_subset (t : T ⟶ Spec (CommRingCat.of R)) [Flat t] (V : T.Opens)
    (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) : Dense (V : Set T) := by
  intro x
  by_cases hx : t.base x ≠ IsLocalRing.closedPoint R
  · exact subset_closure (hVη x hx)
  · push Not at hx
    let η : ↥(Spec (CommRingCat.of R)) := (⊥ : PrimeSpectrum R)
    have hη : η ⤳ t.base x := (PrimeSpectrum.le_iff_specializes η (t.base x)).mp bot_le
    obtain ⟨x', hx'x, hx'η⟩ := Flat.generalizingMap t hη
    have hne : t.base x' ≠ IsLocalRing.closedPoint R := by
      intro h
      apply IsDiscreteValuationRing.not_a_field R
      have h2 : (η : PrimeSpectrum R).asIdeal = (IsLocalRing.closedPoint R).asIdeal := by
        rw [← h]; exact congrArg PrimeSpectrum.asIdeal hx'η.symm
      exact h2.symm
    exact closure_mono (Set.singleton_subset_iff.mpr (hVη x' hne))
        (specializes_iff_mem_closure.mp hx'x)

theorem dense_prodOpen (t : T ⟶ Spec (CommRingCat.of R)) [Flat t] [UniversallyOpen t] (V : T.Opens)
    (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) :
    Dense ((prodOpen t V : (pullback t t).Opens) : Set ↑(pullback t t)) := by
  have hV := dense_of_generic_fibre_subset t V hVη
  have h1 : IsOpenMap (pullback.fst t t).base := Scheme.Hom.isOpenMap (pullback.fst t t)
  have h2 : IsOpenMap (pullback.snd t t).base := Scheme.Hom.isOpenMap (pullback.snd t t)
  exact (hV.preimage h1).inter_of_isOpen_left (hV.preimage h2) ((pullback.fst t t) ⁻¹ᵁ V).2

theorem isReduced_pullback (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] : IsReduced
    (pullback t t)  :=
  Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (pullback.fst t t ≫ t)

variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem isSeparated_of_isSeparated_over (f : A ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] : A.IsSeparated := by
  constructor
  rw [← terminal.comp_from f]
  infer_instance

theorem mem_opens_of_base {X : Scheme.{u}} (U : X.Opens) (y : ↑U) : U.ι.base y ∈ U := by
  have h : U.ι.base y ∈ Set.range U.ι.base := ⟨y, rfl⟩
  rwa [Scheme.Opens.range_ι] at h

theorem main (G : RelativeGroupLaw R f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V →
          p ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by
              rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by
            rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 = (pullback t t).homOfLE
            (h₀.trans inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
            a' ≫ d'.1 = a ≫ d.1) := by
  have : IsReduced (pullback t t) := isReduced_pullback t
  have : A.IsSeparated := isSeparated_of_isSeparated_over f
  let : (pullback t t).Over (Spec (CommRingCat.of R)) := ⟨pullback.fst t t ≫ t⟩
  let : A.Over (Spec (CommRingCat.of R)) := ⟨f⟩
  have hDd : Dense ((prodOpen t V : (pullback t t).Opens) : Set ↑(pullback t t)) :=
      dense_prodOpen t V hVη
  let pΦ : (pullback t t).PartialMap A := ⟨prodOpen t V, hDd, (diffMap G t V v).1⟩
  have hpΦ : pΦ.IsOver (pullback.fst t t ≫ t) f := by
    rw [Scheme.PartialMap.isOver_iff, Scheme.PartialMap.compHom_hom]
    exact (diffMap G t V v).2
  let u := pΦ.toRationalMap
  have hu : u.IsOver (pullback.fst t t ≫ t) f := ⟨⟨pΦ, hpΦ, rfl⟩⟩
  let dW := u.toPartialMap
  have hdWover : dW.IsOver (pullback.fst t t ≫ t) f :=
    Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp
      (by rw [Scheme.RationalMap.toRationalMap_toPartialMap]; exact hu)
  have hdW : dW.hom ≫ f = dW.domain.ι ≫ pullback.fst t t ≫ t := by
    have h := Scheme.PartialMap.isOver_iff.mp hdWover
    rwa [Scheme.PartialMap.compHom_hom] at h
  have hDW : prodOpen t V ≤ u.domain := pΦ.le_domain_toRationalMap
  have hres : (pullback t t).homOfLE hDW ≫ dW.hom = (diffMap G t V v).1 := by
    exact Scheme.PartialMap.toPartialMap_toRationalMap_restrict pΦ
  refine ⟨u.domain, ⟨dW.hom, hdW⟩, ?_, ?_, ?_⟩
  · intro p h1 h2
    exact hDW (show p ∈ prodOpen t V from ⟨h1, h2⟩)
  · intro S a b c hb hc
    have hrange : Set.range (a ≫ u.domain.ι).base ⊆ Set.range (prodOpen t V).ι.base := by
      rintro _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι]
      change (a ≫ u.domain.ι).base s ∈ prodOpen t V
      rw [mem_prodOpen_iff]
      constructor
      · have e : (pullback.fst t t).base (u.domain.ι.base (a.base s)) = V.ι.base (b.base s) := by
          have e0 := congrArg (fun k => k.base s) hb
          simpa only [Scheme.Hom.comp_apply] using e0
        change (pullback.fst t t).base (u.domain.ι.base (a.base s)) ∈ V
        rw [e]; exact mem_opens_of_base V _
      · have e : (pullback.snd t t).base (u.domain.ι.base (a.base s)) = V.ι.base (c.base s) := by
          have e0 := congrArg (fun k => k.base s) hc
          simpa only [Scheme.Hom.comp_apply] using e0
        change (pullback.snd t t).base (u.domain.ι.base (a.base s)) ∈ V
        rw [e]; exact mem_opens_of_base V _
    let a' := IsOpenImmersion.lift (prodOpen t V).ι (a ≫ u.domain.ι) hrange
    have ha' : a' ≫ (prodOpen t V).ι = a ≫ u.domain.ι := IsOpenImmersion.lift_fac _ _ _
    have haa : a' ≫ (pullback t t).homOfLE hDW = a := by
      rw [← cancel_mono u.domain.ι, Category.assoc, Scheme.homOfLE_ι, ha']
    refine recovery_core G t V v _ _ _ _ a' b c ?_ ?_ rfl rfl ?_ ?_
    · rw [← Category.assoc a', ha', Category.assoc]
    · change a ≫ dW.hom = a' ≫ (diffMap G t V v).1
      calc a ≫ dW.hom = (a' ≫ (pullback t t).homOfLE hDW) ≫ dW.hom :=
            congrArg (fun c => c ≫ dW.hom) haa.symm
        _ = a' ≫ ((pullback t t).homOfLE hDW ≫ dW.hom) := Category.assoc _ _ _
        _ = a' ≫ (diffMap G t V v).1 := congrArg (fun c => a' ≫ c) hres
    · rw [← cancel_mono V.ι, Category.assoc, bD_ι, ← Category.assoc, ha', Category.assoc]
      exact hb
    · rw [← cancel_mono V.ι, Category.assoc, cD_ι, ← Category.assoc, ha', Category.assoc]
      exact hc
  · intro W' d' W₀ h₀ hcl hagree
    have hdense' : ((u.domain ⊓ W' : (pullback t t).Opens) : Set ↑(pullback t t)) ⊆ closure
        (W₀ : Set _) :=
      fun p hp => hcl hp.2
    obtain ⟨g, hg₁, hg₂⟩ := exists_glue_of_eq_on_dense
      (pullback.fst t t ≫ t) f u.domain W' dW.hom d'.1 hdW d'.2 W₀ h₀ hdense' hagree
    have hDsup : prodOpen t V ≤ u.domain ⊔ W' := hDW.trans le_sup_left
    let q : (pullback t t).PartialMap A := ⟨u.domain ⊔ W', hDd.mono (fun p hp => hDsup hp), g⟩
    have hq : q.toRationalMap = u := by
      rw [show u = pΦ.toRationalMap from rfl, Scheme.PartialMap.toRationalMap_eq_iff]
      refine ⟨prodOpen t V, hDd, hDsup, le_rfl, ?_⟩
      rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom]
      change (pullback t t).homOfLE hDsup ≫ g = (pullback t t).homOfLE le_rfl ≫ (diffMap G t V v).1
      rw [← hres, ← hg₁]
      simp only [← Category.assoc, Scheme.homOfLE_homOfLE]
    have hle : u.domain ⊔ W' ≤ u.domain := by
      have h := q.le_domain_toRationalMap
      rwa [hq] at h
    refine ⟨le_sup_right.trans hle, ?_⟩
    intro S a' a haa'
    have e : a' ≫ (pullback t t).homOfLE (le_sup_right : W' ≤ u.domain ⊔ W') =
        a ≫ (pullback t t).homOfLE (le_sup_left : u.domain ≤ u.domain ⊔ W') := by
      rw [← cancel_mono (u.domain ⊔ W').ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc,
          Scheme.homOfLE_ι]
      exact haa'
    change a' ≫ d'.1 = a ≫ dW.hom
    rw [← hg₂, ← hg₁, ← Category.assoc, e, Category.assoc]

end Main2
end DifferenceDomain
end

end MaximalDifferenceDomain
end NOSProofs
end AbelianVarieties

namespace GoodReductionJacobian
namespace RelativeGroupLaw

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.MaximalDifferenceDomain

theorem exists_isGreatest_opens_difference_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (_hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
        x.1 ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V →
          p ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by
              rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by
            rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) ∧
      (∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 = (pullback t t).homOfLE
            (h₀.trans inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
            a' ≫ d'.1 = a ≫ d.1) :=
  DifferenceDomain.main G t V hVη v

end RelativeGroupLaw
end GoodReductionJacobian
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace DiagonalDifferenceExtension

open AbelianVarieties.NOSProofs.MaximalDifferenceDomain

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG
  (exists_specializes_diagonal_of_ringKrullDim_le_one_of_quotient_add_height
    exists_nat_ringKrullDim_eq_of_isRegularLocalRing
    ringKrullDim_quotient_add_height_of_isRegularLocalRing
    dense_inf_preimage_of_dense)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Density

theorem isReduced_pullback_of_smooth {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] : IsReduced (pullback t t)  :=
  Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (pullback.fst t t ≫ t)

end Density

noncomputable section
namespace DiagonalUnit
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open TopologicalSpace
open Topology

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {A T : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)}

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem eq_one_of_mul_eq (G : RelativeGroupLaw R f) {S : Scheme.{u}} (g : S ⟶ Spec
    (CommRingCat.of R))
    (x y : SchemeHomOver g f) (h : G.mul g x y = y) : x = G.one g := by
  calc x = G.mul g x (G.one g) := (G.mul_one g x).symm
    _ = G.mul g x (G.mul g y (G.inv g y)) := by rw [G.mul_inv_cancel]
    _ = G.mul g (G.mul g x y) (G.inv g y) := by rw [G.mul_assoc]
    _ = G.one g := by rw [h, G.mul_inv_cancel]

open GoodReductionJacobian.RelativeGroupLaw.WeilExtField.C3
  (isDominant_homOfLE_inf)

theorem diagonal_restrict_comp_eq_unit (G : RelativeGroupLaw R f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T)) (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hrec : ∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by
              rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by
            rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) :
    (pullback.diagonal t ∣_ W) ≫ d.1 =
      ((pullback.diagonal t) ⁻¹ᵁ W).ι ≫ t ≫ (G.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  have : IsReduced T :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian t
  set U : T.Opens := (pullback.diagonal t) ⁻¹ᵁ W with hU
  have : IsReduced (U : Scheme.{u}) := isReduced_of_isOpenImmersion U.ι
  set e := G.one (𝟙 (Spec (CommRingCat.of R))) with he
  have hΔfst : (pullback.diagonal t ∣_ W) ≫ W.ι ≫ pullback.fst t t = U.ι := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, pullback.diagonal_fst,
        Category.comp_id]
  have hΔsnd : (pullback.diagonal t ∣_ W) ≫ W.ι ≫ pullback.snd t t = U.ι := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, pullback.diagonal_snd,
        Category.comp_id]
  have hL : ((pullback.diagonal t ∣_ W) ≫ d.1) ≫ f = U.ι ≫ t := by
    rw [Category.assoc, d.2]
    simp only [← Category.assoc]
    rw [Category.assoc (pullback.diagonal t ∣_ W), hΔfst]
  have hR : (U.ι ≫ t ≫ e.1) ≫ f = U.ι ≫ t := by
    rw [Category.assoc, Category.assoc, e.2, Category.comp_id]
  have : IsDominant (T.homOfLE (inf_le_left : U ⊓ V ≤ U)) :=
    isDominant_homOfLE_inf U V hV
  refine ext_of_isDominant_of_isSeparated f (hL.trans hR.symm) (T.homOfLE (inf_le_left : U ⊓
      V ≤ U)) ?_
  set a : (U ⊓ V).toScheme ⟶ W.toScheme := T.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫
      (pullback.diagonal t ∣_ W) with ha
  set b : (U ⊓ V).toScheme ⟶ V.toScheme := T.homOfLE (inf_le_right : U ⊓ V ≤ V) with hb0
  have hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι := by
    rw [ha, Category.assoc, hΔfst, Scheme.homOfLE_ι, hb0, Scheme.homOfLE_ι]
  have hc : a ≫ W.ι ≫ pullback.snd t t = b ≫ V.ι := by
    rw [ha, Category.assoc, hΔsnd, Scheme.homOfLE_ι, hb0, Scheme.homOfLE_ι]
  have key := hrec _ a b b hb hc
  have hone := eq_one_of_mul_eq G _ _ _ key
  have h1 : a ≫ d.1 = (a ≫ W.ι ≫ pullback.fst t t ≫ t) ≫ e.1 := by
    have h2 := congrArg Subtype.val hone
    rw [← G.one_natural (𝟙 (Spec (CommRingCat.of R))) (a ≫ W.ι ≫ pullback.fst t t ≫ t)
      (a ≫ W.ι ≫ pullback.fst t t ≫ t) (Category.comp_id _)] at h2
    exact h2
  calc T.homOfLE _ ≫ (pullback.diagonal t ∣_ W) ≫ d.1 = a ≫ d.1 := by rw [ha, Category.assoc]
    _ = (a ≫ W.ι ≫ pullback.fst t t ≫ t) ≫ e.1 := h1
    _ = T.homOfLE _ ≫ U.ι ≫ t ≫ e.1 := by
        rw [ha]
        simp only [Category.assoc]
        have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hΔfst; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [hra1]

end DiagonalUnit
end

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open Topology

namespace AffineDifferenceMap

theorem exists_mem_specializes {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Flat t] (V : T.Opens)
    (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V) (y : T) :
    ∃ θ : T, θ ∈ V ∧ θ ⤳ y := by
  let η : ↥(Spec (CommRingCat.of R)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
  have hη : η ⤳ t.base y := (PrimeSpectrum.le_iff_specializes (x := η) (y := t.base y)).mp bot_le
  obtain ⟨θ, hθ, htθ⟩ := Flat.generalizingMap t hη
  have hne : η ≠ IsLocalRing.closedPoint R := by
    intro h
    have := congrArg PrimeSpectrum.asIdeal h
    exact IsDiscreteValuationRing.not_a_field R (by exact this.symm)
  exact ⟨θ, hVη θ (by rw [htθ]; exact hne), hθ⟩

theorem exists_rationalMap_component_affine
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hVV : ∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V →
        p ∈ W)
    (hrec : ∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by
              rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by
            rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)
    (hmax : ∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 = (pullback t t).homOfLE
            (h₀.trans inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι →
            a' ≫ d'.1 = a ≫ d.1)
    (y : T) (P₀ : (pullback t t).Opens) [IrreducibleSpace (P₀ : Scheme.{u})]
    (hyP₀ : (pullback.diagonal t).base y ∈ P₀)
    (H : A.Opens) (hHe : ∀ s : ↥(Spec (CommRingCat.of R)),
        (G.one (𝟙 (Spec (CommRingCat.of R)))).1.base s ∈ H) :
    ∃ u : (P₀ : Scheme.{u}) ⤏ (H : Scheme.{u}),
      (∀ p : ↥P₀, p ∈ u.domain → P₀.ι.base p ∈ W) ∧
      (∀ ξ : T, ξ ∈ V → ξ ⤳ y →
        ∃ hξ : (pullback.diagonal t).base ξ ∈ P₀, (⟨(pullback.diagonal t).base ξ,
            hξ⟩ : ↥P₀) ∈ u.domain) := by
  classical
  have : IsReduced (pullback t t) := Density.isReduced_pullback_of_smooth t
  have hV : Dense (V : Set T) := DifferenceDomain.dense_of_generic_fibre_subset t V hVη
  have hC3a := DiagonalUnit.diagonal_restrict_comp_eq_unit G t V hV v W d hrec
  have hdΔ : ∀ (θ : T) (hθ : (pullback.diagonal t).base θ ∈ W),
      d.1.base ⟨(pullback.diagonal t).base θ, hθ⟩ ∈ H := by
    intro θ hθ
    have hθ' : θ ∈ (pullback.diagonal t) ⁻¹ᵁ W := by rw [Scheme.Hom.mem_preimage]; exact hθ
    have e1 : d.1 ((pullback.diagonal t ∣_ W)
        (⟨θ, hθ'⟩ : ((pullback.diagonal t ⁻¹ᵁ W) : Scheme.{u}))) =
        (G.one (𝟙 (Spec (CommRingCat.of R)))).1 (t θ) :=
      congrArg (fun φ : ((pullback.diagonal t ⁻¹ᵁ W) : Scheme.{u}) ⟶ A =>
        φ (⟨θ, hθ'⟩ : ((pullback.diagonal t ⁻¹ᵁ W) : Scheme.{u}))) hC3a
    have e2 : (pullback.diagonal t ∣_ W) (⟨θ, hθ'⟩ :
        ((pullback.diagonal t ⁻¹ᵁ W) : Scheme.{u})) =
        (⟨(pullback.diagonal t).base θ, hθ⟩ : (W : Scheme.{u})) :=
      Subtype.ext (morphismRestrict_base_coe _ _ _)
    have e3 : d.1 (⟨(pullback.diagonal t).base θ, hθ⟩ : (W : Scheme.{u})) =
        (G.one (𝟙 (Spec (CommRingCat.of R)))).1 (t θ) :=
      (congrArg (fun w : (W : Scheme.{u}) => d.1 w) e2).symm.trans e1
    exact e3.symm ▸ hHe (t θ)
  have key : ∀ θ : T, θ ∈ V → θ ⤳ y →
      (pullback.diagonal t).base θ ∈ P₀ ∧ (pullback.diagonal t).base θ ∈ W := by
    intro θ hθV hθy
    refine ⟨(hθy.map (Scheme.Hom.continuous (pullback.diagonal t))).mem_open P₀.2 hyP₀, hVV _ ?_ ?_⟩
    · rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]; exact hθV
    · rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]; exact hθV
  obtain ⟨θ₀, hθ₀V, hθ₀y⟩ := exists_mem_specializes t V hVη y
  let WH : (pullback t t).Opens := W.ι ''ᵁ (d.1 ⁻¹ᵁ H)
  have hWH_le : WH ≤ W := by
    rintro q ⟨w, -, rfl⟩; exact w.2
  let U₀ : (P₀ : Scheme.{u}).Opens := P₀.ι ⁻¹ᵁ WH
  have hrange1 : Set.range (U₀.ι ≫ P₀.ι).base ⊆ Set.range W.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hWH_le ((Scheme.Hom.mem_preimage _).mp z.2)
  let ℓ := IsOpenImmersion.lift W.ι (U₀.ι ≫ P₀.ι) hrange1
  have hℓ : ℓ ≫ W.ι = U₀.ι ≫ P₀.ι := IsOpenImmersion.lift_fac _ _ _
  have hℓmem : ∀ z : (U₀ : Scheme.{u}), ℓ.base z ∈ d.1 ⁻¹ᵁ H := by
    intro z
    have hz : P₀.ι.base (U₀.ι.base z) ∈ WH := (Scheme.Hom.mem_preimage _).mp z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = ℓ.base z := by
      apply W.ι.isOpenEmbedding.injective
      refine hwz.trans ?_
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hℓ]
    rw [← this]; exact hw
  have hrange2 : Set.range (ℓ ≫ d.1).base ⊆ Set.range H.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (Scheme.Hom.mem_preimage _).mp (hℓmem z)
  let rep : (U₀ : Scheme.{u}) ⟶ (H : Scheme.{u}) := IsOpenImmersion.lift H.ι (ℓ ≫ d.1) hrange2
  have hrep : rep ≫ H.ι = ℓ ≫ d.1 := IsOpenImmersion.lift_fac _ _ _
  have hΔU₀ : ∀ (θ : T) (hθV : θ ∈ V) (hθy : θ ⤳ y),
      (⟨(pullback.diagonal t).base θ, (key θ hθV hθy).1⟩ : ↥P₀) ∈ U₀ := by
    intro θ hθV hθy
    change P₀.ι.base _ ∈ WH
    exact ⟨⟨(pullback.diagonal t).base θ, (key θ hθV hθy).2⟩,
      (Scheme.Hom.mem_preimage _).mpr (hdΔ θ (key θ hθV hθy).2), rfl⟩
  have hU₀dense : Dense (SetLike.coe U₀) :=
    IsOpen.dense U₀.2 ⟨⟨(pullback.diagonal t).base θ₀, (key θ₀ hθ₀V hθ₀y).1⟩, hΔU₀ θ₀ hθ₀V hθ₀y⟩
  let g₀ : (P₀ : Scheme.{u}).PartialMap (H : Scheme.{u}) := ⟨U₀, hU₀dense, rep⟩
  refine ⟨g₀.toRationalMap, ?_, ?_⟩
  · intro p hp
    obtain ⟨g, hpg, hgeq⟩ := Scheme.RationalMap.mem_domain.mp hp
    rw [Scheme.PartialMap.toRationalMap_eq_iff] at hgeq
    obtain ⟨W₀, hW₀d, hW₀g, hW₀g₀, hagree⟩ := hgeq
    rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom] at hagree
    change (P₀ : Scheme.{u}).homOfLE hW₀g ≫ g.hom = (P₀ : Scheme.{u}).homOfLE hW₀g₀ ≫ rep at hagree
    have : IsDominant ((P₀ : Scheme.{u}).homOfLE hW₀g) :=
      AlgebraicGeometry.Opens.isDominant_homOfLE hW₀d hW₀g
    have hℓR : ℓ ≫ d.1 ≫ f = U₀.ι ≫ P₀.ι ≫ pullback.fst t t ≫ t := by
      rw [d.2, ← Category.assoc, hℓ, Category.assoc]
    have hgover : g.hom ≫ H.ι ≫ f = g.domain.ι ≫ P₀.ι ≫ pullback.fst t t ≫ t := by
      refine ext_of_isDominant_of_isSeparated (terminal.from _) (terminal.hom_ext _ _)
        ((P₀ : Scheme.{u}).homOfLE hW₀g) ?_
      rw [← Category.assoc, hagree, Category.assoc, ← Category.assoc rep, hrep, Category.assoc, hℓR,
        ← Category.assoc, Scheme.homOfLE_ι, ← Category.assoc ((P₀ : Scheme.{u}).homOfLE hW₀g),
            Scheme.homOfLE_ι]
    let W' : (pullback t t).Opens := P₀.ι ''ᵁ g.domain
    let iso := Scheme.Hom.isoImage P₀.ι g.domain
    let d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f :=
      ⟨iso.inv ≫ g.hom ≫ H.ι, by
        rw [Category.assoc, Category.assoc, hgover, ← Category.assoc iso.inv,
          ← Category.assoc (iso.inv ≫ g.domain.ι), Category.assoc iso.inv,
              Scheme.Hom.isoImage_inv_ι]⟩
    let W₀' : (pullback t t).Opens := P₀.ι ''ᵁ W₀
    have hW₀'W : W₀' ≤ W := by
      rintro _ ⟨q, hq, rfl⟩
      exact hWH_le ((Scheme.Hom.mem_preimage _).mp (hW₀g₀ hq))
    have hW₀'W' : W₀' ≤ W' := by
      rintro _ ⟨q, hq, rfl⟩; exact ⟨q, hW₀g hq, rfl⟩
    have h₀ : W₀' ≤ W ⊓ W' := le_inf hW₀'W hW₀'W'
    have hdense' : ((W' : (pullback t t).Opens) : Set ↑(pullback t t)) ⊆ closure
        (W₀' : Set ↑(pullback t t)) := by
      rintro _ ⟨q, -, rfl⟩
      have hq : q ∈ closure (SetLike.coe W₀) := hW₀d q
      have := image_closure_subset_closure_image (Scheme.Hom.continuous P₀.ι) ⟨q, hq, rfl⟩
      rwa [← Scheme.Hom.coe_image] at this
    have hagree' : (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 =
        (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.1 := by
      let j := Scheme.Hom.isoImage P₀.ι W₀
      rw [← cancel_epi j.hom]
      have hL : j.hom ≫ (pullback t t).homOfLE (h₀.trans inf_le_left) =
          (P₀ : Scheme.{u}).homOfLE hW₀g₀ ≫ ℓ := by
        rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι,
            Category.assoc, hℓ,
          ← Category.assoc, Scheme.homOfLE_ι]
      have hR : j.hom ≫ (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ iso.inv =
          (P₀ : Scheme.{u}).homOfLE hW₀g := by
        rw [← cancel_mono (g.domain.ι ≫ P₀.ι), Category.assoc, Category.assoc,
            Scheme.Hom.isoImage_inv_ι,
          Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι, ← Category.assoc, Scheme.homOfLE_ι]
      rw [← Category.assoc, hL, Category.assoc, ← hrep, ← Category.assoc, ← hagree, Category.assoc]
      change _ = j.hom ≫ (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ iso.inv ≫ g.hom ≫ H.ι
      rw [← Category.assoc j.hom, ← Category.assoc (j.hom ≫ _), Category.assoc j.hom, hR]
    obtain ⟨hW'W, -⟩ := hmax W' d' W₀' h₀ hdense' hagree'
    exact hW'W ⟨p, hpg, rfl⟩
  · intro ξ hξV hξy
    exact ⟨(key ξ hξV hξy).1, g₀.le_domain_toRationalMap (hΔU₀ ξ hξV hξy)⟩

end AffineDifferenceMap

namespace DiagonalDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

theorem bprime_inputs
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t] (y : T) :
    ∃ nA : ℕ, ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) = nA ∧
      (∀ 𝔔 : Ideal ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)), 𝔔.IsPrime →
        ringKrullDim (((pullback t t).presheaf.stalk
            ((pullback.diagonal t).base y)) ⧸ 𝔔) + 𝔔.height = nA) ∧
      ((RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank : WithBot ℕ∞)
          + ringKrullDim (T.presheaf.stalk y)
        = ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) := by
  have hregP : IsRegularLocalRing ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) :=
    AlgebraicGeometry.Smooth.isRegularLocalRing_stalk_of_isDiscreteValuationRing R
        (pullback.fst t t ≫ t) _
  have hregT : IsRegularLocalRing (T.presheaf.stalk y) :=
    AlgebraicGeometry.Smooth.isRegularLocalRing_stalk_of_isDiscreteValuationRing R t y
  obtain ⟨nA, hA⟩ := exists_nat_ringKrullDim_eq_of_isRegularLocalRing
    ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y))
  refine ⟨nA, hA, ringKrullDim_quotient_add_height_of_isRegularLocalRing _ nA hA, ?_⟩
  exact IsRegularLocalRing.spanFinrank_ker_add_ringKrullDim_eq
      ((pullback.diagonal t).stalkMap y).hom
    ((pullback.diagonal t).stalkMap_surjective y)

end DiagonalDimension

open GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG.B
  (isIntegral_and_isLocallyNoetherian_and_isIntegrallyClosed_of_isIrreducible
    exists_isAffineOpen_forall_mem_of_isLocalRing
    specializes_ι_of_specializes specializes_of_specializes_ι ringKrullDim_stalk_ι
    ι_base_apply_mk)

namespace DiagonalDimension

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open Topology

theorem diag_assembly
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) [Smooth f]
        [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
        x.1 ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by
              rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by
            rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) := by
  classical
  obtain ⟨W, d, hVV, hrec, hmax⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isGreatest_opens_difference_extension
      R G t V hVη hVs v
  refine ⟨W, d, ?_, hrec⟩
  intro y
  by_contra hy
  set q : ↑(pullback t t) := (pullback.diagonal t).base y with hq_def
  have : IsNoetherianRing R := inferInstance
  have hTln : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have hPln : IsLocallyNoetherian (pullback t t) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst t t ≫ t)
  have hPn : ∀ p : ↑(pullback t t), IsDomain ((pullback t t).presheaf.stalk p) ∧
      IsIntegrallyClosed ((pullback t t).presheaf.stalk p) := fun p =>
    AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R
      (pullback.fst t t ≫ t) p
  obtain ⟨hP₀open, hP₀uniq⟩ :=
    AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk (X :=
        pullback t t) (fun p => (hPn p).1) q
  set P₀ : (pullback t t).Opens := ⟨irreducibleComponent q, hP₀open⟩ with hP₀_def
  have hqP₀ : q ∈ P₀ := mem_irreducibleComponent
  obtain ⟨hP₀int, hP₀ln, hP₀n⟩ :=
    isIntegral_and_isLocallyNoetherian_and_isIntegrallyClosed_of_isIrreducible hPn P₀
      (isIrreducible_irreducibleComponent (x := q))
  have : IsIntegral (P₀ : Scheme.{u}) := hP₀int
  have : IsLocallyNoetherian (P₀ : Scheme.{u}) := hP₀ln
  obtain ⟨H, hHaff, hHe⟩ := exists_isAffineOpen_forall_mem_of_isLocalRing
    (G.one (𝟙 (Spec (CommRingCat.of R)))).1
  have : IsAffine (H : Scheme.{u}) := hHaff
  obtain ⟨u, hu_dom_le_W, hu_diag⟩ :=
    AffineDifferenceMap.exists_rationalMap_component_affine
      G t V hVη v W d hVV hrec hmax y P₀ hqP₀ H hHe
  have hq_dom : (⟨q, hqP₀⟩ : ↥P₀) ∉ u.domain := by
    intro h
    have h' := hu_dom_le_W _ h
    rw [ι_base_apply_mk] at h'
    exact hy h'
  obtain ⟨z, hz_dom, hzq, hz_dim⟩ :=
    AlgebraicGeometry.Scheme.RationalMap.exists_specializes_ringKrullDim_le_one_of_not_mem_domain
      hP₀n u ⟨q, hqP₀⟩ hq_dom
  have hηq : P₀.ι.base z ⤳ q := by
    have h := specializes_ι_of_specializes P₀ hzq
    rwa [ι_base_apply_mk] at h
  have hη_dim : ringKrullDim ((pullback t t).presheaf.stalk (P₀.ι.base z)) ≤ 1 := by
    exact (ringKrullDim_stalk_ι P₀ z).trans_le hz_dim
  obtain ⟨nA, hA, hCM, hRS⟩ := DiagonalDimension.bprime_inputs R t y
  obtain ⟨ξ, hξy, hξ_dim, hzξ⟩ :=
    exists_specializes_diagonal_of_ringKrullDim_le_one_of_quotient_add_height t y nA hA hCM hRS
      (P₀.ι.base z) hηq hη_dim
  have hξV : ξ ∈ V :=
    AlgebraicGeometry.mem_of_ringKrullDim_stalk_le_one_of_isDiscreteValuationRing
      R t V hVη hVs ξ hξ_dim
  obtain ⟨hξP₀, hξ_dom⟩ := hu_diag ξ hξV hξy
  refine hz_dom ?_
  have hzξ' : z ⤳ (⟨(pullback.diagonal t).base ξ, hξP₀⟩ : ↥P₀) := by
    refine specializes_of_specializes_ι P₀ ?_
    rw [ι_base_apply_mk]
    exact hzξ
  exact hzξ'.mem_open u.domain.2 hξ_dom

end DiagonalDimension

end DiagonalDifferenceExtension
end NOSProofs
end AbelianVarieties

namespace GoodReductionJacobian
namespace RelativeGroupLaw

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.DiagonalDifferenceExtension

theorem exists_opens_diagonal_difference_extension
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f) [Smooth f]
        [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of R)) [Smooth t]
    (V : T.Opens) (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint R → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint R}, ∃ x ∈ Z,
        x.1 ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1, by
              rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by
            rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) :=
  DiagonalDimension.diag_assembly R G t V hVη hVs v

end RelativeGroupLaw
end GoodReductionJacobian
end

end Src_DotTwoNeronPort087

section Src_DotTwoNeronPort094

section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian

structure PartialAction (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) where

  dom : (pullback f p).Opens

  dense_dom : Dense (dom : Set ↥(pullback f p))

  hom : (dom : Scheme.{u}) ⟶ P

  hom_comp : hom ≫ p = dom.ι ≫ pullback.snd f p ≫ p

namespace PartialAction

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}

abbrev pair {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
    (x : SchemeHomOver t p) : T ⟶ pullback f p :=
  pullback.lift γ.1 x.1 (γ.2.trans x.2.symm)

def Defined (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) : Prop :=
  Set.range (pair γ x) ⊆ (a.dom : Set ↥(pullback f p))

def liftDom (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) :
    T ⟶ (a.dom : Scheme.{u}) :=
  IsOpenImmersion.lift a.dom.ι (pair γ x) (by rw [Scheme.Opens.range_ι]; exact hd)

@[simp]
theorem liftDom_ι (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) :
    a.liftDom γ x hd ≫ a.dom.ι = pair γ x :=
  IsOpenImmersion.lift_fac _ _ _

theorem liftDom_hom_comp (a : PartialAction k f p) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f) (x : SchemeHomOver t p)
    (hd : a.Defined γ x) : (a.liftDom γ x hd ≫ a.hom) ≫ p = t := by
  rw [Category.assoc, a.hom_comp, ← Category.assoc (a.liftDom γ x hd), liftDom_ι,
    ← Category.assoc, pullback.lift_snd]
  exact x.2

def act (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) : SchemeHomOver t p :=
  ⟨a.liftDom γ x hd ≫ a.hom, a.liftDom_hom_comp γ x hd⟩

@[simp]
theorem act_coe (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (x : SchemeHomOver t p) (hd : a.Defined γ x) :
    (a.act γ x hd).1 = a.liftDom γ x hd ≫ a.hom :=
  rfl

def UnitActs (a : PartialAction k f p) (L : RelativeGroupLaw k f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t p)
    (hd : a.Defined (L.one t) x), a.act (L.one t) x hd = x

def Assoc (a : PartialAction k f p) (L : RelativeGroupLaw k f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ δ : SchemeHomOver t f)
    (x : SchemeHomOver t p) (hd₁ : a.Defined δ x) (hd₂ : a.Defined γ (a.act δ x hd₁)),
    ∃ hd₃ : a.Defined (L.mul t γ δ) x, a.act γ (a.act δ x hd₁) hd₂ = a.act (L.mul t γ δ) x hd₃

def modelPoint {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of k)} (v : SchemeHomOver t (V.ι ≫ f)) : SchemeHomOver t p :=
  ⟨v.1 ≫ ι, by rw [Category.assoc, hι]; exact v.2⟩

@[simp]
theorem modelPoint_coe {V : G.Opens} (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (v : SchemeHomOver t (V.ι ≫ f)) :
    (modelPoint ι hι v).1 = v.1 ≫ ι :=
  rfl

def Compatible (a : PartialAction k f p) (L : RelativeGroupLaw k f) (V : G.Opens)
    (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f)
    (v w : SchemeHomOver t (V.ι ≫ f)),
    NeronModelInfra.schemeHomOverComp w (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
      L.mul t γ (NeronModelInfra.schemeHomOverComp v (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)) →
    ∃ hd : a.Defined γ (modelPoint ι hι v), a.act γ (modelPoint ι hι v) hd = modelPoint ι hι w

def Maximal (a : PartialAction k f p) : Prop :=
  ∀ (U' : (pullback f p).Opens) (h' : (U' : Scheme.{u}) ⟶ P) (hle : a.dom ≤ U'),
    (pullback f p).homOfLE hle ≫ h' = a.hom → U' = a.dom

def Stable (a : PartialAction k f p) (W : Set ↥P) : Prop :=
  ∀ z : ↥(a.dom : Scheme.{u}), pullback.snd f p (a.dom.ι z) ∈ W → a.hom z ∈ W

end PartialAction

end GoodReductionJacobian

end

end

section

namespace AbelianVarieties.NOSProofs.PartialActionFixedPoints

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open Topology

universe u

namespace GoodReductionJacobian
namespace PartialAction
open PartialAction
namespace EverythingActs

section Law

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

theorem inv_natural (L : RelativeGroupLaw k f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of k)) (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) :=
  L.inv_natural t t' ψ hψ x

end Law

section Group

variable {k : Type u} [Field k]

theorem irreducibleSpace_of_connectedSpace [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f) : IrreducibleSpace G := by
  obtain ⟨G₀, i, L₀, hoi, -, hirr, hrange, -⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
      k L
  have hsurj : Function.Surjective i := by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  exact hsurj.irreducibleSpace i.continuous

end Group

section Main

variable {k : Type u} [Field k]

theorem main [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsSeparated p] [LocallyOfFiniteType p]
    (a : PartialAction k f p) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (he : a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀)
    (hfix : ∀ (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hd : a.Defined γ P₀),
      a.act γ P₀ hd = P₀)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f) :
    ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
      a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
        GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀ := by
  have : IrreducibleSpace G := irreducibleSpace_of_connectedSpace f L
  have : IsReduced G :=
    AlgebraicGeometry.isReduced_of_smooth_of_field f
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨s, hs_fst, hs_snd⟩ : ∃ s : G ⟶ pullback f p,
      s ≫ pullback.fst f p = 𝟙 G ∧ s ≫ pullback.snd f p = f ≫ P₀.1 :=
    ⟨pullback.lift (𝟙 G) (f ≫ P₀.1)
        (by rw [Category.id_comp, Category.assoc, P₀.2, Category.comp_id]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hpair : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      pair γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) = γ.1 ≫ s := by
    intro T t γ
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, hs_fst, Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, hs_snd, ← Category.assoc, γ.2]
      rfl
  set Ω : G.Opens := s ⁻¹ᵁ a.dom with hΩ_def
  have hDef : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) ↔
        ∀ z : T, γ.1 z ∈ Ω := by
    intro T t γ
    unfold Defined
    rw [hpair, Set.range_subset_iff]
    exact Iff.rfl
  have hP₀1 : GoodReductionJacobian.schemeHomOverComp (𝟙 (Spec (CommRingCat.of k)))
    (Category.comp_id _) P₀ = P₀ :=
    Subtype.ext (Category.id_comp _)
  have hDefk : ∀ γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, a.Defined γ P₀ ↔ γ.1
    (IsLocalRing.closedPoint k) ∈ Ω := by
    intro γ
    rw [← hP₀1, hDef]
    constructor
    · intro h; exact h (IsLocalRing.closedPoint k)
    · intro h z; rwa [Subsingleton.elim z (IsLocalRing.closedPoint k)]
  have heΩ : (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k) ∈ Ω := (hDefk _).mp
    he
  have hkdef : ∀ γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, a.Defined γ P₀ := by
    intro γ
    let γG : SchemeHomOver f f := GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) γ
    let uG : SchemeHomOver f f := ⟨𝟙 G, Category.id_comp f⟩
    let ψ : G ⟶ G := (L.mul f γG (L.inv f uG)).1
    have hψ : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
        GoodReductionJacobian.schemeHomOverComp x.1 x.2 (L.mul f γG (L.inv f uG)) =
          L.mul (𝟙 (Spec (CommRingCat.of k))) γ (L.inv (𝟙 (Spec (CommRingCat.of k))) x) := by
      intro x
      have h1 : GoodReductionJacobian.schemeHomOverComp x.1 x.2 γG = γ := by
        apply Subtype.ext
        simp only [GoodReductionJacobian.schemeHomOverComp_coe, γG]
        rw [← Category.assoc, x.2, Category.id_comp]
      have h2 : GoodReductionJacobian.schemeHomOverComp x.1 x.2 uG = x :=
        Subtype.ext (Category.comp_id _)
      rw [L.mul_natural, inv_natural, h1, h2]
    have hψpt : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
        ψ (x.1 (IsLocalRing.closedPoint k)) = (L.mul (𝟙 (Spec (CommRingCat.of k))) γ (L.inv (𝟙 (Spec
          (CommRingCat.of k))) x)).1 (IsLocalRing.closedPoint k) := by
      intro x
      exact congrArg
        (fun φ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f =>
          φ.1.base (IsLocalRing.closedPoint k)) (hψ x)
    have hγe : L.mul (𝟙 (Spec (CommRingCat.of k))) γ (L.inv (𝟙 (Spec (CommRingCat.of k))) γ) = L.one
      (𝟙 (Spec (CommRingCat.of k))) := L.mul_inv_cancel _ _
    have hU : ((Ω ⊓ ψ ⁻¹ᵁ Ω : G.Opens) : Set G).Nonempty := by
      have h1 : (Ω : Set G).Nonempty := ⟨_, heΩ⟩
      have h2 : ((ψ ⁻¹ᵁ Ω : G.Opens) : Set G).Nonempty := by
        refine ⟨γ.1 (IsLocalRing.closedPoint k), ?_⟩
        change ψ (γ.1 (IsLocalRing.closedPoint k)) ∈ Ω
        rw [hψpt γ, hγe]
        exact heΩ
      exact nonempty_preirreducible_inter Ω.isOpen (ψ ⁻¹ᵁ Ω).isOpen h1 h2
    obtain ⟨x₀, hx₀U, hx₀c⟩ :=
      nonempty_inter_closedPoints hU (Ω ⊓ ψ ⁻¹ᵁ Ω).isOpen.isLocallyClosed
    let x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f :=
      ⟨pointOfClosedPoint f x₀ hx₀c, pointOfClosedPoint_comp f x₀ hx₀c⟩
    have hxpt : x.1 (IsLocalRing.closedPoint k) = x₀ := pointOfClosedPoint_apply f x₀ hx₀c
      (IsLocalRing.closedPoint k)
    have hxΩ : x.1 (IsLocalRing.closedPoint k) ∈ Ω := by rw [hxpt]; exact hx₀U.1
    have hδΩ : (L.mul (𝟙 (Spec (CommRingCat.of k))) γ (L.inv (𝟙 (Spec (CommRingCat.of k))) x)).1
      (IsLocalRing.closedPoint k) ∈ Ω := by
      rw [← hψpt x]
      have h : x₀ ∈ (ψ ⁻¹ᵁ Ω : G.Opens) := hx₀U.2
      rw [hxpt]
      exact h
    have hdx : a.Defined x P₀ := (hDefk x).mpr hxΩ
    have hdδ : a.Defined (L.mul (𝟙 (Spec (CommRingCat.of k))) γ (L.inv (𝟙 (Spec (CommRingCat.of k)))
      x)) P₀ := (hDefk _).mpr hδΩ
    have hfx : a.act x P₀ hdx = P₀ := hfix x hdx
    have hdδ' : a.Defined (L.mul (𝟙 (Spec (CommRingCat.of k))) γ (L.inv (𝟙 (Spec (CommRingCat.of
      k))) x)) (a.act x P₀ hdx) := by
      rw [hfx]; exact hdδ
    obtain ⟨hd3, -⟩ := ha (𝟙 (Spec (CommRingCat.of k))) (L.mul (𝟙 (Spec (CommRingCat.of k))) γ
      (L.inv (𝟙 (Spec (CommRingCat.of k))) x)) x P₀ hdx hdδ'
    have hγeq : L.mul (𝟙 (Spec (CommRingCat.of k))) (L.mul (𝟙 (Spec (CommRingCat.of k))) γ (L.inv (𝟙
      (Spec (CommRingCat.of k))) x)) x = γ := by
      rw [L.mul_assoc, L.inv_mul_cancel, L.mul_one]
    rwa [hγeq] at hd3
  have hΩ : ∀ g : G, g ∈ Ω := by
    intro g
    by_contra hg
    have hne : ((Ω : Set G)ᶜ).Nonempty := ⟨g, hg⟩
    obtain ⟨x₀, hx₀, hx₀c⟩ :=
      nonempty_inter_closedPoints hne Ω.isOpen.isClosed_compl.isLocallyClosed
    apply hx₀
    have h := (hDefk ⟨pointOfClosedPoint f x₀ hx₀c, pointOfClosedPoint_comp f x₀ hx₀c⟩).mp
      (hkdef _)
    have h' : (pointOfClosedPoint f x₀ hx₀c).base (IsLocalRing.closedPoint k) ∈ Ω := h
    exact pointOfClosedPoint_apply f x₀ hx₀c (IsLocalRing.closedPoint k) ▸ h'
  have hdT : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) :=
    (hDef t γ).mpr (fun z => hΩ _)
  refine ⟨hdT, ?_⟩
  have hsr : Set.range s ⊆ Set.range a.dom.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨g, rfl⟩
    exact hΩ g
  let s' : G ⟶ (a.dom : Scheme.{u}) := IsOpenImmersion.lift a.dom.ι s hsr
  have hs' : s' ≫ a.dom.ι = s := IsOpenImmersion.lift_fac _ _ _
  let o : G ⟶ P := s' ≫ a.hom
  have ho_p : o ≫ p = f := by
    change (s' ≫ a.hom) ≫ p = f
    rw [Category.assoc, a.hom_comp, ← Category.assoc s', hs', ← Category.assoc, hs_snd,
      Category.assoc, P₀.2, Category.comp_id]
  have hc_p : (f ≫ P₀.1) ≫ p = f := by rw [Category.assoc, P₀.2, Category.comp_id]
  have hact : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f)
      (hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀)),
      (a.act γ _ hd).1 = γ.1 ≫ o := by
    intro T t γ hd
    have hl : a.liftDom γ _ hd = γ.1 ≫ s' := by
      rw [← cancel_mono a.dom.ι, liftDom_ι, Category.assoc, hs', hpair]
    rw [act_coe, hl, Category.assoc]
  have hoc : o = f ≫ P₀.1 := by
    have : LocallyOfFiniteType (o ≫ p) := by rw [ho_p]; infer_instance
    refine ext_of_apply_eq p Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ (by rw [ho_p, hc_p])
    intro g _ hgc
    let gk : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f :=
      ⟨pointOfClosedPoint f g hgc, pointOfClosedPoint_comp f g hgc⟩
    have hdg : a.Defined gk
        (GoodReductionJacobian.schemeHomOverComp (𝟙 (Spec (CommRingCat.of k))) (Category.comp_id _)
          P₀) := by
      rw [hP₀1]; exact hkdef gk
    have hfixg : a.act gk _ hdg =
        GoodReductionJacobian.schemeHomOverComp (𝟙 (Spec (CommRingCat.of k))) (Category.comp_id _)
          P₀ := by
      have key : ∀ (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p) (hQ : Q = P₀) (hd : a.Defined
        gk Q),
          a.act gk Q hd = Q := by
        intro Q hQ hd; subst hQ; exact hfix gk hd
      exact key _ hP₀1 hdg
    have h1 : gk.1 ≫ o = gk.1 ≫ f ≫ P₀.1 := by
      rw [← hact (𝟙 (Spec (CommRingCat.of k))) gk hdg, hfixg,
        GoodReductionJacobian.schemeHomOverComp_coe,
        ← Category.assoc, gk.2]
    have h2 := congrArg
      (fun φ : Spec (CommRingCat.of k) ⟶ P => φ.base (IsLocalRing.closedPoint k)) h1
    have hgk : gk.1.base (IsLocalRing.closedPoint k) = g :=
      pointOfClosedPoint_apply f g hgc (IsLocalRing.closedPoint k)
    exact (congrArg o.base hgk).symm.trans
      (h2.trans (congrArg (f ≫ P₀.1).base hgk))
  apply Subtype.ext
  rw [hact t γ hdT, hoc, ← Category.assoc, γ.2]
  rfl

end Main

end GoodReductionJacobian.PartialAction.EverythingActs

end PartialActionFixedPoints
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.PartialActionFixedPoints
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open Topology
universe u
theorem GoodReductionJacobian.PartialAction.exists_defined_act_eq_of_forall_act_eq
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsSeparated p] [LocallyOfFiniteType p]
    (a : PartialAction k f p) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (he : a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀)
    (hfix : ∀ (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hd : a.Defined γ P₀),
      a.act γ P₀ hd = P₀)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f) :
    ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
      a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
        GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀ :=
  GoodReductionJacobian.PartialAction.EverythingActs.main f L p a ha P₀ he hfix t γ
end
end

section

namespace AbelianVarieties.NOSProofs.PartialActionTransport

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

universe u

noncomputable section

namespace GoodReductionJacobian
namespace PartialAction
open PartialAction
namespace OpTransport

section GroupLawAux

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)

theorem mul_val_congr {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of k)} (e : t = t')
    (x y : SchemeHomOver t f) (x' y' : SchemeHomOver t' f) (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t x y).1 = (L.mul t' x' y').1 := by
  subst e
  obtain rfl : x = x' := Subtype.ext hx
  obtain rfl : y = y' := Subtype.ext hy
  rfl

theorem inv_val_congr {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of k)} (e : t = t')
    (x : SchemeHomOver t f) (x' : SchemeHomOver t' f) (hx : x.1 = x'.1) :
    (L.inv t x).1 = (L.inv t' x').1 := by
  subst e
  obtain rfl : x = x' := Subtype.ext hx
  rfl

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) :=
  L.inv_natural t t' ψ hψ x

theorem inv_mul_cancel_left {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver
    t f) :
    L.mul t (L.inv t x) (L.mul t x y) = y := by
  rw [← L.mul_assoc, L.inv_mul_cancel, L.one_mul]

include L in
theorem geometricallyIrreducible [LocallyOfFiniteType f] [QuasiCompact f] [ConnectedSpace G] :
    GeometricallyIrreducible f := by
  obtain ⟨G₀, i, L₀, hoi, -, -, hgi, -, hrange, -⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent k L
  have hsurj : Function.Surjective i := by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have : IsIso i :=
    (isIso_iff_isOpenImmersion_and_epi_base i).mpr ⟨hoi, (TopCat.epi_iff_surjective _).mpr hsurj⟩
  have : MorphismProperty.RespectsIso (@GeometricallyIrreducible.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible.{u} i f).mp hgi

end GroupLawAux

section Chart

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f)
  {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  {V : G.Opens} (j : (V : Scheme.{u}) ⟶ P) (hj : j ≫ p = V.ι ≫ f)
  (a : PartialAction k f p)

abbrev GV : Scheme.{u} := pullback (pullback.snd f p) j

abbrev tGV : GV f p j ⟶ Spec (CommRingCat.of k) :=
  (pullback.fst (pullback.snd f p) j ≫ pullback.fst f p) ≫ f

def γ₀ : SchemeHomOver (tGV f p j) f :=
  ⟨pullback.fst (pullback.snd f p) j ≫ pullback.fst f p, rfl⟩

include hj in
theorem vG₀_over : (pullback.snd (pullback.snd f p) j ≫ V.ι) ≫ f = tGV f p j := by
  have h1 : pullback.snd (pullback.snd f p) j ≫ j =
      pullback.fst (pullback.snd f p) j ≫ pullback.snd f p := pullback.condition.symm
  calc (pullback.snd (pullback.snd f p) j ≫ V.ι) ≫ f
      = pullback.snd (pullback.snd f p) j ≫ (V.ι ≫ f) := Category.assoc _ _ _
    _ = pullback.snd (pullback.snd f p) j ≫ (j ≫ p) := by rw [hj]
    _ = (pullback.snd (pullback.snd f p) j ≫ j) ≫ p := (Category.assoc _ _ _).symm
    _ = (pullback.fst (pullback.snd f p) j ≫ pullback.snd f p) ≫ p := by rw [h1]
    _ = pullback.fst (pullback.snd f p) j ≫ (pullback.fst f p ≫ f) := by
        rw [Category.assoc, ← pullback.condition]
    _ = tGV f p j := (Category.assoc _ _ _).symm

def vG₀ : SchemeHomOver (tGV f p j) f :=
  ⟨pullback.snd (pullback.snd f p) j ≫ V.ι, vG₀_over f p j hj⟩

def v₀ : SchemeHomOver (tGV f p j) (V.ι ≫ f) :=
  ⟨pullback.snd (pullback.snd f p) j, by rw [← Category.assoc]; exact vG₀_over f p j hj⟩

def m₀ : SchemeHomOver (tGV f p j) f := L.mul _ (γ₀ f p j) (vG₀ f p j hj)

abbrev Wch : (GV f p j).Opens := (m₀ f L p j hj).1 ⁻¹ᵁ V

abbrev tWch : ((Wch f L p j hj : (GV f p j).Opens) : Scheme.{u}) ⟶ Spec (CommRingCat.of k) :=
  (Wch f L p j hj).ι ≫ tGV f p j

def γW : SchemeHomOver (tWch f L p j hj) f := schemeHomOverComp (Wch f L p j hj).ι rfl (γ₀ f p j)

def vW : SchemeHomOver (tWch f L p j hj) (V.ι ≫ f) := schemeHomOverComp (Wch f L p j hj).ι rfl (v₀ f
    p j hj)

def vGW : SchemeHomOver (tWch f L p j hj) f := schemeHomOverComp (Wch f L p j hj).ι rfl (vG₀ f p j
    hj)

theorem range_Wι_m₀ : Set.range ((Wch f L p j hj).ι ≫ (m₀ f L p j hj).1) ⊆ Set.range V.ι := by
  rintro _ ⟨w, rfl⟩
  rw [Scheme.Opens.range_ι]
  exact w.2

def wW : SchemeHomOver (tWch f L p j hj) (V.ι ≫ f) :=
  ⟨IsOpenImmersion.lift V.ι _ (range_Wι_m₀ f L p j hj), by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, (m₀ f L p j hj).2]⟩

theorem wW_ι : (wW f L p j hj).1 ≫ V.ι = (Wch f L p j hj).ι ≫ (m₀ f L p j hj).1 :=
  IsOpenImmersion.lift_fac _ _ _

theorem compat_hyp :
    NeronModelInfra.schemeHomOverComp (wW f L p j hj) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
      L.mul _ (γW f L p j hj)
        (NeronModelInfra.schemeHomOverComp (vW f L p j hj) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f))
          := by
  have e : NeronModelInfra.schemeHomOverComp (vW f L p j hj) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f)
    f) =
      vGW f L p j hj :=
    Subtype.ext (by simp only [vW, vGW, v₀, vG₀, GoodReductionJacobian.schemeHomOverComp_coe,
      NeronModelInfra.schemeHomOverComp_coe, Category.assoc])
  rw [e]
  apply Subtype.ext
  rw [NeronModelInfra.schemeHomOverComp_coe, wW_ι]
  change _ = (L.mul _ (schemeHomOverComp _ rfl (γ₀ f p j)) (schemeHomOverComp _ rfl (vG₀ f p j
    hj))).1
  rw [← L.mul_natural]
  rfl

variable (hc : a.Compatible L V j hj)

include hc in
theorem definedW : a.Defined (γW f L p j hj) (modelPoint j hj (vW f L p j hj)) :=
  (hc _ _ _ _ (compat_hyp f L p j hj)).choose

include hc in
theorem actW : a.act _ _ (definedW f L p j hj a hc) = modelPoint j hj (wW f L p j hj) :=
  (hc _ _ _ _ (compat_hyp f L p j hj)).choose_spec

def θd : ((Wch f L p j hj : (GV f p j).Opens) : Scheme.{u}) ⟶ (a.dom : Scheme.{u}) :=
  a.liftDom _ _ (definedW f L p j hj a hc)

theorem θd_ι : θd f L p j hj a hc ≫ a.dom.ι = (Wch f L p j hj).ι ≫ pullback.fst _ _ := by
  change a.liftDom (γW f L p j hj) (modelPoint j hj (vW f L p j hj))
    (definedW f L p j hj a hc) ≫ a.dom.ι = _
  rw [liftDom_ι]
  apply pullback.hom_ext
  · erw [pullback.lift_fst]
    simp only [γW, γ₀, GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc]
  · erw [pullback.lift_snd]
    simp only [modelPoint_coe, vW, v₀, GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc]
    rw [pullback.condition]

theorem θd_hom : θd f L p j hj a hc ≫ a.hom = (wW f L p j hj).1 ≫ j := by
  have := congrArg Subtype.val (actW f L p j hj a hc)
  simp only [act_coe, modelPoint_coe] at this
  exact this

scoped instance [IsOpenImmersion j] : IsOpenImmersion (θd f L p j hj a hc) := by
  have : IsOpenImmersion (θd f L p j hj a hc ≫ a.dom.ι) := by
    rw [θd_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ a.dom.ι

def σX : (V : Scheme.{u}) ⟶ pullback f p :=
  pullback.lift (L.one (V.ι ≫ f)).1 j (by rw [(L.one (V.ι ≫ f)).2, hj])

def σ : (V : Scheme.{u}) ⟶ GV f p j :=
  pullback.lift (σX f L p j hj) (𝟙 _) (by
    rw [Category.id_comp]; exact pullback.lift_snd _ _ _)

theorem σ_m₀ : σ f L p j hj ≫ (m₀ f L p j hj).1 = V.ι := by
  have hfst : σ f L p j hj ≫ pullback.fst (pullback.snd f p) j = σX f L p j hj :=
    pullback.lift_fst _ _ _
  have hsnd : σ f L p j hj ≫ pullback.snd (pullback.snd f p) j = 𝟙 _ :=
    pullback.lift_snd _ _ _
  have hσG : σ f L p j hj ≫ (γ₀ f p j).1 = (L.one (V.ι ≫ f)).1 := by
    change σ f L p j hj ≫ (pullback.fst _ _ ≫ pullback.fst f p) = _
    rw [← Category.assoc, hfst]
    exact pullback.lift_fst _ _ _
  have hσV : σ f L p j hj ≫ (vG₀ f p j hj).1 = V.ι := by
    change σ f L p j hj ≫ (pullback.snd _ _ ≫ V.ι) = _
    rw [← Category.assoc, hsnd, Category.id_comp]
  have et : σ f L p j hj ≫ tGV f p j = V.ι ≫ f := by
    change σ f L p j hj ≫ ((γ₀ f p j).1 ≫ f) = _
    rw [← Category.assoc, hσG]
    exact (L.one (V.ι ≫ f)).2
  have h1 : (schemeHomOverComp (σ f L p j hj) rfl (m₀ f L p j hj)).1 =
      (L.mul _ (L.one (V.ι ≫ f)) (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)).1 := by
    rw [m₀, L.mul_natural]
    exact mul_val_congr L et _ _ _ _ hσG hσV
  rw [L.one_mul] at h1
  exact h1

scoped instance [Nonempty (V : Scheme.{u})] : Nonempty ((Wch f L p j hj : (GV f p j).Opens) :
    Scheme.{u}) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
  refine ⟨⟨σ f L p j hj v, ?_⟩⟩
  change (m₀ f L p j hj).1 (σ f L p j hj v) ∈ (V : Set G)
  rw [← Scheme.Hom.comp_apply, σ_m₀]
  exact v.2

end Chart

section Generic

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}

theorem act_congr (a : PartialAction k f p) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {γ γ' : SchemeHomOver t f} {x x' : SchemeHomOver t p} (eγ : γ = γ') (ex : x = x')
    (hd : a.Defined γ x) (hd' : a.Defined γ' x') : a.act γ x hd = a.act γ' x' hd' := by
  subst eγ ex; rfl

theorem compatible_restrict (L : RelativeGroupLaw k f) (a : PartialAction k f p)
    {V V' : G.Opens} (hV' : V' ≤ V) (ι₀ : (V : Scheme.{u}) ⟶ P) (hι₀ : ι₀ ≫ p = V.ι ≫ f)
    (hc : a.Compatible L V ι₀ hι₀)
    (hj : (G.homOfLE hV' ≫ ι₀) ≫ p = V'.ι ≫ f) :
    a.Compatible L V' (G.homOfLE hV' ≫ ι₀) hj := by
  intro T t γ v w hvw
  let vV : SchemeHomOver t (V.ι ≫ f) := ⟨v.1 ≫ G.homOfLE hV', by
    rw [Category.assoc, ← Category.assoc (G.homOfLE hV'), Scheme.homOfLE_ι]; exact v.2⟩
  let wV : SchemeHomOver t (V.ι ≫ f) := ⟨w.1 ≫ G.homOfLE hV', by
    rw [Category.assoc, ← Category.assoc (G.homOfLE hV'), Scheme.homOfLE_ι]; exact w.2⟩
  have hvw' : NeronModelInfra.schemeHomOverComp wV (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
      L.mul t γ (NeronModelInfra.schemeHomOverComp vV (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f)) :=
        by
    have e1 : NeronModelInfra.schemeHomOverComp wV (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
        NeronModelInfra.schemeHomOverComp w (⟨V'.ι, rfl⟩ : SchemeHomOver (V'.ι ≫ f) f) :=
      Subtype.ext (by simp only [wV, NeronModelInfra.schemeHomOverComp_coe,
        Category.assoc, Scheme.homOfLE_ι])
    have e2 : NeronModelInfra.schemeHomOverComp vV (⟨V.ι, rfl⟩ : SchemeHomOver (V.ι ≫ f) f) =
        NeronModelInfra.schemeHomOverComp v (⟨V'.ι, rfl⟩ : SchemeHomOver (V'.ι ≫ f) f) :=
      Subtype.ext (by simp only [vV, NeronModelInfra.schemeHomOverComp_coe,
        Category.assoc, Scheme.homOfLE_ι])
    rw [e1, e2]; exact hvw
  obtain ⟨hd, hact⟩ := hc t γ vV wV hvw'
  have ev : modelPoint ι₀ hι₀ vV = modelPoint (G.homOfLE hV' ≫ ι₀) hj v := Subtype.ext (by simp only
    [modelPoint_coe, vV, Category.assoc])
  have ew : modelPoint ι₀ hι₀ wV = modelPoint (G.homOfLE hV' ≫ ι₀) hj w := Subtype.ext (by simp only
    [modelPoint_coe, wV, Category.assoc])
  rw [ev] at hd
  refine ⟨hd, ?_⟩
  rw [← ew, ← hact]
  exact act_congr a rfl ev.symm _ _

theorem eq_of_comp_eq_of_isIso_restrict {T P'' : Scheme.{u}} (β : P'' ⟶ P) (W : P.Opens) [IsIso (β
    ∣_ W)]
    (m₁ m₂ : T ⟶ P'') (h : m₁ ≫ β = m₂ ≫ β) (hW : Set.range (m₁ ≫ β) ⊆ (W : Set P)) : m₁ = m₂ := by
  have h₁ : Set.range m₁ ⊆ Set.range (β ⁻¹ᵁ W).ι := by
    rintro _ ⟨t, rfl⟩; rw [Scheme.Opens.range_ι]
    change β (m₁ t) ∈ (W : Set P)
    rw [← Scheme.Hom.comp_apply]; exact hW ⟨t, rfl⟩
  have h₂ : Set.range m₂ ⊆ Set.range (β ⁻¹ᵁ W).ι := by
    rintro _ ⟨t, rfl⟩; rw [Scheme.Opens.range_ι]
    change β (m₂ t) ∈ (W : Set P)
    rw [← Scheme.Hom.comp_apply, ← h]; exact hW ⟨t, rfl⟩
  let n₁ := IsOpenImmersion.lift (β ⁻¹ᵁ W).ι m₁ h₁
  let n₂ := IsOpenImmersion.lift (β ⁻¹ᵁ W).ι m₂ h₂
  have hn₁ : n₁ ≫ (β ⁻¹ᵁ W).ι = m₁ := IsOpenImmersion.lift_fac _ _ _
  have hn₂ : n₂ ≫ (β ⁻¹ᵁ W).ι = m₂ := IsOpenImmersion.lift_fac _ _ _
  have : n₁ ≫ (β ∣_ W) = n₂ ≫ (β ∣_ W) := by
    rw [← cancel_mono W.ι, Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      hn₁,
      ← Category.assoc, hn₂, h]
  rw [cancel_mono] at this
  rw [← hn₁, ← hn₂, this]

end Generic

end OpTransport
end PartialAction
end GoodReductionJacobian

end

open PartialAction
end PartialActionTransport
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.PartialActionTransport
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
universe u
open GoodReductionJacobian.PartialAction
open GoodReductionJacobian.PartialAction.OpTransport in
theorem GoodReductionJacobian.PartialAction.base_hom_eq_of_compatible_of_isIso_stalkMap
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι₀ : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι₀]
    (hι₀ : ι₀ ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι₀ hι₀)
    (w : P) (ζ : ↥(pullback f p)) (_hζ : ζ ∈ a.dom)
    (hζcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w})
    {P'' : Scheme.{u}} (p'' : P'' ⟶ Spec (CommRingCat.of k)) [IsIntegral P''] [IsSeparated p'']
    [LocallyOfFiniteType p'']
    (β : P'' ⟶ P) (hβ : β ≫ p = p'') (W : P.Opens) [IsIso (β ∣_ W)]
    (U' : (pullback f p).Opens) (hU' : U' ≤ a.dom) (hζU' : ζ ∈ U')
    (α' : (U' : Scheme.{u}) ⟶ P'') (hα' : α' ≫ β = (pullback f p).homOfLE hU' ≫ a.hom)
    {P' : Scheme.{u}} [IsIntegral P'] (ν : P' ⟶ P'') [IsIso ((ν ≫ β) ∣_ W)]
    (V' : G.Opens) [Nonempty (V' : Scheme.{u})] (hV' : V' ≤ V)
    (hV'W : Set.range (G.homOfLE hV' ≫ ι₀).base ⊆ (W : Set P))
    (ι' : (V' : Scheme.{u}) ⟶ P') [IsOpenImmersion ι'] (hι'ι₀ : ι' ≫ ν ≫ β = G.homOfLE hV' ≫ ι₀)
    (hι' : ι' ≫ (ν ≫ β) ≫ p = V'.ι ≫ f)
    (a' : PartialAction k f ((ν ≫ β) ≫ p)) (hc' : a'.Compatible L V' ι' hι')
    (w' : P') (hπw' : (ν ≫ β).base w' = w) (_hiso : IsIso ((ν ≫ β).stalkMap w'))
    (ζ' : ↥(pullback f ((ν ≫ β) ≫ p))) (hζ' : ζ' ∈ a'.dom)
    (hζ'cl : closure ({ζ'} : Set ↥(pullback f ((ν ≫ β) ≫ p))) =
      (pullback.snd f ((ν ≫ β) ≫ p)).base ⁻¹' closure {w'}) :
    ν.base (a'.hom.base ⟨ζ', hζ'⟩) = α'.base ⟨ζ, hζU'⟩ := by
  obtain ⟨PiM, hPi₁, hPi₂⟩ : ∃ PiM : pullback f ((ν ≫ β) ≫ p) ⟶ pullback f p,
      PiM ≫ pullback.fst f p = pullback.fst _ _ ∧ PiM ≫ pullback.snd f p = pullback.snd _ _ ≫ (ν ≫
        β) :=
    ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (ν ≫ β)) (by rw [pullback.condition]; simp
      only [Category.assoc]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have : GeometricallyIrreducible f := geometricallyIrreducible L
  have : IrreducibleSpace ↥(pullback f p) := inferInstance
  have : IrreducibleSpace ↥(pullback f ((ν ≫ β) ≫ p)) := inferInstance
  have hPiζ : PiM ζ' = ζ := by
    have hcl : closure ({PiM ζ'} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w} :=
      by
      apply subset_antisymm
      · apply closure_minimal _ ((isClosed_closure).preimage (pullback.snd f p).continuous)
        rintro _ rfl
        change (pullback.snd f p) (PiM ζ') ∈ closure {w}
        rw [← Scheme.Hom.comp_apply, hPi₂, Scheme.Hom.comp_apply, ← hπw']
        have h1 : (pullback.snd f ((ν ≫ β) ≫ p)) ζ' ∈ closure {w'} := by
          rw [← Set.mem_preimage, ← hζ'cl]; exact subset_closure rfl
        have h2 := image_closure_subset_closure_image (ν ≫ β).continuous ⟨_, h1, rfl⟩
        rwa [Set.image_singleton] at h2
      · intro x hx
        rw [mem_closure_iff]
        intro O hO hxO
        have hsO : IsOpen ((pullback.snd f p).base '' O) := (pullback.snd f p).isOpenMap O hO
        have hw : w ∈ (pullback.snd f p).base '' O := by
          have hx' : (pullback.snd f p) x ∈ closure {w} := hx
          rw [mem_closure_iff] at hx'
          obtain ⟨y, hy, hy'⟩ := hx' _ hsO ⟨x, hxO, rfl⟩
          rw [Set.mem_singleton_iff] at hy'
          rw [← hy']; exact hy
        obtain ⟨x₀, hx₀O, hx₀⟩ := hw
        obtain ⟨z₀, hz₀₁, hz₀₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f p)
          (g := ν ≫ β) x₀ w'
          (by rw [hx₀]; exact hπw'.symm)
        have he : (pullbackLeftPullbackSndIso f p (ν ≫ β)).hom ≫ PiM = pullback.fst _ _ := by
          apply pullback.hom_ext
          · rw [Category.assoc, hPi₁, pullbackLeftPullbackSndIso_hom_fst]
          · rw [Category.assoc, hPi₂, ← Category.assoc, pullbackLeftPullbackSndIso_hom_snd,
            pullback.condition]
        have hz' : (pullbackLeftPullbackSndIso f p (ν ≫ β)).hom z₀ ∈ closure ({ζ'} : Set _) := by
          rw [hζ'cl, Set.mem_preimage, ← Scheme.Hom.comp_apply, pullbackLeftPullbackSndIso_hom_snd,
            hz₀₂]
          exact subset_closure rfl
        rw [mem_closure_iff] at hz'
        obtain ⟨y, hy, hy'⟩ := hz' (PiM.base ⁻¹' O) (hO.preimage PiM.continuous) (by
          change PiM ((pullbackLeftPullbackSndIso f p (ν ≫ β)).hom z₀) ∈ O
          rw [← Scheme.Hom.comp_apply, he, hz₀₁]; exact hx₀O)
        rw [Set.mem_singleton_iff] at hy'
        rw [hy'] at hy
        exact ⟨_, hy, rfl⟩
    exact (inseparable_iff_closure_eq.mpr (hcl.trans hζcl.symm)).eq
  let D' : (pullback f ((ν ≫ β) ≫ p)).Opens := a'.dom ⊓ PiM ⁻¹ᵁ U'
  have hζ'D : ζ' ∈ D' := ⟨hζ', by change PiM ζ' ∈ (U' : Set _); rw [hPiζ]; exact hζU'⟩
  have : Nonempty (D' : Scheme.{u}) := ⟨⟨ζ', hζ'D⟩⟩
  have : IrreducibleSpace (D' : Scheme.{u}) := D'.ι.isOpenEmbedding.irreducibleSpace
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : (D' : Scheme.{u}) ⟶ (a'.dom : Scheme.{u}), e₁ ≫ a'.dom.ι = D'.ι :=
    ⟨(pullback f ((ν ≫ β) ≫ p)).homOfLE inf_le_left, Scheme.homOfLE_ι _ _⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : (D' : Scheme.{u}) ⟶ (U' : Scheme.{u}), lam ≫ U'.ι = D'.ι ≫ PiM :=
    ⟨IsOpenImmersion.lift U'.ι (D'.ι ≫ PiM) (by
      rintro _ ⟨d, rfl⟩; rw [Scheme.Opens.range_ι]; exact d.2.2), IsOpenImmersion.lift_fac _ _ _⟩
  let φ₁ : (D' : Scheme.{u}) ⟶ P'' := e₁ ≫ a'.hom ≫ ν
  let φ₂ : (D' : Scheme.{u}) ⟶ P'' := lam ≫ α'
  have hc1 : pullback.snd f ((ν ≫ β) ≫ p) ≫ (ν ≫ β) ≫ p = pullback.fst f ((ν ≫ β) ≫ p) ≫ f :=
    pullback.condition.symm
  have hc2 : pullback.snd f p ≫ p = pullback.fst f p ≫ f := pullback.condition.symm
  have hφ₁ : φ₁ ≫ p'' = D'.ι ≫ pullback.fst _ _ ≫ f := by
    have h3 : a'.hom ≫ ν ≫ β ≫ p = a'.dom.ι ≫ pullback.fst _ _ ≫ f := by
      rw [show ν ≫ β ≫ p = (ν ≫ β) ≫ p by simp only [Category.assoc], a'.hom_comp, hc1]
    simp only [φ₁, Category.assoc]
    rw [← hβ, h3, ← Category.assoc e₁, he₁]
  have hφ₂ : φ₂ ≫ p'' = D'.ι ≫ pullback.fst _ _ ≫ f := by
    simp only [φ₂, Category.assoc]
    calc lam ≫ α' ≫ p'' = lam ≫ α' ≫ β ≫ p := by rw [← hβ]
      _ = lam ≫ ((pullback f p).homOfLE hU' ≫ a.hom) ≫ p := by rw [← Category.assoc α', hα']
      _ = lam ≫ (pullback f p).homOfLE hU' ≫ a.dom.ι ≫ pullback.snd f p ≫ p := by
          rw [Category.assoc ((pullback f p).homOfLE hU') a.hom p, a.hom_comp]
      _ = lam ≫ U'.ι ≫ pullback.snd f p ≫ p := by
          rw [← Category.assoc ((pullback f p).homOfLE hU'), Scheme.homOfLE_ι]
      _ = (lam ≫ U'.ι) ≫ pullback.fst f p ≫ f := by rw [hc2]; exact (Category.assoc lam U'.ι _).symm
      _ = (D'.ι ≫ PiM) ≫ pullback.fst f p ≫ f := by rw [hlam]
      _ = D'.ι ≫ pullback.fst _ _ ≫ f := by
          rw [Category.assoc D'.ι PiM, ← Category.assoc PiM (pullback.fst f p) f, hPi₁]
  let ψ : (D' : Scheme.{u}) ⟶ pullback p'' p'' := pullback.lift φ₁ φ₂ (hφ₁.trans hφ₂.symm)
  have hS : IsClosed (ψ.base ⁻¹' Set.range (pullback.diagonal p'')) :=
    (pullback.diagonal p'').isClosedEmbedding.isClosed_range.preimage ψ.continuous
  let Wc := Wch f L ((ν ≫ β) ≫ p) ι' hι'
  let θ' := θd f L ((ν ≫ β) ≫ p) ι' hι' a' hc'
  have hθ'ι := θd_ι f L ((ν ≫ β) ≫ p) ι' hι' a' hc'
  have hθ'hom := θd_hom f L ((ν ≫ β) ≫ p) ι' hι' a' hc'
  have hjV : (G.homOfLE hV' ≫ ι₀) ≫ p = V'.ι ≫ f := by
    rw [Category.assoc, hι₀, ← Category.assoc, Scheme.homOfLE_ι]
  have hcV : a.Compatible L V' (G.homOfLE hV' ≫ ι₀) hjV := compatible_restrict L a hV' ι₀ hι₀ hc hjV
  obtain ⟨hd₂, hact₂⟩ := hcV (tWch f L ((ν ≫ β) ≫ p) ι' hι') (γW f L ((ν ≫ β) ≫ p) ι' hι') (vW f L
    ((ν ≫ β) ≫ p) ι' hι')
    (wW f L ((ν ≫ β) ≫ p) ι' hι') (compat_hyp f L ((ν ≫ β) ≫ p) ι' hι')
  let θ₂ := a.liftDom _ _ hd₂
  have hθ₂ι : θ₂ ≫ a.dom.ι = (Wc.ι ≫ pullback.fst _ _) ≫ PiM := by
    rw [liftDom_ι]
    apply pullback.hom_ext
    · erw [pullback.lift_fst]
      rw [Category.assoc _ PiM (pullback.fst f p), hPi₁]
      simp only [GoodReductionJacobian.PartialAction.OpTransport.γW,
        GoodReductionJacobian.PartialAction.OpTransport.γ₀,
        GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc]
      rfl
    · erw [pullback.lift_snd]
      rw [Category.assoc _ PiM (pullback.snd f p), hPi₂, modelPoint_coe]
      simp only [GoodReductionJacobian.PartialAction.OpTransport.vW,
        GoodReductionJacobian.PartialAction.OpTransport.v₀,
        GoodReductionJacobian.schemeHomOverComp_coe, Category.assoc]
      rw [← hι'ι₀, pullback.condition_assoc]
  have hθ₂hom : θ₂ ≫ a.hom = (wW f L ((ν ≫ β) ≫ p) ι' hι').1 ≫ G.homOfLE hV' ≫ ι₀ := by
    have := congrArg Subtype.val hact₂
    simp only [act_coe, modelPoint_coe] at this
    exact this
  let W₀ : Wc.toScheme.Opens := ((Wc.ι ≫ pullback.fst _ _) ≫ PiM) ⁻¹ᵁ U'
  have hW₀ne : Nonempty (W₀ : Scheme.{u}) := by
    have h1 : IsOpen (Set.range (Wc.ι ≫ pullback.fst (pullback.snd f ((ν ≫ β) ≫ p)) ι').base) :=
      (Wc.ι ≫ pullback.fst _ _).isOpenEmbedding.isOpen_range
    have h2 : (Set.range (Wc.ι ≫ pullback.fst (pullback.snd f ((ν ≫ β) ≫ p)) ι').base).Nonempty :=
      Set.range_nonempty _
    have h3 : IsOpen (PiM.base ⁻¹' (U' : Set _)) := U'.2.preimage PiM.continuous
    have h4 : (PiM.base ⁻¹' (U' : Set _)).Nonempty := ⟨ζ', by
      change PiM ζ' ∈ (U' : Set _)
      rw [hPiζ]
      exact hζU'⟩
    obtain ⟨x, ⟨y, rfl⟩, hx2⟩ := nonempty_preirreducible_inter h1 h3 h2 h4
    exact ⟨⟨y, hx2⟩⟩
  obtain ⟨θD, hθD⟩ : ∃ θD : (W₀ : Scheme.{u}) ⟶ (D' : Scheme.{u}), θD ≫ D'.ι = W₀.ι ≫ Wc.ι ≫
    pullback.fst _ _ :=
    ⟨IsOpenImmersion.lift D'.ι (W₀.ι ≫ Wc.ι ≫ pullback.fst _ _) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨?_, ?_⟩
      · change (Wc.ι ≫ pullback.fst _ _) (W₀.ι x) ∈ (a'.dom : Set _)
        rw [← hθ'ι, Scheme.Hom.comp_apply]
        exact (θ' _).2
      · change PiM ((Wc.ι ≫ pullback.fst _ _) (W₀.ι x)) ∈ (U' : Set _)
        rw [← Scheme.Hom.comp_apply]
        exact x.2), IsOpenImmersion.lift_fac _ _ _⟩
  have : IsOpenImmersion θD := by
    have : IsOpenImmersion (θD ≫ D'.ι) := by rw [hθD]; infer_instance
    exact IsOpenImmersion.of_comp _ D'.ι
  have hE₁ : θD ≫ e₁ = W₀.ι ≫ θ' := by
    rw [← cancel_mono a'.dom.ι]
    simp only [Category.assoc]
    rw [he₁, hθD, hθ'ι]
  have hE₂ : θD ≫ lam ≫ (pullback f p).homOfLE hU' = W₀.ι ≫ θ₂ := by
    rw [← cancel_mono a.dom.ι]
    simp only [Category.assoc]
    rw [Scheme.homOfLE_ι, hlam, ← Category.assoc θD D'.ι PiM, hθD, hθ₂ι]
    simp only [Category.assoc]
  have l1 : (θD ≫ φ₁) ≫ β = W₀.ι ≫ (wW f L ((ν ≫ β) ≫ p) ι' hι').1 ≫ G.homOfLE hV' ≫ ι₀ := by
    simp only [φ₁, Category.assoc]
    rw [← Category.assoc θD e₁, hE₁, Category.assoc W₀.ι θ', ← Category.assoc θ' a'.hom, hθ'hom,
      Category.assoc (wW f L ((ν ≫ β) ≫ p) ι' hι').1 ι', hι'ι₀]
  have l2 : (θD ≫ φ₂) ≫ β = W₀.ι ≫ (wW f L ((ν ≫ β) ≫ p) ι' hι').1 ≫ G.homOfLE hV' ≫ ι₀ := by
    simp only [φ₂, Category.assoc]
    rw [hα', ← Category.assoc lam ((pullback f p).homOfLE hU') a.hom, ← Category.assoc θD (lam ≫ _)
      a.hom, hE₂,
      Category.assoc W₀.ι θ₂ a.hom, hθ₂hom]
  have hkey : θD ≫ φ₁ = θD ≫ φ₂ := by
    apply eq_of_comp_eq_of_isIso_restrict β W
    · rw [l1, l2]
    · rintro _ ⟨x, rfl⟩
      rw [l1, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact hV'W ⟨_, rfl⟩
  have hmor : (θD ≫ φ₁) ≫ pullback.diagonal p'' = θD ≫ ψ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      erw [pullback.lift_fst]
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      erw [pullback.lift_snd]
      exact hkey
  have hsub : Set.range θD.base ⊆ ψ.base ⁻¹' Set.range (pullback.diagonal p'') := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(θD ≫ φ₁) x, ?_⟩
    change (pullback.diagonal p'') ((θD ≫ φ₁) x) = ψ (θD x)
    rw [← Scheme.Hom.comp_apply, hmor, Scheme.Hom.comp_apply]
  have huniv : ψ.base ⁻¹' Set.range (pullback.diagonal p'') = Set.univ := by
    have hopen : IsOpen (Set.range θD.base) := θD.isOpenEmbedding.isOpen_range
    have hdense : Dense (Set.range θD.base) := hopen.dense (Set.range_nonempty _)
    apply Set.eq_univ_of_univ_subset
    rw [← hdense.closure_eq]
    exact hS.closure_subset_iff.mpr hsub
  have hz : (⟨ζ', hζ'D⟩ : ↥(D' : Scheme.{u})) ∈ ψ.base ⁻¹' Set.range (pullback.diagonal p'') := by
    rw [huniv]; trivial
  obtain ⟨d, hd⟩ := hz
  have h1 := congrArg (pullback.fst p'' p'').base hd
  have h2 := congrArg (pullback.snd p'' p'').base hd
  change (pullback.diagonal p'' ≫ pullback.fst p'' p'') d =
    (ψ ≫ pullback.fst p'' p'') ⟨ζ', hζ'D⟩ at h1
  change (pullback.diagonal p'' ≫ pullback.snd p'' p'') d =
    (ψ ≫ pullback.snd p'' p'') ⟨ζ', hζ'D⟩ at h2
  rw [pullback.diagonal_fst] at h1
  rw [pullback.diagonal_snd] at h2
  erw [pullback.lift_fst] at h1
  erw [pullback.lift_snd] at h2
  have hid : ∀ y : ↥P'', (𝟙 P'' : P'' ⟶ P'') y = y := fun y => by
    rw [Scheme.Hom.id_base]; rfl
  rw [hid] at h1 h2
  have hζ₁ : e₁ ⟨ζ', hζ'D⟩ = ⟨ζ', hζ'⟩ := by
    apply Subtype.ext
    change (e₁ ≫ a'.dom.ι) ⟨ζ', hζ'D⟩ = ζ'
    rw [he₁]; rfl
  have hζ₂ : lam ⟨ζ', hζ'D⟩ = ⟨ζ, hζU'⟩ := by
    apply Subtype.ext
    change (lam ≫ U'.ι) ⟨ζ', hζ'D⟩ = ζ
    rw [hlam]
    exact hPiζ
  have e₁' : φ₁ ⟨ζ', hζ'D⟩ = ν (a'.hom ⟨ζ', hζ'⟩) := by
    exact congrArg (fun z : ↥(a'.dom : Scheme.{u}) => ν.base (a'.hom.base z)) hζ₁
  have e₂' : φ₂ ⟨ζ', hζ'D⟩ = α' ⟨ζ, hζU'⟩ := by
    exact congrArg α'.base hζ₂
  change ν (a'.hom ⟨ζ', hζ'⟩) = α' ⟨ζ, hζU'⟩
  rw [← e₁', ← e₂', ← h1, ← h2]
end
end

section

namespace AbelianVarieties.NOSProofs.PartialActionSpecialization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open Topology

universe u

end PartialActionSpecialization
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.PartialActionSpecialization
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open Topology
universe u
theorem
    GoodReductionJacobian.PartialAction.closure_image_preimage_closure_eq_closure_singleton
    {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} (a : PartialAction k f p)
    (Z : Set ↥P) (ζ : ↥(pullback f p)) (hζ : ζ ∈ a.dom)
    (hζcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure Z) :
    closure (a.hom.base '' ((a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure Z)) =
      closure ({a.hom.base ⟨ζ, hζ⟩} : Set ↥P) := by
  let ζd : ↥(a.dom : Scheme.{u}) := ⟨ζ, hζ⟩
  change closure (a.hom.base '' ((a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure Z)) =
    closure ({a.hom.base ζd} : Set ↥P)
  have himg : a.dom.ι.base '' ({ζd} : Set ↥(a.dom : Scheme.{u})) = {ζ} := by
    rw [Set.image_singleton]
    rfl
  have hpre : (a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure Z =
      closure ({ζd} : Set ↥(a.dom : Scheme.{u})) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, ← hζcl,
      a.dom.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
    congr 2
    exact himg.symm
  rw [hpre]
  apply le_antisymm
  · have hmap : a.hom.base '' closure ({ζd} : Set ↥(a.dom : Scheme.{u})) ⊆
        closure ({a.hom.base ζd} : Set ↥P) := by
      simpa only [Set.image_singleton] using
        (image_closure_subset_closure_image a.hom.base.hom.continuous
          (s := ({ζd} : Set ↥(a.dom : Scheme.{u}))))
    exact closure_minimal hmap isClosed_closure
  · exact closure_mono (Set.singleton_subset_iff.2 ⟨_, subset_closure rfl, rfl⟩)
end
end

end Src_DotTwoNeronPort094
