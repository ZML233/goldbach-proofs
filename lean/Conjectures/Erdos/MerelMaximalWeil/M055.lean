import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.HomCongr
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Homeomorph.Lemmas
import Conjectures.Erdos.MerelMaximalWeil.M003
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M027
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M035
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M045
import Conjectures.Erdos.MerelMaximalWeil.M047
import Conjectures.Erdos.MerelMaximalWeil.M048
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M118

section Src_DotTwoEtaleMultiplicationDraft

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension

open KaehlerDifferential
open Algebra
open TensorProduct
open Algebra.TensorProduct

universe u

namespace R1NeronObjE4

section algebra

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

theorem subsingleton_kaehler_of_surjective
    (h : Function.Surjective (KaehlerDifferential.mapBaseChange R S T)) :
    Subsingleton Ω[T⁄S] := by
  have hex := KaehlerDifferential.exact_mapBaseChange_map R S T
  have hsurj := KaehlerDifferential.map_surjective R S T
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  have ha : KaehlerDifferential.map R S T T a' = 0 := by
    obtain ⟨x, rfl⟩ := h a'
    exact hex.apply_apply_eq_zero x
  have hb : KaehlerDifferential.map R S T T b' = 0 := by
    obtain ⟨x, rfl⟩ := h b'
    exact hex.apply_apply_eq_zero x
  rw [ha, hb]

theorem formallyEtale_of_formallySmooth_of_bijective [Algebra.FormallySmooth R T]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  have hΩ : Subsingleton Ω[T⁄S] := subsingleton_kaehler_of_surjective h.2
  have : Algebra.FormallyUnramified S T := ⟨hΩ⟩
  have hδ : ∀ x, Algebra.H1Cotangent.δ R S T x = 0 := by
    intro x
    have hex := Algebra.H1Cotangent.exact_δ_mapBaseChange R S T
    have hmem : Algebra.H1Cotangent.δ R S T x ∈
        LinearMap.ker (KaehlerDifferential.mapBaseChange R S T) := by
      rw [LinearMap.mem_ker]
      exact hex.apply_apply_eq_zero x
    rwa [LinearMap.ker_eq_bot.mpr h.1, Submodule.mem_bot] at hmem
  have hH1 : Subsingleton (Algebra.H1Cotangent S T) := by
    refine ⟨fun a b => ?_⟩
    have hex := Algebra.H1Cotangent.exact_map_δ R S T
    have ha : a ∈ Set.range (Algebra.H1Cotangent.map R S T T) := (hex a).mp (hδ a)
    have hb : b ∈ Set.range (Algebra.H1Cotangent.map R S T T) := (hex b).mp (hδ b)
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    rw [Subsingleton.elim a' b']
  have : Module.Projective T Ω[T⁄S] := Module.Projective.of_free
  have : Algebra.FormallySmooth S T := ⟨inferInstance, hH1⟩
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

theorem mapBaseChange_surjective_of_formallyUnramified [Algebra.FormallyUnramified S T] :
    Function.Surjective (KaehlerDifferential.mapBaseChange R S T) := by
  intro y
  have hex := KaehlerDifferential.exact_mapBaseChange_map R S T
  have hy : KaehlerDifferential.map R S T T y = 0 := Subsingleton.elim _ _
  exact (hex y).mp hy

theorem bijective_of_surjective_of_finrank_eq {A : Type*} [CommRing A] [Nontrivial A]
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Free A M] [Module.Finite A M] [Module.Free A N] [Module.Finite A N]
    (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hrank : Module.finrank A M = Module.finrank A N) : Function.Bijective f := by
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hrank
  exact OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap f e.injective hf

theorem formallyEtale_of_formallyUnramified_of_isStandardSmoothOfRelativeDimension (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S]
    [Algebra.IsStandardSmoothOfRelativeDimension n R T]
    [Algebra.FormallyUnramified S T] :
    Algebra.FormallyEtale S T := by
  have : Algebra.IsStandardSmooth R S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : Algebra.IsStandardSmooth R T :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  refine formallyEtale_of_formallySmooth_of_bijective (R := R) ?_
  have hsurj := mapBaseChange_surjective_of_formallyUnramified (R := R) (S := S) (T := T)
  cases subsingleton_or_nontrivial T with
  | inl hT =>
      exact ⟨fun a b _ => Subsingleton.elim _ _, hsurj⟩
  | inr hT =>
      have : Nontrivial S := (algebraMap S T).domain_nontrivial
      have hS : Module.rank S Ω[S⁄R] = n :=
        Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n
      have hTr : Module.rank T Ω[T⁄R] = n :=
        Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n
      have hSf : Module.finrank S Ω[S⁄R] = n := Module.finrank_eq_of_rank_eq hS
      have hTf : Module.finrank T Ω[T⁄R] = n := Module.finrank_eq_of_rank_eq hTr
      exact bijective_of_surjective_of_finrank_eq _ hsurj
        (by rw [Module.finrank_baseChange, hSf, hTf])

theorem etale_of_formallyUnramified_of_isStandardSmoothOfRelativeDimension (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S]
    [Algebra.IsStandardSmoothOfRelativeDimension n R T]
    [Algebra.FormallyUnramified S T] :
    Algebra.Etale S T := by
  have := formallyEtale_of_formallyUnramified_of_isStandardSmoothOfRelativeDimension
    (R := R) (S := S) (T := T) n
  have : Algebra.IsStandardSmooth R S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : Algebra.IsStandardSmooth R T :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : Algebra.FinitePresentation S T :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R S T
  exact Algebra.Etale.mk

end algebra

section ringHom

theorem ringHom_etale_of_formallyUnramified_of_isStandardSmoothOfRelativeDimension
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (n : ℕ)
    (φ : R →+* S) (ψ : S →+* T)
    (hφ : φ.IsStandardSmoothOfRelativeDimension n)
    (hψφ : (ψ.comp φ).IsStandardSmoothOfRelativeDimension n)
    (hψ : ψ.FormallyUnramified) : ψ.Etale := by
  algebraize [φ, ψ, ψ.comp φ]
  exact R1NeronObjE4.etale_of_formallyUnramified_of_isStandardSmoothOfRelativeDimension
    (R := R) (S := S) (T := T) n

theorem ringHom_etale_of_formallyUnramified_of_locally_isStandardSmoothOfRelativeDimension
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (n : ℕ)
    (φ : R →+* S) (ψ : S →+* T)
    (hφ : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) φ)
    (hψφ : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (ψ.comp φ))
    (hψ : ψ.FormallyUnramified) : ψ.Etale := by
  obtain ⟨sS, hsS, hS⟩ := hφ
  obtain ⟨sT, hsT, hT⟩ := hψφ
  let ι : Type u := sT × sS
  let g : ι → T := fun i => (i.1 : T) * ψ (i.2 : S)
  have hspan : Ideal.span (Set.range g) = ⊤ := by
    have h1 : Ideal.span (ψ '' sS) = ⊤ := by
      have := congrArg (Ideal.map ψ) hsS
      rwa [Ideal.map_span, Ideal.map_top] at this
    have h2 : Ideal.span sT * Ideal.span (ψ '' sS) = Ideal.span (Set.range g) := by
      rw [Ideal.span_mul_span]
      congr 1
      ext x
      simp only [Set.mem_mul, Set.mem_image, Set.mem_range, g, ι, Prod.exists, Subtype.exists,
        exists_prop]
      constructor
      · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    rw [← h2, hsT, h1, Ideal.top_mul]
  let Tt : ι → Type u := fun i => Localization.Away (i.1 : T)
  let Tg : ι → Type u := fun i => Localization.Away (algebraMap T (Tt i) (ψ (i.2 : S)))
  have key : ∀ i : ι, RingHom.Etale ((algebraMap T (Tg i)).comp ψ) := by
    intro i
    obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := i
    let Ss := Localization.Away s
    have hunit : IsUnit ((algebraMap T (Tg (⟨t, ht⟩, ⟨s, hs⟩))).comp ψ s) := by
      simp only [RingHom.coe_comp, Function.comp_apply, Tg]
      rw [IsScalarTower.algebraMap_apply T (Tt (⟨t, ht⟩, ⟨s, hs⟩)) (Tg (⟨t, ht⟩, ⟨s, hs⟩))]
      exact IsLocalization.Away.algebraMap_isUnit _
    let ψ' : Ss →+* Tg (⟨t, ht⟩, ⟨s, hs⟩) :=
      IsLocalization.Away.lift s (g := (algebraMap T (Tg (⟨t, ht⟩, ⟨s, hs⟩))).comp ψ) hunit
    have hψ' : ψ'.comp (algebraMap S Ss) = (algebraMap T (Tg (⟨t, ht⟩, ⟨s, hs⟩))).comp ψ := by
      ext x
      simp [ψ']
    have h1 : ((algebraMap S Ss).comp φ).IsStandardSmoothOfRelativeDimension n := hS s hs
    have h2 : ((algebraMap T (Tg (⟨t, ht⟩, ⟨s, hs⟩))).comp
        (ψ.comp φ)).IsStandardSmoothOfRelativeDimension n := by
      have h2a : ((algebraMap T (Tt (⟨t, ht⟩, ⟨s, hs⟩))).comp
          (ψ.comp φ)).IsStandardSmoothOfRelativeDimension n := hT t ht
      have :=
        RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n
      have h2b := this.2 (Tg (⟨t, ht⟩, ⟨s, hs⟩)) (algebraMap T (Tt (⟨t, ht⟩, ⟨s, hs⟩)) (ψ s)) _ h2a
      rwa [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq] at h2b
    have h3 : ψ'.FormallyUnramified := by
      refine RingHom.FormallyUnramified.of_comp (f := algebraMap S Ss) ?_
      rw [hψ']
      exact RingHom.FormallyUnramified.comp hψ
        (RingHom.FormallyUnramified.holdsForLocalizationAway _ (t * ψ s))
    have h2' : (ψ'.comp ((algebraMap S Ss).comp φ)).IsStandardSmoothOfRelativeDimension n := by
      rwa [← RingHom.comp_assoc, hψ', RingHom.comp_assoc]
    have h4 : ψ'.Etale :=
      R1NeronObjE4.ringHom_etale_of_formallyUnramified_of_isStandardSmoothOfRelativeDimension n _ ψ'
        h1 h2' h3
    have h5 : (algebraMap S Ss).Etale := by
      rw [RingHom.etale_algebraMap]
      exact Algebra.Etale.of_isLocalizationAway s
    rw [← hψ']
    exact RingHom.Etale.stableUnderComposition _ _ h5 h4
  have hloc : RingHom.Locally RingHom.Etale ψ :=
    RingHom.locally_of_exists RingHom.Etale.respectsIso ψ g hspan Tg key
  exact (RingHom.locally_iff_of_localizationSpanTarget RingHom.Etale.respectsIso
    RingHom.Etale.ofLocalizationSpanTarget _).mp hloc

end ringHom

section scheme

open AlgebraicGeometry CategoryTheory

theorem scheme_etale_of_formallyUnramified_of_smoothOfRelativeDimension
    {X Y Z : Scheme.{u}} (n : ℕ) {f : X ⟶ Y} {g : Y ⟶ Z}
    (h1 : SmoothOfRelativeDimension n (f ≫ g)) (h2 : SmoothOfRelativeDimension n g)
    (h3 : FormallyUnramified f) : Etale f := by
  have : IsZariskiLocalAtTarget (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Etale : MorphismProperty Scheme.{u})
  have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtTarget
      (@SmoothOfRelativeDimension n : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@SmoothOfRelativeDimension n)
  have : IsZariskiLocalAtTarget (@FormallyUnramified : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@FormallyUnramified)
  wlog hZ : IsAffine Z generalizing X Y Z
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (f := f) (P := @Etale) _
      (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))]
    intro U
    have H1 := IsZariskiLocalAtTarget.restrict h1 U.1
    rw [morphismRestrict_comp] at H1
    have H2 : SmoothOfRelativeDimension n (g ∣_ U.1) := IsZariskiLocalAtTarget.restrict h2 U.1
    have H3 : FormallyUnramified (f ∣_ g ⁻¹ᵁ U.1) := IsZariskiLocalAtTarget.restrict h3 _
    exact this H1 H2 H3 inferInstance
  wlog hY : IsAffine Y generalizing X Y
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (f := f) (P := @Etale) _ (iSup_affineOpens_eq_top
      Y)]
    intro U
    have H1 := HasRingHomProperty.comp_of_isOpenImmersion (@SmoothOfRelativeDimension n)
      (f ⁻¹ᵁ U.1).ι (f ≫ g) h1
    rw [← morphismRestrict_ι_assoc] at H1
    have H2 : SmoothOfRelativeDimension n (U.1.ι ≫ g) :=
      HasRingHomProperty.comp_of_isOpenImmersion (@SmoothOfRelativeDimension n) _ _ h2
    have H3 : FormallyUnramified (f ∣_ U.1) := IsZariskiLocalAtTarget.restrict h3 _
    exact this H1 H2 H3 U.2
  wlog hX : IsAffine X generalizing X
  · rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (f := f) (P := @Etale) _ (iSup_affineOpens_eq_top
      X)]
    intro U
    have H1 := HasRingHomProperty.comp_of_isOpenImmersion (@SmoothOfRelativeDimension n)
      U.1.ι (f ≫ g) h1
    rw [← Category.assoc] at H1
    have H3 : FormallyUnramified (U.1.ι ≫ f) :=
      MorphismProperty.IsStableUnderComposition.comp_mem (P := @FormallyUnramified) _ _
        (inferInstance : FormallyUnramified U.1.ι) h3
    exact this H1 H3 U.2
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
  rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)] at h1 h2
  rw [HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified)] at h3
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at h1
  exact
    R1NeronObjE4.ringHom_etale_of_formallyUnramified_of_locally_isStandardSmoothOfRelativeDimension
    n _ _ h2 h1 h3

end scheme

section groupLaw

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

theorem groupLaw_etale_schemeNsmul
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of R)} (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (d : ℕ) [SmoothOfRelativeDimension d f] (n : ℕ) (hn : IsUnit (n : R)) :
    Etale (G.schemeNsmul n) := by
  have hu : FormallyUnramified (G.schemeNsmul n) :=
    GoodReductionJacobian.RelativeGroupLaw.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
      G hcomm n hn
  have h1 : SmoothOfRelativeDimension d (G.schemeNsmul n ≫ f) := by
    rw [G.schemeNsmul_over]; infer_instance
  exact R1NeronObjE4.scheme_etale_of_formallyUnramified_of_smoothOfRelativeDimension d h1 ‹_› hu

end groupLaw

end R1NeronObjE4

end RelativeGroupLaw_etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs

universe u

open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension
open R1NeronObjE4

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (d : ℕ) [SmoothOfRelativeDimension d f]
    (n : ℕ) (hn : IsUnit (n : R)) :
    Etale (G.schemeNsmul n) :=
  groupLaw_etale_schemeNsmul G hcomm d n hn

end GoodReductionJacobian.RelativeGroupLaw
end ProofImplementation

end Src_DotTwoEtaleMultiplicationDraft

section Src_DotTwoFrobeniusReciprocalPolynomialDraft

open AlgebraicGeometry CategoryTheory Polynomial
open scoped BigOperators

namespace DotTwoMerel.FrobeniusReciprocalPolynomialDraft

private def binary {E : Type*} [Field E] {g : ℕ} (c : Fin g → E) (u v : E) : E :=
  u ^ g + ∑ i : Fin g, c i * (u ^ (g - (i.val + 1)) * v ^ (i.val + 1))

private theorem binary_scale {E : Type*} [Field E] {g : ℕ}
    (c : Fin g → E) (a u v : E) :
    binary c (a * u) (a * v) = a ^ g * binary c u v := by
  unfold binary
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact mul_pow a u g
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, mul_pow]
    calc
      _ = (a ^ (g - (i.val + 1)) * a ^ (i.val + 1)) *
          (c i * (u ^ (g - (i.val + 1)) * v ^ (i.val + 1))) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt i.isLt)]

private theorem eval_map_linePoly {E : Type*} [Field E] [Algebra ℚ E] {g : ℕ}
    (c : Fin g → ℚ) (r : ℚ) (z : E) :
    ((MerelFD.linePoly r c).map (algebraMap ℚ E)).eval z =
      binary (fun i => algebraMap ℚ E (c i)) (z ^ 2 + algebraMap ℚ E r) z := by
  simp only [binary, MerelFD.linePoly, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul]

theorem isIntegral_scaled_reciprocal_of_linePoly
    {E : Type*} [Field E] [Algebra ℚ E] {g : ℕ}
    (P : ℤ[X]) (hP : P.Monic) (q : ℕ) (c : Fin g → ℚ)
    (h : P.map (Int.castRingHom ℚ) = MerelFD.linePoly (q : ℚ) c)
    (z : E) (hz : z ≠ 0) (hroot : Polynomial.aeval z P = 0) :
    IsIntegral ℤ ((q : E) / z) := by
  have hmap : P.map (Int.castRingHom E) =
      (MerelFD.linePoly (q : ℚ) c).map (algebraMap ℚ E) := by
    rw [← h, Polynomial.map_map]
    congr 1
    ext i
    simp
  have he (x : E) : Polynomial.aeval x P =
      binary (fun i => algebraMap ℚ E (c i)) (x ^ 2 + (q : E)) x := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, hmap]
    simpa only [map_natCast] using eval_map_linePoly c (q : ℚ) x
  let a : E := (q : E) / z ^ 2
  have ha : ((q : E) / z) ^ 2 + (q : E) = a * (z ^ 2 + (q : E)) := by
    dsimp only [a]
    field_simp [hz] <;> ring
  have hb : (q : E) / z = a * z := by
    dsimp only [a]
    field_simp [hz] <;> ring
  refine ⟨P, hP, ?_⟩
  change Polynomial.aeval ((q : E) / z) P = 0
  rw [he, ha]
  calc
    binary (fun i => algebraMap ℚ E (c i)) (a * (z ^ 2 + (q : E))) ((q : E) / z) =
      binary (fun i => algebraMap ℚ E (c i)) (a * (z ^ 2 + (q : E))) (a * z) :=
        congrArg (binary (fun i => algebraMap ℚ E (c i)) (a * (z ^ 2 + (q : E)))) hb
    _ = a ^ g * binary (fun i => algebraMap ℚ E (c i)) (z ^ 2 + (q : E)) z :=
      binary_scale _ _ _ _
    _ = 0 := by rw [← he, hroot, mul_zero]

theorem exists_descended_linePoly_of_degree_evaluations
    {K : Type} [Field K] [Fintype K] {A : Over (Spec (CommRingCat.of K))}
    (G : ∀ Y : Over (Spec (CommRingCat.of K)), AddCommGroup (Y ⟶ A))
    (hA : MerelFD.IsAV A G) {g : ℕ}
    (hdim : topologicalKrullDim A.left = g) (F : A ⟶ A)
    (hF : FrobLocal.FrobOnPoints F) (y : A.left) (P : ℤ[X]) :
    let _ := G A
    (∀ n : ℕ, n.Coprime (Fintype.card K) →
      P.eval (n : ℤ) = ((n • (𝟙 A : A ⟶ A) - F).left.finrank y : ℤ)) →
    ∃ c : Fin g → ℚ, P.map (Int.castRingHom ℚ) = MerelFD.linePoly (Fintype.card K : ℚ) c := by
  classical
  let _ := G A
  intro _ hP
  let _ : IsProper A.hom := hA.1
  let _ : GeometricallyConnected A.hom := hA.2.2.1
  let _ : Smooth A.hom := hA.2.1
  let _ : AlgebraicGeometry.IsReduced A.left :=
    MerelFD.Rigidity.reduced_of_smooth A.hom (fun R _ _ _ => FrobLocal.smooth_reduced K R)
  let law : MerelFD.Intersection.PointLaw A := ⟨G, hA.2.2.2⟩
  have hstalk := MerelFD.Intersection.frobeniusOnStalks_of_affine F
    (fun j _ => FrobLocal.affine_frob F hF j)
  have hpull : MerelFD.HasPullbackData G g F y :=
    MerelFD.Intersection.normalized_degree (AlgebraicClosure K) law hdim F
      (fun I hI n => MerelFD.Intersection.comap_frobenius_pow_baseChange F hstalk I hI n _)
      y (MerelFD.Cube.has_polarization (AlgebraicClosure K) law)
  have hmix := (MerelFD.degreeOfPullbackData G hA F hF y hpull).2
  obtain ⟨c, hc⟩ := hmix 0
  refine ⟨c, MerelFD.eqOfEvalCoprime (Fintype.card_pos (α := K)) _ _ ?_⟩
  intro n hn
  have hLine : (MerelFD.linePoly (Fintype.card K : ℚ) c).eval (n : ℚ) =
      ((n • (𝟙 A : A ⟶ A) - F).left.finrank y : ℚ) := by
    rw [MerelFD.linePoly_eval]
    simpa only [pow_zero, pow_one] using (hc n hn).1
  calc
    _ = ((P.eval (n : ℤ) : ℤ) : ℚ) := by
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using
        (Polynomial.eval_map_apply (p := P) (f := Int.castRingHom ℚ) (n : ℤ))
    _ = _ := by rw [hP n hn, Int.cast_natCast, hLine]

end DotTwoMerel.FrobeniusReciprocalPolynomialDraft

end Src_DotTwoFrobeniusReciprocalPolynomialDraft

section Src_DotTwoGeometricIdentitySemilinearDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra

namespace DotTwoMerel

universe u

noncomputable def geometricFibreCoefficientAction {R k : Type u} [CommRing R] [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (ha : a ≫ b = b) :
    pullback f b ⟶ pullback f b :=
  pullback.map f b f b (𝟙 X) a (𝟙 _) (by simp) ((Category.comp_id b).trans ha.symm)

instance geometricFibreCoefficientAction_isIso {R k : Type u} [CommRing R] [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) [IsIso a] (ha : a ≫ b = b) :
    IsIso (geometricFibreCoefficientAction f b a ha) := by
  unfold geometricFibreCoefficientAction
  infer_instance

theorem geometricFibreCoefficientAction_fixes_identity {R k : Type u} [CommRing R] [Field k]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (ha : a ≫ b = b) :
    let e := ((L.baseChange b).one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)
    geometricFibreCoefficientAction f b a ha e = e := by
  intro e
  let A := geometricFibreCoefficientAction f b a ha
  let idS := 𝟙 (Spec (CommRingCat.of k))
  let one := (L.baseChange b).one idS
  have h₁ : A ≫ pullback.fst f b = pullback.fst f b := by simp [A, geometricFibreCoefficientAction]
  have h₂ : A ≫ pullback.snd f b = pullback.snd f b ≫ a := by simp [A, geometricFibreCoefficientAction]
  have hp : one.1 ≫ pullback.fst f b = (L.one (idS ≫ b)).1 := by
    change (RelativeGroupLaw.baseChangePointToBase b ((L.baseChange b).one idS)).1 = _
    exact congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_one b L idS)
  have han : a ≫ (idS ≫ b) = idS ≫ b := by simpa [idS] using ha
  have hp' : a ≫ (L.one (idS ≫ b)).1 = (L.one (idS ≫ b)).1 :=
    congrArg Subtype.val (L.one_natural (idS ≫ b) (idS ≫ b) a han)
  have he : one.1 ≫ A = a ≫ one.1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, h₁, hp, hp']
    · rw [Category.assoc, Category.assoc, h₂, ← Category.assoc, one.2]
      simp [idS]
  have hh := congrArg (fun q : Spec (CommRingCat.of k) ⟶ pullback f b =>
    q (IsLocalRing.closedPoint k)) he
  change A e = one.1 (a (IsLocalRing.closedPoint k)) at hh
  exact hh.trans (congrArg (fun p : Spec (CommRingCat.of k) => one.1 p) (Subsingleton.elim _ _))

theorem exists_geometricIdentityCoefficientAction {R k : Type u} [CommRing R] [Field k]
    {X H : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) [IsIso a] (ha : a ≫ b = b)
    (c : H ⟶ pullback f b) [IsOpenImmersion c]
    (hc : Set.range c = connectedComponent
      (((L.baseChange b).one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k))) :
    ∃ e : H ≅ H, e.hom ≫ c = c ≫ geometricFibreCoefficientAction f b a ha := by
  let A := geometricFibreCoefficientAction f b a ha
  let z := ((L.baseChange b).one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)
  let eTop := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso A))
  have hz : eTop z = z := geometricFibreCoefficientAction_fixes_identity L b a ha
  have he : eTop '' connectedComponent z = connectedComponent z := by
    have h := eTop.image_connectedComponentIn (s := Set.univ) (x := z) (Set.mem_univ z)
    simpa only [connectedComponentIn_univ, Set.image_univ, eTop.surjective.range_eq, hz] using h
  have hr : Set.range (c ≫ A) = Set.range c := by
    change Set.range (fun x => eTop (c x)) = Set.range c
    rw [Set.range_comp', hc, he]
  letI : IsOpenImmersion (c ≫ A) := inferInstance
  exact ⟨IsOpenImmersion.isoOfRangeEq (c ≫ A) c hr,
    IsOpenImmersion.isoOfRangeEq_hom_fac (c ≫ A) c hr⟩

end DotTwoMerel

end Src_DotTwoGeometricIdentitySemilinearDraft

section Src_DotTwoNYLLUFD07

open IsLocalRing RingTheory.Sequence

universe u

namespace SchemeTheory.RegularLocalResolution

namespace P2mAB
namespace DepthLemma

variable {R : Type*} [CommRing R] [IsLocalRing R]

lemma length_le_depth {M : Type*} [AddCommGroup M] [Module R M] {rs : List R}
    (h1 : IsWeaklyRegular M rs) (h2 : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    (rs.length : ℕ∞) ≤ Module.depth R M :=
  le_sSup ⟨rs, h1, h2, rfl⟩

lemma exists_isSMulRegular_of_one_le_depth {M : Type*} [AddCommGroup M] [Module R M]
    (h : 1 ≤ Module.depth R M) : ∃ x ∈ maximalIdeal R, IsSMulRegular M x := by
  by_contra hcon
  push Not at hcon
  have : Module.depth R M ≤ 0 := by
    apply sSup_le
    rintro _ ⟨rs, h1, h2, rfl⟩
    cases rs with
    | nil => simp only [List.length_nil, CharP.cast_eq_zero, Std.le_refl]
    | cons r rs =>
      exact absurd ((isWeaklyRegular_cons_iff M r rs).mp h1).1
        (hcon r (h2 r (List.mem_cons_self (a := r) (l := rs))))
  exact (not_le_of_gt (zero_lt_one : (0 : ℕ∞) < 1)) (h.trans this)

lemma not_isAssociatedPrime_of_isSMulRegular [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x) :
    ¬ IsAssociatedPrime (maximalIdeal R) M := by
  intro h
  obtain ⟨m, hm⟩ := (isAssociatedPrime_iff.mp h).2
  have hxm : x • m = 0 := by
    have : x ∈ Submodule.colon ⊥ {m} := hm ▸ hx
    simpa only [Submodule.mem_colon_singleton, Submodule.mem_bot] using this
  have hm0 : m = 0 := hreg (by simpa only [smul_zero] using hxm)
  apply (maximalIdeal.isMaximal R).ne_top
  rw [hm, hm0]
  ext r
  simp only [Submodule.mem_colon_singleton, smul_zero, zero_mem, Submodule.mem_top]

theorem core [IsNoetherianRing R] (n : ℕ) :
    ∀ {K F M : Type*} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
      [Module.Finite R F] [AddCommGroup M] [Module R M]
      (f : K →ₗ[R] F) (g : F →ₗ[R] M), Function.Injective f → Function.Exact f g →
      Function.Surjective g →
      (n : ℕ∞) ≤ Module.depth R F → (n : ℕ∞) ≤ Module.depth R M + 1 →
      (n : ℕ∞) ≤ Module.depth R K := by
  induction n with
  | zero => intros; exact zero_le
  | succ n ih =>
    intro K F M _ _ _ _ _ _ _ f g hf hfg hg hF hM
    have hF1 : 1 ≤ Module.depth R F :=
      le_trans (by simp only [Nat.cast_add, Nat.cast_one, self_le_add_left]) hF
    obtain ⟨x, hxm, hxF⟩ := exists_isSMulRegular_of_one_le_depth hF1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hxK : IsSMulRegular K x := hxF.of_injective f hf
      have h1 : IsWeaklyRegular K [x] := (isWeaklyRegular_singleton_iff K x).mpr hxK
      simpa only [zero_add, Nat.cast_one, ge_iff_le, List.length_cons, List.length_nil] using
        length_le_depth h1 (by
          intro r hr
          rw [List.mem_singleton] at hr
          exact hr ▸ hxm)
    · have : Module.Finite R M := Module.Finite.of_surjective g hg
      have hM1 : 1 ≤ Module.depth R M := by
        have h1 : ((n : ℕ) : ℕ∞) + 1 ≤ Module.depth R M + 1 := by
          simpa only [ne_eq, ENat.one_ne_top, not_false_eq_true, add_le_add_iff_left_of_ne_top, Nat.cast_succ] using hM
        have h2 : (n : ℕ∞) ≤ Module.depth R M := (ENat.add_le_add_iff_right ENat.one_ne_top).mp h1
        exact le_trans (by exact_mod_cast hn) h2
      obtain ⟨y, hym, hyM⟩ := exists_isSMulRegular_of_one_le_depth hM1
      obtain ⟨z, hzm, hzF, hzM⟩ :=
        Module.exists_mem_maximalIdeal_isSMulRegular_isSMulRegular F M
          (not_isAssociatedPrime_of_isSMulRegular hxm hxF)
          (not_isAssociatedPrime_of_isSMulRegular hym hyM)
      have hzK : IsSMulRegular K z := hzF.of_injective f hf
      let f' := QuotSMulTop.map z f
      let g' := QuotSMulTop.map z g
      have hf' : Function.Injective f' := by
        have h0 : Function.Exact (0 : K →ₗ[R] K) f := by
          intro k
          simp only [LinearMap.zero_apply, Set.mem_range, exists_const]
          constructor
          · intro hk
            exact (hf (by simpa only [map_zero] using hk) : k = 0) ▸ rfl
          · rintro rfl; exact map_zero f
        have := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last h0 hfg hzM
        rw [map_zero] at this
        rw [← LinearMap.ker_eq_bot, this.linearMap_ker_eq]
        exact LinearMap.range_zero
      have hfg' : Function.Exact f' g' := QuotSMulTop.map_exact z hfg hg
      have hg' : Function.Surjective g' := QuotSMulTop.map_surjective z hg
      have : Module.Finite R (QuotSMulTop z F) :=
        inferInstanceAs (Module.Finite R (F ⧸ _))
      have hKf : Module.Finite R K := Module.Finite.of_injective f hf
      have eF := Module.depth_quotSMulTop_succ_eq F hzm hzF
      have eM := Module.depth_quotSMulTop_succ_eq M hzm hzM
      have eK := Module.depth_quotSMulTop_succ_eq K hzm hzK
      have hF' : (n : ℕ∞) ≤ Module.depth R (QuotSMulTop z F) := by
        have : ((n : ℕ) : ℕ∞) + 1 ≤ Module.depth R (QuotSMulTop z F) + 1 := by
          rw [eF]; simpa only [Nat.cast_succ] using hF
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this
      have hM' : (n : ℕ∞) ≤ Module.depth R (QuotSMulTop z M) + 1 := by
        rw [eM]
        have : ((n : ℕ) : ℕ∞) + 1 ≤ Module.depth R M + 1 := by
          simpa only [ne_eq, ENat.one_ne_top, not_false_eq_true, add_le_add_iff_left_of_ne_top, Nat.cast_succ] using hM
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this
      have hK' := ih f' g' hf' hfg' hg' hF' hM'
      rw [← eK]
      simpa only [Nat.cast_succ, ne_eq, ENat.one_ne_top, not_false_eq_true, add_le_add_iff_left_of_ne_top, ge_iff_le, add_le_add_iff_right_of_ne_top] using add_le_add_right hK' 1

theorem min_depth_depth_add_one_le_depth_of_exact
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {K F M : Type*} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    [Module.Finite R F] [AddCommGroup M] [Module R M]
    (f : K →ₗ[R] F) (g : F →ₗ[R] M) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    min (Module.depth R F) (Module.depth R M + 1) ≤ Module.depth R K := by
  rcases eq_or_ne (Module.depth R K) ⊤ with hK | hK
  · simp only [hK, le_top]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hK
  by_contra hlt
  push Not at hlt
  rw [← hm] at hlt
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ min (Module.depth R F) (Module.depth R M + 1) := by
    have := (ENat.add_one_le_iff (ENat.natCast_ne_top m)).mpr hlt
    simpa only [Nat.cast_succ, le_inf_iff, ne_eq, ENat.one_ne_top, not_false_eq_true, add_le_add_iff_left_of_ne_top] using this
  have := core (R := R) (m + 1) f g hf hfg hg (h1.trans (min_le_left _ _))
    (h1.trans (min_le_right _ _))
  rw [← hm] at this
  have h2 : (m + 1 : ℕ) ≤ m := by exact_mod_cast this
  omega

end P2mAB.DepthLemma

namespace P2mAB
namespace StablyFree

def HasFFR (R : Type u) [CommRing R] : ℕ → (K : Type u) → [AddCommGroup K] → [Module R K] → Prop
  | 0, K, _, _ => Module.Finite R K ∧ Module.Free R K
  | n + 1, K, _, _ => ∃ (k : ℕ) (f : (Fin k → R) →ₗ[R] K),
      Function.Surjective f ∧ HasFFR R n (LinearMap.ker f)

variable {R : Type u} [CommRing R]

lemma hasFFR_zero_iff (K : Type u) [AddCommGroup K] [Module R K] :
    HasFFR R 0 K ↔ Module.Finite R K ∧ Module.Free R K := Iff.rfl

lemma hasFFR_succ_iff (n : ℕ) (K : Type u) [AddCommGroup K] [Module R K] :
    HasFFR R (n + 1) K ↔ ∃ (k : ℕ) (f : (Fin k → R) →ₗ[R] K),
      Function.Surjective f ∧ HasFFR R n (LinearMap.ker f) := Iff.rfl

section depth

variable [IsLocalRing R]

lemma length_le_depth {M : Type*} [AddCommGroup M] [Module R M] {rs : List R}
    (h1 : IsWeaklyRegular M rs) (h2 : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    (rs.length : ℕ∞) ≤ Module.depth R M :=
  le_sSup ⟨rs, h1, h2, rfl⟩

lemma exists_isWeaklyRegular_of_le_depth {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ)
    (h : (n : ℕ∞) ≤ Module.depth R M) :
    ∃ rs : List R, IsWeaklyRegular M rs ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ n ≤ rs.length := by
  by_contra hcon
  push Not at hcon
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (hcon [] (IsWeaklyRegular.nil R M) (by
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]))
      (by simp only [List.length_nil, lt_self_iff_false, not_false_eq_true])
  · have : Module.depth R M ≤ ((n - 1 : ℕ) : ℕ∞) := by
      apply sSup_le
      rintro _ ⟨rs, h1, h2, rfl⟩
      have := hcon rs h1 h2
      exact_mod_cast (by omega : rs.length ≤ n - 1)
    have h' : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := h.trans this
    have : n ≤ n - 1 := by exact_mod_cast h'
    omega

lemma depth_eq_top_of_subsingleton (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] :
    Module.depth R M = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
  have h1 : IsWeaklyRegular M (List.replicate n (0 : R)) := by
    rw [isWeaklyRegular_iff]
    intro i _ a b _
    exact Subsingleton.elim a b
  have h2 : ∀ r ∈ List.replicate n (0 : R), r ∈ maximalIdeal R := by
    intro r hr
    rw [List.eq_of_mem_replicate hr]
    exact zero_mem _
  simpa only [ge_iff_le, List.length_replicate] using length_le_depth h1 h2

end depth

lemma le_depth_pi [IsRegularLocalRing R] (d : ℕ) (hd : ringKrullDim R = d) (k : ℕ) :
    (d : ℕ∞) ≤ Module.depth R (Fin k → R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [depth_eq_top_of_subsingleton]; exact le_top
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have : Nontrivial (Fin k → R) := Function.nontrivial
    have hR : Module.depth R R = d := by
      have := IsRegularLocalRing.depth_self_eq_ringKrullDim R
      rw [hd] at this
      exact_mod_cast this
    obtain ⟨rs, h1, h2, h3⟩ := exists_isWeaklyRegular_of_le_depth (R := R) (M := R) d hR.ge
    have h1' : IsWeaklyRegular (Fin k → R) rs := (isWeaklyRegular_of_free).mpr h1
    exact le_trans (by exact_mod_cast h3) (length_le_depth h1' h2)

section syzygy

variable [IsRegularLocalRing R]

theorem hasFFR_of_le_depth (d : ℕ) (hd : ringKrullDim R = d) :
    ∀ n : ℕ, n ≤ d → ∀ (K : Type u) [AddCommGroup K] [Module R K] [Module.Finite R K],
      ((d - n : ℕ) : ℕ∞) ≤ Module.depth R K → HasFFR R n K := by
  intro n
  induction n with
  | zero =>
    intro _ K _ _ _ hK
    rw [hasFFR_zero_iff]
    refine ⟨inferInstance, ?_⟩
    rcases subsingleton_or_nontrivial K with hs | hs
    · exact Module.Free.of_subsingleton R K
    · apply Module.free_of_depth_eq_ringKrullDim_of_isRegularLocalRing R K
      have h1 : (.some (Module.depth R K) : WithBot ℕ∞) ≤ ringKrullDim R :=
        Module.depth_le_ringKrullDim
      rw [hd] at h1 ⊢
      have h1' : Module.depth R K ≤ d := by exact_mod_cast h1
      have h2 : (d : ℕ∞) ≤ Module.depth R K := by simpa only [tsub_zero] using hK
      have : Module.depth R K = d := le_antisymm h1' h2
      rw [this]; rfl
  | succ n ih =>
    intro hn K _ _ _ hK
    rw [hasFFR_succ_iff]
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R K
    refine ⟨k, f, hf, ih (by omega) _ ?_⟩
    have hDL := P2mAB.DepthLemma.min_depth_depth_add_one_le_depth_of_exact
      (LinearMap.ker f).subtype f
      (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map f) hf
    refine le_trans (le_min ?_ ?_) hDL
    · exact le_trans (show ((d - n : ℕ) : ℕ∞) ≤ (d : ℕ∞) by
        exact_mod_cast Nat.sub_le d n) (le_depth_pi d hd k)
    · have : ((d - n : ℕ) : ℕ∞) = ((d - (n + 1) : ℕ) : ℕ∞) + 1 := by
        norm_cast; omega
      rw [this]
      exact add_le_add hK le_rfl

theorem hasFFR (d : ℕ) (hd : ringKrullDim R = d) (K : Type u) [AddCommGroup K] [Module R K]
    [Module.Finite R K] : HasFFR R d K :=
  hasFFR_of_le_depth d hd d le_rfl K (by
    simp only [tsub_self, CharP.cast_eq_zero, zero_le])

end syzygy

end StablyFree
end P2mAB
end SchemeTheory.RegularLocalResolution

end Src_DotTwoNYLLUFD07

section Src_DotTwoNeronPort011

section

namespace AbelianVarieties.NOSProofs.ProperCommutativity

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

universe u

end ProperCommutativity
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.ProperCommutativity
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
universe u
theorem
    GoodReductionJacobian.RelativeGroupLaw.isCommutative_of_isProper_of_geometricallyIntegral
    {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f]
    [GeometricallyIntegral f] (G : RelativeGroupLaw K f) : G.IsCommutative :=
  fun {_} t x y => G.mul_comm_of_isProper_of_geometricallyIntegral t x y
end
end

section

namespace AbelianVarieties.NOSProofs.GenericFibreRestriction

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra

namespace NeronModelInfra
namespace GenericFibreRestrictInjective

theorem ext_of_isSchemeTheoreticallyDominant_of_isSeparated {W T X S : Scheme.{u}}
    {a b : T ⟶ X} (f : X ⟶ S) [IsSeparated f] (t : T ⟶ S) (ha : a ≫ f = t) (hb : b ≫ f = t)
    (p : W ⟶ T) [IsSchemeTheoreticallyDominant p] (h : p ≫ a = p ≫ b) : a = b := by
  let X' : Over S := Over.mk f
  let T' : Over S := Over.mk t
  let a' : T' ⟶ X' := Over.homMk a ha
  let b' : T' ⟶ X' := Over.homMk b hb
  let p' : Over.mk (p ≫ t) ⟶ T' := Over.homMk p rfl
  have hp' : p' ≫ a' = p' ≫ b' := Over.OverMorphism.ext h
  let l : Over.mk (p ≫ t) ⟶ equalizer a' b' := equalizer.lift p' hp'
  have hl : l ≫ equalizer.ι a' b' = p' := equalizer.lift_ι _ _
  have : IsSeparated X'.hom := ‹IsSeparated f›
  have : IsClosedImmersion (equalizer.ι a' b').left := isClosedImmersion_equalizer_ι_left a' b'
  have hcomp : l.left ≫ (equalizer.ι a' b').left = p := by
    rw [← Over.comp_left, hl]; rfl
  have hker : Scheme.Hom.ker (equalizer.ι a' b').left = ⊥ := by
    have h1 := Scheme.Hom.le_ker_comp l.left (equalizer.ι a' b').left
    rw [hcomp] at h1
    exact le_bot_iff.mp (h1.trans (le_of_eq (Scheme.Hom.ker_eq_bot p)))
  have hiso : IsIso (equalizer.ι a' b').left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  have hcond : (equalizer.ι a' b').left ≫ a = (equalizer.ι a' b').left ≫ b := by
    exact congrArg CommaMorphism.left (equalizer.condition a' b')
  have : Epi (equalizer.ι a' b').left := @IsIso.epi_of_iso _ _ _ _ _ hiso
  exact (cancel_epi (equalizer.ι a' b').left).mp hcond

end NeronModelInfra.GenericFibreRestrictInjective

end GenericFibreRestriction
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.GenericFibreRestriction
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open NeronModelInfra.GenericFibreRestrictInjective in
theorem NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated
    (R : Type u) [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X T : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (t : T ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [Flat t] :
    Function.Injective (genericFibreRestrict R K f t) := by
  intro φ ψ h
  have h1 : pullback.fst t (specGenericFibreInclusion R K) ≫ φ.1 =
      pullback.fst t (specGenericFibreInclusion R K) ≫ ψ.1 := by
    have := congrArg
      (fun χ : SchemeHomOver _ _ => χ.1 ≫ pullback.fst f (specGenericFibreInclusion R K)) h
    rwa [genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst] at this
  have : IsDominant (specGenericFibreInclusion R K) := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (algebraMap R K))
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap R K)).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)]
    exact bot_le
  have : IsSchemeTheoreticallyDominant (specGenericFibreInclusion R K) :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  have : IsSchemeTheoreticallyDominant (pullback.fst t (specGenericFibreInclusion R K)) :=
    IsSchemeTheoreticallyDominant.pullbackFst t _
  exact Subtype.ext (ext_of_isSchemeTheoreticallyDominant_of_isSeparated f t φ.2 ψ.2 _ h1)
end
end

section

namespace AbelianVarieties.NOSProofs.GenericFibreCommutativity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace Commutativity

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
variable {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}

theorem mul_comm_over_genericFibre (LB : RelativeGroupLaw R g)
    (h : (LB.genericFibre K).IsCommutative)
    {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of K))
    (y₁ y₂ : SchemeHomOver (s ≫ specGenericFibreInclusion R K) g) :
    LB.mul _ y₁ y₂ = LB.mul _ y₂ y₁ := by
  have e₁ : y₁ = RelativeGroupLaw.baseChangePointToBase (specGenericFibreInclusion R K)
      (RelativeGroupLaw.baseChangePointOfBase (specGenericFibreInclusion R K) y₁) :=
    (RelativeGroupLaw.baseChangePointToBase_ofBase _ y₁).symm
  have e₂ : y₂ = RelativeGroupLaw.baseChangePointToBase (specGenericFibreInclusion R K)
      (RelativeGroupLaw.baseChangePointOfBase (specGenericFibreInclusion R K) y₂) :=
    (RelativeGroupLaw.baseChangePointToBase_ofBase _ y₂).symm
  rw [e₁, e₂, ← RelativeGroupLaw.baseChangePointToBase_mul,
    ← RelativeGroupLaw.baseChangePointToBase_mul]
  exact congrArg _ (h s _ _)

variable [IsDomain R] [IsFractionRing R K] [IsSeparated g] [Flat g]

theorem mul_fst_snd_eq (LB : RelativeGroupLaw R g) (h : (LB.genericFibre K).IsCommutative) :
    LB.mul (pullback.fst g g ≫ g)
        ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g, pullback.condition.symm⟩ =
      LB.mul (pullback.fst g g ≫ g)
        ⟨pullback.snd g g, pullback.condition.symm⟩ ⟨pullback.fst g g, rfl⟩ := by
  set t₀ : pullback g g ⟶ Spec (CommRingCat.of R) := pullback.fst g g ≫ g
  set p₁ : SchemeHomOver t₀ g := ⟨pullback.fst g g, rfl⟩
  set p₂ : SchemeHomOver t₀ g := ⟨pullback.snd g g, pullback.condition.symm⟩
  set ι := specGenericFibreInclusion R K
  set ψ : pullback t₀ ι ⟶ pullback g g := pullback.fst t₀ ι
  have hψt : ψ ≫ t₀ = pullback.snd t₀ ι ≫ ι := pullback.condition
  have hgen : GoodReductionJacobian.schemeHomOverComp ψ hψt (LB.mul t₀ p₁ p₂) =
      GoodReductionJacobian.schemeHomOverComp ψ hψt (LB.mul t₀ p₂ p₁) := by
    rw [LB.mul_natural t₀ _ ψ hψt, LB.mul_natural t₀ _ ψ hψt]
    exact mul_comm_over_genericFibre K LB h _ _ _
  have hgen1 : ψ ≫ (LB.mul t₀ p₁ p₂).1 = ψ ≫ (LB.mul t₀ p₂ p₁).1 := by
    have := congrArg Subtype.val hgen
    simpa only [GoodReductionJacobian.schemeHomOverComp_coe] using this
  have hres : genericFibreRestrict R K g t₀ (LB.mul t₀ p₁ p₂) =
      genericFibreRestrict R K g t₀ (LB.mul t₀ p₂ p₁) := by
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst]
      exact hgen1
    · rw [genericFibreRestrict_coe_comp_snd, genericFibreRestrict_coe_comp_snd]
  have : Flat t₀ := inferInstance
  exact NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated R K g t₀ hres

theorem main (LB : RelativeGroupLaw R g) (h : (LB.genericFibre K).IsCommutative) :
    LB.IsCommutative := by
  intro T t x y
  set q : T ⟶ pullback g g := pullback.lift x.1 y.1 (x.2.trans y.2.symm) with hq
  have hqt : q ≫ (pullback.fst g g ≫ g) = t := by
    rw [← Category.assoc, hq, pullback.lift_fst, x.2]
  have hx : GoodReductionJacobian.schemeHomOverComp q hqt
      (⟨pullback.fst g g, rfl⟩ : SchemeHomOver (pullback.fst g g ≫ g) g) = x :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, hq, pullback.lift_fst])
  have hy : GoodReductionJacobian.schemeHomOverComp q hqt
      (⟨pullback.snd g g, pullback.condition.symm⟩ : SchemeHomOver (pullback.fst g g ≫ g) g) = y :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, hq, pullback.lift_snd])
  have h1 := congrArg (GoodReductionJacobian.schemeHomOverComp q hqt) (mul_fst_snd_eq K LB h)
  rw [LB.mul_natural _ _ q hqt, LB.mul_natural _ _ q hqt, hx, hy] at h1
  exact h1

end Commutativity

end GenericFibreCommutativity
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.GenericFibreCommutativity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u
theorem GoodReductionJacobian.RelativeGroupLaw.isCommutative_of_isCommutative_genericFibre
    {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [IsSeparated g] [Flat g]
    (LB : RelativeGroupLaw R g) (h : (LB.genericFibre K).IsCommutative) :
    LB.IsCommutative :=
  Commutativity.main K LB h
end
end

end Src_DotTwoNeronPort011

section Src_DotTwoNeronPort037

section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace NeronModelInfra

noncomputable local instance s4KPM037.{s4w} {A : Type s4w} [CommRing A]
    {X : AlgebraicGeometry.Scheme.{s4w}} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) : Module (X.presheaf.obj (Opposite.op U)) (f.kaehlerPresheaf.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U

section Reading

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ) (ω : Γ(gK.topDifferentials d, ⊤))

structure ComponentReading where

  Y : Scheme.{u}

  f : Y ⟶ Spec (CommRingCat.of R)

  smooth : Smooth f

  locallyOfFiniteType : LocallyOfFiniteType f

  e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK

  isOpenImmersion : IsOpenImmersion e.1

  y : Y

  hy : f.base y = IsLocalRing.closedPoint R

  hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y

  isDomain : IsDomain (Y.presheaf.stalk y)

  isDiscreteValuationRing : IsDiscreteValuationRing (Y.presheaf.stalk y)

  algebra : Algebra R (Y.presheaf.stalk y)

  halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))

  algebraK : Algebra K (FractionRing (Y.presheaf.stalk y))

  isScalarTower : IsScalarTower R K (FractionRing (Y.presheaf.stalk y))

  b : Module.Basis (Fin d) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R])

  U : XK.Opens

  hU : IsAffineOpen U

  algebraU : Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y))

  isScalarTowerU : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
    IsScalarTower K Γ(XK, U) (FractionRing (Y.presheaf.stalk y))

  hx : Spec.map (CommRingCat.ofHom
      (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))) ≫ hU.fromSpec =
    (schemeHomOverComp
      (pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y))
        (⟨Y.fromSpecStalk y, halg⟩ :
          SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f))
      e).1

  ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U))

  hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω

  a : FractionRing (Y.presheaf.stalk y)

  ha : let : Algebra K Γ(XK, U) := gK.sectionsAlgebra U
    TopFormOrder.topFormMap K K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) d ωU =
      a • TopFormOrder.topFormMap R K (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y)) d
        (exteriorPower.ιMulti (Y.presheaf.stalk y) d b)

  ha0 : a ≠ 0

variable {R K gK d ω}

instance ComponentReading.s4inst0 (T : ComponentReading R K gK d ω) : IsOpenImmersion T.e.1 :=
  T.isOpenImmersion

instance ComponentReading.s4inst1 (T : ComponentReading R K gK d ω) :
    IsDomain (T.Y.presheaf.stalk T.y) := T.isDomain

instance ComponentReading.s4inst2 (T : ComponentReading R K gK d ω) :
    IsDiscreteValuationRing (T.Y.presheaf.stalk T.y) := T.isDiscreteValuationRing

def ComponentReading.n (T : ComponentReading R K gK d ω) : ℤ :=
  TopFormOrder.addOrd (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) T.a

end Reading

section Minimal

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K]
  {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ) (ω : Γ(gK.topDifferentials d, ⊤))

structure MinimalComponentData where

  ι : Type u

  finite : Finite ι

  nonempty : Nonempty ι

  C : ι → ComponentReading R K gK d ω

  isSeparated : ∀ c, IsSeparated (C c).f

  quasiCompact : ∀ c, QuasiCompact (C c).f

  isIso : ∀ c, IsIso (C c).e.1

  hgen : ∀ c (y' : ↥(C c).Y), (C c).f.base y' = IsLocalRing.closedPoint R → (C c).y ⤳ y'

  inequiv : ∀ c c', c ≠ c' → ∀ (U : ((C c).Y).Opens), (C c).y ∈ U →
    ∀ u : SchemeHomOver (U.ι ≫ (C c).f) (C c').f,
      (genericFibreRestrict R K (C c').f (U.ι ≫ (C c).f) u).1 ≫ (C c').e.1 ≠
        (genericFibreRestrict R K (C c).f (U.ι ≫ (C c).f) ⟨U.ι, rfl⟩).1 ≫ (C c).e.1

variable {R K gK d ω}

def MinimalComponentData.IsOmegaMinimal (D : MinimalComponentData R K gK d ω) : Prop :=
  (∀ (c : D.ι) (T : ComponentReading R K gK d ω), (D.C c).n ≤ T.n) ∧
  (∀ T : ComponentReading R K gK d ω, (∃ c : D.ι, T.n = (D.C c).n) →
    ∃ (c : D.ι) (W : T.Y.Opens) (hyW : T.y ∈ W) (ε : SchemeHomOver (W.ι ≫ T.f) (D.C c).f),
      IsOpenImmersion ε.1 ∧ ε.1.base ⟨T.y, hyW⟩ = (D.C c).y ∧
      (genericFibreRestrict R K (D.C c).f (W.ι ≫ T.f) ε).1 ≫ (D.C c).e.1 =
        (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1)

end Minimal

section Gates

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K]
  {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} {d : ℕ} {ω : Γ(gK.topDifferentials d, ⊤)}

theorem ComponentReading.n_eq_one_of_a_eq_uniformizer (T : ComponentReading R K gK d ω)
    (ϖ : T.Y.presheaf.stalk T.y)
    (hϖ : IsLocalRing.maximalIdeal (T.Y.presheaf.stalk T.y) = Ideal.span {ϖ})
    (h : T.a = algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) ϖ) :
    T.n = 1 := by
  unfold ComponentReading.n
  rw [h]
  exact TopFormOrder.addOrd_uniformizer _ _ ϖ hϖ

theorem ComponentReading.n_eq_two_of_a_eq_uniformizer_sq (T : ComponentReading R K gK d ω)
    (ϖ : T.Y.presheaf.stalk T.y)
    (hϖ : IsLocalRing.maximalIdeal (T.Y.presheaf.stalk T.y) = Ideal.span {ϖ})
    (h : T.a = algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) ϖ ^ 2) :
    T.n = 2 := by
  unfold ComponentReading.n
  rw [h]
  exact TopFormOrder.addOrd_uniformizer_sq _ _ ϖ hϖ

theorem MinimalComponentData.IsOmegaMinimal.n_eq (D : MinimalComponentData R K gK d ω)
    (hD : D.IsOmegaMinimal) (c c' : D.ι) : (D.C c).n = (D.C c').n :=
  le_antisymm (hD.1 c (D.C c')) (hD.1 c' (D.C c))

end Gates

end NeronModelInfra

end
end

end Src_DotTwoNeronPort037

section Src_DotTwoNeronPort062

universe u

open CategoryTheory MonoidalCategory Opposite TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

local instance tensorSectionsPresheafModule (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (op U)) := (P.obj (op U)).isModule

section Hom

variable (L M : X.Modules)

def tensorSectionsHom : L.val ⊗ M.val ⟶
    (SheafOfModules.toPMod (J := Opens.grothendieckTopology X)
      X.sheaf.obj X.ringCatSheaf.property : X.Modules ⥤ X.PresheafOfModules).obj (show X.Modules
          from L ⊗ M) :=
  (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app (L.val ⊗ M.val) ≫
    (SheafOfModules.toPMod (J := Opens.grothendieckTopology X)
      X.sheaf.obj X.ringCatSheaf.property : X.Modules ⥤ X.PresheafOfModules).map (tensorIsoSheafify
          L M).hom

end Hom

section Sections

variable {L M : X.Modules} {U : X.Opens}

def tensorSections (s : Γ(L, U)) (t : Γ(M, U)) : Γ(L ⊗ M, U) :=
  DFunLike.coe (α := ((L.val ⊗ M.val).obj (op U) :)) (β := fun _ => Γ(L ⊗ M, U))
    ((tensorSectionsHom L M).app (op U)).hom
    ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U)))

lemma tensorSections_def (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections s t = DFunLike.coe (α := ((L.val ⊗ M.val).obj (op U) :)) (β := fun _ => Γ(L ⊗ M,
        U))
      ((tensorSectionsHom L M).app (op U)).hom
      ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U))) := rfl

lemma tensorSections_add_left (s s' : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections (s + s') t = tensorSections s t + tensorSections s' t := by
  rw [tensorSections_def, tensorSections_def, tensorSections_def]
  erw [TensorProduct.add_tmul, map_add]
  rfl

lemma tensorSections_add_right (s : Γ(L, U)) (t t' : Γ(M, U)) :
    tensorSections s (t + t') = tensorSections s t + tensorSections s t' := by
  rw [tensorSections_def, tensorSections_def, tensorSections_def]
  erw [TensorProduct.tmul_add, map_add]
  rfl

lemma tensorSections_smul_left (g : Γ(X, U)) (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections (g • s) t = g • tensorSections s t := by
  rw [tensorSections_def, tensorSections_def]
  let : CommRing ((X.ringCatSheaf.obj).obj (op U)) := inferInstanceAs (CommRing Γ(X, U))
  erw [← TensorProduct.smul_tmul', LinearMap.map_smul]
  rfl

lemma tensorSections_smul_right (g : Γ(X, U)) (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections s (g • t) = g • tensorSections s t := by
  rw [tensorSections_def, tensorSections_def]
  let : CommRing ((X.ringCatSheaf.obj).obj (op U)) := inferInstanceAs (CommRing Γ(X, U))
  erw [TensorProduct.tmul_smul, LinearMap.map_smul]
  rfl

@[simp] lemma tensorSections_zero_left (t : Γ(M, U)) : tensorSections (0 : Γ(L, U)) t = 0 := by
  rw [tensorSections_def]
  erw [TensorProduct.zero_tmul, map_zero]
  rfl

@[simp] lemma tensorSections_zero_right (s : Γ(L, U)) : tensorSections s (0 : Γ(M, U)) = 0 := by
  rw [tensorSections_def]
  erw [TensorProduct.tmul_zero, map_zero]
  rfl

lemma tensorSections_neg_left (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections (-s) t = -tensorSections s t := by
  rw [eq_neg_iff_add_eq_zero, ← tensorSections_add_left, neg_add_cancel, tensorSections_zero_left]

lemma tensorSections_neg_right (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSections s (-t) = -tensorSections s t := by
  rw [eq_neg_iff_add_eq_zero, ← tensorSections_add_right, neg_add_cancel, tensorSections_zero_right]

lemma tensorSections_sum_left {ι : Type*} (S : Finset ι) (s : ι → Γ(L, U)) (t : Γ(M, U)) :
    tensorSections (∑ i ∈ S, s i) t = ∑ i ∈ S, tensorSections (s i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tensorSections_zero_left]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tensorSections_add_left, ih]

lemma tensorSections_sum_right {ι : Type*} (S : Finset ι) (s : Γ(L, U)) (t : ι → Γ(M, U)) :
    tensorSections s (∑ i ∈ S, t i) = ∑ i ∈ S, tensorSections s (t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tensorSections_zero_right]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tensorSections_add_right,
      ih]

variable (L M U) in

def tensorSectionsBilin : Γ(L, U) →ₗ[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(L ⊗ M, U) :=
  LinearMap.mk₂ Γ(X, U) tensorSections tensorSections_add_left tensorSections_smul_left
    tensorSections_add_right tensorSections_smul_right

@[simp] lemma tensorSectionsBilin_apply (s : Γ(L, U)) (t : Γ(M, U)) :
    tensorSectionsBilin L M U s t = tensorSections s t := rfl

lemma map_tensorSections {V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)) (t : Γ(M, U)) :
    (L ⊗ M).presheaf.map i.op (tensorSections s t) =
      tensorSections (L.presheaf.map i.op s) (M.presheaf.map i.op t) := by
  rw [tensorSections_def, tensorSections_def]
  have h := PresheafOfModules.naturality_apply (tensorSectionsHom L M) i.op
    ((s : L.val.obj (op U)) ⊗ₜ[Γ(X, U)] (t : M.val.obj (op U)))
  erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul] at h
  exact h.symm

lemma map_homOfLE_tensorSections {V : X.Opens} (h : V ≤ U) (s : Γ(L, U)) (t : Γ(M, U)) :
    (L ⊗ M).presheaf.map (homOfLE h).op (tensorSections s t) =
      tensorSections (L.presheaf.map (homOfLE h).op s) (M.presheaf.map (homOfLE h).op t) :=
  map_tensorSections (homOfLE h) s t

end Sections

section Pow

variable {L : X.Modules} {U : X.Opens}

variable (U) in

def unitSection : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))

lemma unitSection_def : (unitSection U : Γ(𝟙_ X.Modules, U)) = (1 : Γ(X, U)) := rfl

@[simp] lemma map_unitSection {V : X.Opens} (i : V ⟶ U) :
    (𝟙_ X.Modules).presheaf.map i.op (unitSection U) = unitSection V :=
  (X.presheaf.map i.op).hom.map_one

lemma smul_unitSection (g : Γ(X, U)) : g • unitSection U = (g : Γ(X, U)) :=
  mul_one g

lemma smul_unitSection_bijective : Function.Bijective fun g : Γ(X, U) => g • unitSection U := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => (x : Γ(X, U)), fun g => ?_, fun x => ?_⟩
  · exact mul_one g
  · exact mul_one (show Γ(X, U) from x)

def tensorPowSection (s : Γ(L, U)) : (n : ℕ) → Γ(L.tensorPow n, U)
  | 0 => unitSection U
  | n + 1 => tensorSections (L := L.tensorPow n) (M := L) (tensorPowSection s n) s

@[simp] lemma tensorPowSection_zero (s : Γ(L, U)) : tensorPowSection s 0 = unitSection U := rfl

lemma tensorPowSection_succ (s : Γ(L, U)) (n : ℕ) :
    tensorPowSection s (n + 1) = tensorSections (L := L.tensorPow n) (M := L) (tensorPowSection s n)
        s := rfl

lemma tensorPowSection_one (s : Γ(L, U)) :
    tensorPowSection s 1 = tensorSections (L := 𝟙_ X.Modules) (M := L) (unitSection U) s := rfl

lemma map_tensorPowSection {V : X.Opens} (i : V ⟶ U) (s : Γ(L, U)) (n : ℕ) :
    (L.tensorPow n).presheaf.map i.op (tensorPowSection s n) =
      tensorPowSection (L.presheaf.map i.op s) n := by
  induction n with
  | zero => exact map_unitSection i
  | succ n ih =>
    rw [tensorPowSection_succ, tensorPowSection_succ, ← ih]
    exact map_tensorSections (L := L.tensorPow n) (M := L) i _ s

end Pow

section Frame

variable {M : X.Modules} {U : X.Opens}

lemma isFrameOn_unitSection (V : X.Opens) : IsFrameOn (unitSection U) V := by
  intro W hWU _
  have e : (𝟙_ X.Modules).presheaf.map (homOfLE hWU).op (unitSection U) = unitSection W :=
    map_unitSection _
  simp only [e]
  exact smul_unitSection_bijective

end Frame

end AlgebraicGeometry.Scheme.Modules

end

end Src_DotTwoNeronPort062

section Src_DotTwoNeronPort143

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace Descent
namespace Proofs
namespace DescentAction_effective_of_finiteEtale

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

end DescentAction_effective_of_finiteEtale
end Proofs
end Descent
end Geometry
end AlgebraicCurves
end ProofImplementation

section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Descent
open AlgebraicCurves.Geometry.Descent.Proofs
open AlgebraicCurves.Geometry.Descent.Proofs.DescentAction_effective_of_finiteEtale
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
theorem AlgebraicGeometry.DescentAction.effective_of_finiteEtale
    (R : Type u) [CommRing R] (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R']
    [Algebra.Etale R R'] [Module.FaithfullyFlat R R']
    {X' : Scheme.{u}} {x' : X' ⟶ Spec (CommRingCat.of R')}
    (A : DescentAction (Spec.map (CommRingCat.ofHom (algebraMap R R'))) x')
    (haff : ∀ S : Finset X', ∃ U : X'.Opens, IsAffineOpen U ∧ ∀ x ∈ S, x ∈ U) :
    A.Effective := by
  classical
  have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).2 (by
      change RingHom.Flat (algebraMap R R'); exact RingHom.flat_algebraMap_iff.2 inferInstance)
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (IsFinite.SpecMap_iff _).2
      (by change (algebraMap R R').Finite; exact RingHom.finite_algebraMap.mpr inferInstance)
  have hlofp : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 (by
      change (algebraMap R R').FinitePresentation
      exact RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have := hflat; have := hfin; have := hlofp
  have hAffine : HasAffineProperty (@IsFinite : MorphismProperty Scheme.{u})
      (affineAnd RingHom.Finite) :=
    (HasAffineProperty.affineAnd_iff (@IsFinite : MorphismProperty Scheme.{u})
      RingHom.finite_respectsIso RingHom.finite_localizationPreserves.away
      RingHom.finite_ofLocalizationSpan).mpr (fun {_ _} f => isFinite_iff f)
  have hbcFin : MorphismProperty.IsStableUnderBaseChange
      (@IsFinite : MorphismProperty Scheme.{u}) :=
    HasAffineProperty.affineAnd_isStableUnderBaseChange hAffine
      RingHom.finite_respectsIso RingHom.finite_isStableUnderBaseChange
  have hbcFlat : MorphismProperty.IsStableUnderBaseChange
      (@Flat : MorphismProperty Scheme.{u}) := Flat.isStableUnderBaseChange
  have hbcLfp : MorphismProperty.IsStableUnderBaseChange
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    locallyOfFinitePresentation_isStableUnderBaseChange
  have : IsFinite (pullback.fst (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (Spec.map (CommRingCat.ofHom (algebraMap R R')))) := hbcFin.of_isPullback
      (IsPullback.of_hasPullback
        (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
        (Spec.map (CommRingCat.ofHom (algebraMap R R')))).flip hfin
  have : Flat (pullback.fst (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (Spec.map (CommRingCat.ofHom (algebraMap R R')))) := hbcFlat.of_isPullback
      (IsPullback.of_hasPullback
        (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
        (Spec.map (CommRingCat.ofHom (algebraMap R R')))).flip hflat
  have : LocallyOfFinitePresentation (pullback.fst (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R
    R')))
    (Spec.map (CommRingCat.ofHom (algebraMap R R')))) := hbcLfp.of_isPullback
      (IsPullback.of_hasPullback
        (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
        (Spec.map (CommRingCat.ofHom (algebraMap R R')))).flip hlofp
  have : IsFinite A.act := by rw [A.act_eq_invol_fst]; infer_instance
  have : Flat A.act := by rw [A.act_eq_invol_fst]; infer_instance
  have : LocallyOfFinitePresentation A.act := by rw [A.act_eq_invol_fst]; infer_instance
  have haff' : ∀ x : X', ∃ U : X'.Opens, IsAffineOpen U ∧
      ∀ r : ↑(pullback (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
        (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        (pullback.fst (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))) r = x → A.act r ∈ U := by
    intro x
    have hfinite := (pullback.fst (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))).finite_preimage_singleton x
    obtain ⟨U, hU, hSU⟩ := haff ((hfinite.image fun r => A.act r).toFinset)
    exact ⟨U, hU, fun r hr => hSU _ (by
      rw [Set.Finite.mem_toFinset]; exact ⟨r, by simpa using hr, rfl⟩)⟩
  obtain ⟨Y, p, w, _, hpflat, _, hpsurj, hR, ⟨hcolim⟩⟩ :=
    AlgebraicGeometry.Scheme.exists_quotient_of_finiteLocallyFree_equivalenceRelation
      (pullback.fst (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
        (Spec.map (CommRingCat.ofHom (algebraMap R R')))) A.act
      (fun a b h₁ h₂ => A.hom_ext h₁ h₂) (fun T => A.equivalence T) haff'
  have := hpflat; have := hpsurj
  have : QuasiCompact p := inferInstance
  have hco : pullback.fst (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ≫ x' ≫ Spec.map (CommRingCat.ofHom
        (algebraMap R R')) =
      A.act ≫ x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ A.act_comp; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [pullback.condition, hra1]
  obtain ⟨f, hpf⟩ := Cofork.IsColimit.desc' hcolim (x' ≫ Spec.map (CommRingCat.ofHom (algebraMap R
    R'))) hco
  obtain ⟨e, he, -, hc⟩ :=
    AlgebraicGeometry.DescentAction.effective_of_isPullback_of_flat_surjective
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))) A p w hR f hpf
  exact ⟨Y, f, e, he, hc⟩

end

end Src_DotTwoNeronPort143

section Src_DotTwoNeronPort221

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
namespace AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_AffSES_exists_connectingHom

open AlgebraicGeometry
open CategoryTheory

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace LES

universe u

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
variable (K : V.OrderedAffineCover) {F₁ F₂ F₃ : OModulePresheaf π} (S : AffSES F₁ F₂ F₃)


omit [IsSeparated π] in
theorem mem_comap_range_iff {F : OModulePresheaf π} {i : ℕ} (x : LinearMap.ker (F.d K (i + 1))) :
    x ∈ (LinearMap.range (F.d K i)).comap (LinearMap.ker (F.d K (i + 1))).subtype
      ↔ ∃ c, F.d K i c = x.1 := by
  simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]

theorem cochain_ses (i : ℕ) :
    Function.Injective ((AffHom.cochainMap (π := π) K S.inc) i) ∧ Function.Surjective ((AffHom.cochainMap (π := π) K S.proj) i) ∧ LinearMap.range ((AffHom.cochainMap (π := π) K S.inc) i) =
      LinearMap.ker ((AffHom.cochainMap (π := π) K S.proj) i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hfg
    exact funext fun s => S.injective (K.affineInter π s) (congrFun hfg s)
  · intro g
    choose lift hlift using fun s => S.surjective (K.affineInter π s) (g s)
    exact ⟨lift, funext hlift⟩
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      refine LinearMap.mem_ker.mpr (funext fun s => ?_)
      change S.proj.app (K.affineInter π s) (S.inc.app (K.affineInter π s) (f s)) = 0
      have hzero : S.inc.app (K.affineInter π s) (f s) ∈ LinearMap.ker (S.proj.app (K.affineInter
        π s)) :=
        (S.exact (K.affineInter π s)) ▸ LinearMap.mem_range_self _ (f s)
      exact hzero
    · intro g hg
      have hgs : ∀ s, g s ∈ LinearMap.range (S.inc.app (K.affineInter π s)) := fun s =>
        (S.exact (K.affineInter π s)).symm ▸ LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp
          hg) s)
      choose lift hlift using hgs
      exact ⟨lift, funext hlift⟩

theorem snake_data (i : ℕ) (z : LinearMap.ker (F₃.d K i)) :
    ∃ (k₀ : LinearMap.ker (F₁.d K (i + 1))) (f₀ : F₂.cochain K i),
      (AffHom.cochainMap (π := π) K S.proj) i f₀ = z.1 ∧ (AffHom.cochainMap (π := π) K S.inc) (i + 1) k₀.1 = F₂.d K i f₀ ∧
        ∀ f, (AffHom.cochainMap (π := π) K S.proj) i f = z.1 → ∃ h, (AffHom.cochainMap (π := π) K S.inc) (i + 1) k₀.1 = F₂.d K i f + (AffHom.cochainMap (π := π) K S.inc) (i + 1) (F₁.d K i h) := by
  obtain ⟨f₀, hf₀⟩ := (cochain_ses K S i).2.1 z.1
  have hdF : F₂.d K i f₀ ∈ LinearMap.range ((AffHom.cochainMap (π := π) K S.inc) (i + 1)) := by
    rw [(cochain_ses K S (i + 1)).2.2]
    refine LinearMap.mem_ker.mpr ?_
    rw [← LinearMap.comp_apply, AffHom.cochainMap_comp_d, LinearMap.comp_apply, hf₀]
    exact LinearMap.mem_ker.mp z.2
  obtain ⟨k₀, hk₀⟩ := hdF
  have hk₀c : k₀ ∈ LinearMap.ker (F₁.d K (i + 1)) := by
    refine LinearMap.mem_ker.mpr ((cochain_ses K S (i + 2)).1 ?_)
    rw [← LinearMap.comp_apply, AffHom.cochainMap_comp_d, LinearMap.comp_apply, hk₀, map_zero]
    exact OModulePresheaf.d_comp_d_apply F₂ K i f₀
  refine ⟨⟨k₀, hk₀c⟩, f₀, hf₀, hk₀, fun f hf => ?_⟩
  have hdiff : f₀ - f ∈ LinearMap.range ((AffHom.cochainMap (π := π) K S.inc) i) := by
    rw [(cochain_ses K S i).2.2]
    exact LinearMap.mem_ker.mpr (by rw [map_sub, hf₀, hf, sub_self])
  obtain ⟨h, hh⟩ := hdiff
  refine ⟨h, ?_⟩
  rw [← LinearMap.comp_apply, AffHom.cochainMap_comp_d, LinearMap.comp_apply, hh, map_sub, hk₀]
  abel

noncomputable def delta0 (i : ℕ) : LinearMap.ker (F₃.d K i) →ₗ[R] F₁.HSucc K i := by
  classical
  choose k₀ f₀ hf₀ hk₀ hany using snake_data K S i
  refine
    { toFun := fun z => Submodule.Quotient.mk (k₀ z)
      map_add' := fun z₁ z₂ => (Submodule.Quotient.eq _).mpr ?_
      map_smul' := fun r z => (Submodule.Quotient.eq _).mpr ?_ }
  · obtain ⟨h, hh⟩ := hany (z₁ + z₂) (f₀ z₁ + f₀ z₂) (by rw [map_add, hf₀, hf₀]; rfl)
    refine (mem_comap_range_iff K _).mpr ⟨h, (cochain_ses K S (i + 1)).1 ?_⟩
    change (AffHom.cochainMap (π := π) K S.inc) (i + 1) (F₁.d K i h) = (AffHom.cochainMap (π := π) K S.inc) (i + 1) (k₀ (z₁ + z₂) - (k₀ z₁ + k₀ z₂)).1
    rw [show ((k₀ (z₁ + z₂) - (k₀ z₁ + k₀ z₂) : LinearMap.ker (F₁.d K (i + 1))).1 : _)
        = (k₀ (z₁ + z₂)).1 - ((k₀ z₁).1 + (k₀ z₂).1) from rfl,
      map_sub, map_add, hh, hk₀, hk₀, map_add]
    abel
  · obtain ⟨h, hh⟩ := hany (r • z) (r • f₀ z) (by rw [map_smul, hf₀]; rfl)
    refine (mem_comap_range_iff K _).mpr ⟨h, (cochain_ses K S (i + 1)).1 ?_⟩
    change (AffHom.cochainMap (π := π) K S.inc) (i + 1) (F₁.d K i h) = (AffHom.cochainMap (π := π) K S.inc) (i + 1) (k₀ (r • z) - r • k₀ z).1
    rw [show ((k₀ (r • z) - r • k₀ z : LinearMap.ker (F₁.d K (i + 1))).1 : _)
        = (k₀ (r • z)).1 - r • (k₀ z).1 from rfl,
      map_sub, map_smul, hh, hk₀, map_smul]
    abel

theorem delta0_spec (i : ℕ) (z : LinearMap.ker (F₃.d K i)) :
    ∃ (k₀ : LinearMap.ker (F₁.d K (i + 1))) (f₀ : F₂.cochain K i),
      delta0 K S i z = Submodule.Quotient.mk k₀ ∧ (AffHom.cochainMap (π := π) K S.proj) i f₀ = z.1 ∧ (AffHom.cochainMap (π := π) K S.inc) (i + 1) k₀.1 = F₂.d K i f₀ ∧
        ∀ f, (AffHom.cochainMap (π := π) K S.proj) i f = z.1 → ∃ h, (AffHom.cochainMap (π := π) K S.inc) (i + 1) k₀.1 = F₂.d K i f + (AffHom.cochainMap (π := π) K S.inc) (i + 1) (F₁.d K i h) := by
  classical
  obtain ⟨f₀, hf₀, hk₀, hany⟩ := Classical.choose_spec (snake_data K S i z)
  exact ⟨_, f₀, rfl, hf₀, hk₀, hany⟩

theorem delta0_eq_zero_of_mem_range (j : ℕ) (z : LinearMap.ker (F₃.d K (j + 1)))
    (hz : ∃ w, F₃.d K j w = z.1) : delta0 K S (j + 1) z = 0 := by
  obtain ⟨w, hw⟩ := hz
  obtain ⟨w', hw'⟩ := (cochain_ses K S j).2.1 w
  have hπf : (AffHom.cochainMap (π := π) K S.proj) (j + 1) (F₂.d K j w') = z.1 := by
    rw [← LinearMap.comp_apply, AffHom.cochainMap_comp_d, LinearMap.comp_apply, hw', hw]
  obtain ⟨k₀, f₀, hδ, -, -, hany⟩ := delta0_spec K S (j + 1) z
  obtain ⟨h, hh⟩ := hany _ hπf
  rw [hδ]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ((mem_comap_range_iff K _).mpr ⟨h, (cochain_ses K S
    (j + 2)).1 ?_⟩)
  rw [hh, OModulePresheaf.d_comp_d_apply, zero_add]

noncomputable def delta (i : ℕ) : F₃.HSucc K i →ₗ[R] F₁.HSucc K (i + 1) :=
  Submodule.liftQ _ (delta0 K S (i + 1)) fun z hz =>
    delta0_eq_zero_of_mem_range K S i z ((mem_comap_range_iff K _).mp hz)

theorem delta_mk (i : ℕ) (z : LinearMap.ker (F₃.d K (i + 1))) :
    delta K S i (Submodule.Quotient.mk z) = delta0 K S (i + 1) z := rfl

theorem ker_delta0_le_range (i : ℕ) :
    LinearMap.ker (delta0 K S i) ≤ LinearMap.range (S.proj.kerMap K i) := by
  intro z hz
  obtain ⟨k₀, f₀, hδ, hf₀, hk₀, -⟩ := delta0_spec K S i z
  rw [LinearMap.mem_ker, hδ] at hz
  obtain ⟨h', hh'⟩ := (mem_comap_range_iff K _).mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
  have hdF : F₂.d K i (f₀ - (AffHom.cochainMap (π := π) K S.inc) i h') = 0 := by
    have hchain := LinearMap.congr_fun (AffHom.cochainMap_comp_d K S.inc i) h'
    simp only [LinearMap.comp_apply] at hchain
    rw [map_sub, ← hchain, hh', hk₀, sub_self]
  refine ⟨⟨f₀ - (AffHom.cochainMap (π := π) K S.inc) i h', LinearMap.mem_ker.mpr hdF⟩, Subtype.ext ?_⟩
  change (AffHom.cochainMap (π := π) K S.proj) i (f₀ - (AffHom.cochainMap (π := π) K S.inc) i h') = z.1
  have hιker : (AffHom.cochainMap (π := π) K S.proj) i ((AffHom.cochainMap (π := π) K S.inc) i h') = 0 := LinearMap.mem_ker.mp ((cochain_ses K S i).2.2 ▸ ⟨h', rfl⟩)
  rw [map_sub, hf₀, hιker, sub_zero]

theorem ker_delta_le_range (i : ℕ) :
    LinearMap.ker (delta K S i) ≤ LinearMap.range (S.proj.HSuccMap K i) := by
  intro z hz
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hw0 : delta0 K S (i + 1) w = 0 :=
    (delta_mk K S i w).symm.trans (LinearMap.mem_ker.mp hz)
  obtain ⟨f', hf'⟩ := ker_delta0_le_range K S (i + 1) (LinearMap.mem_ker.mpr hw0)
  exact ⟨Submodule.Quotient.mk f', by rw [AffHom.HSuccMap_mk, hf']⟩

theorem ker_HSuccMap_zero_le_range_delta0 :
    LinearMap.ker (S.inc.HSuccMap K 0) ≤ LinearMap.range (delta0 K S 0) := by
  intro z hz
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hιk : ∃ f, F₂.d K 0 f = (S.inc.kerMap K 1 k).1 := by
    rw [LinearMap.mem_ker, AffHom.HSuccMap_mk] at hz
    exact (mem_comap_range_iff K _).mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
  obtain ⟨f, hf⟩ := hιk
  have hz₀ : (AffHom.cochainMap (π := π) K S.proj) 0 f ∈ LinearMap.ker (F₃.d K 0) :=
    LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, ← AffHom.cochainMap_comp_d, LinearMap.comp_apply, hf]
      exact LinearMap.mem_ker.mp ((cochain_ses K S 1).2.2 ▸ ⟨k.1, rfl⟩)
  refine ⟨⟨(AffHom.cochainMap (π := π) K S.proj) 0 f, hz₀⟩, ?_⟩
  obtain ⟨k₀, f₀, hδ, -, hk₀, hany⟩ := delta0_spec K S 0 ⟨(AffHom.cochainMap (π := π) K S.proj) 0 f, hz₀⟩
  obtain ⟨h, hh⟩ := hany f rfl
  rw [hδ]
  refine (Submodule.Quotient.eq _).mpr ((mem_comap_range_iff K _).mpr ⟨h, (cochain_ses K S 1).1 ?_⟩)
  rw [show ((k₀ - k : LinearMap.ker (F₁.d K 1)).1 : _) = k₀.1 - k.1 from rfl, map_sub, hh,
    show (AffHom.cochainMap (π := π) K S.inc) 1 k.1 = (S.inc.kerMap K 1 k).1 from rfl, ← hf]
  abel

theorem ker_HSuccMap_succ_le_range_delta (i : ℕ) :
    LinearMap.ker (S.inc.HSuccMap K (i + 1)) ≤ LinearMap.range (delta K S i) := by
  intro z hz
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hιk : ∃ f, F₂.d K (i + 1) f = (S.inc.kerMap K (i + 2) k).1 := by
    rw [LinearMap.mem_ker, AffHom.HSuccMap_mk] at hz
    exact (mem_comap_range_iff K _).mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
  obtain ⟨f, hf⟩ := hιk
  have hz₀ : (AffHom.cochainMap (π := π) K S.proj) (i + 1) f ∈ LinearMap.ker (F₃.d K (i + 1)) :=
    LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, ← AffHom.cochainMap_comp_d, LinearMap.comp_apply, hf]
      exact LinearMap.mem_ker.mp ((cochain_ses K S (i + 2)).2.2 ▸ ⟨k.1, rfl⟩)
  refine ⟨Submodule.Quotient.mk ⟨(AffHom.cochainMap (π := π) K S.proj) (i + 1) f, hz₀⟩, ?_⟩
  rw [delta_mk]
  obtain ⟨k₀, f₀, hδ, -, hk₀, hany⟩ := delta0_spec K S (i + 1) ⟨(AffHom.cochainMap (π := π) K S.proj) (i + 1) f, hz₀⟩
  obtain ⟨h, hh⟩ := hany f rfl
  rw [hδ]
  refine (Submodule.Quotient.eq _).mpr ((mem_comap_range_iff K _).mpr ⟨h, (cochain_ses K S (i +
    2)).1 ?_⟩)
  rw [show ((k₀ - k : LinearMap.ker (F₁.d K (i + 2))).1 : _) = k₀.1 - k.1 from rfl, map_sub, hh,
    show (AffHom.cochainMap (π := π) K S.inc) (i + 2) k.1 = (S.inc.kerMap K (i + 2) k).1 from rfl, ← hf]
  abel

end AlgebraicGeometry.OModulePresheaf.LES

universe u
end AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_AffSES_exists_connectingHom
end ProofImplementation

universe u
open AlgebraicCurves.Cohomology.Sheaves.Proofs.OModulePresheaf_AffSES_exists_connectingHom AlgebraicGeometry CategoryTheory in
open AlgebraicGeometry AlgebraicGeometry AlgebraicGeometry.OModulePresheaf
  AlgebraicGeometry.OModulePresheaf in
theorem AlgebraicGeometry.OModulePresheaf.AffSES.exists_connectingHom {R : Type u}
    [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
    {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K :
      V.OrderedAffineCover) :
    ∃ (δ₀ : F₃.H0 K →ₗ[R] F₁.HSucc K 0) (δ : ∀ i : ℕ, F₃.HSucc K i →ₗ[R] F₁.HSucc K (i + 1)),
      LinearMap.ker δ₀ ≤ LinearMap.range (S.proj.H0Map K) ∧ (∀ i, LinearMap.ker (δ i) ≤
      LinearMap.range (S.proj.HSuccMap K i)) ∧ LinearMap.ker (S.inc.HSuccMap K 0) ≤
      LinearMap.range δ₀ ∧ (∀ i, LinearMap.ker (S.inc.HSuccMap K (i + 1)) ≤ LinearMap.range (δ i))
      :=
  ⟨LES.delta0 K S 0, fun i => LES.delta K S i, LES.ker_delta0_le_range K S 0, fun i =>
    LES.ker_delta_le_range K S i,
    LES.ker_HSuccMap_zero_le_range_delta0 K S, fun i => LES.ker_HSuccMap_succ_le_range_delta K S i⟩

end Src_DotTwoNeronPort221

section Src_DotTwoNeronPort223

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_affSES_mid

open AlgebraicGeometry
open CategoryTheory

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace LES

universe u

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsSeparated π]
variable (K : V.OrderedAffineCover) {F₁ F₂ F₃ : OModulePresheaf π} (S : AffSES F₁ F₂ F₃)


omit [IsSeparated π] in
theorem mem_comap_range_iff {F : OModulePresheaf π} {i : ℕ} (x : LinearMap.ker (F.d K (i + 1))) :
    x ∈ (LinearMap.range (F.d K i)).comap (LinearMap.ker (F.d K (i + 1))).subtype
      ↔ ∃ c, F.d K i c = x.1 := by
  simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]

theorem cochain_ses (i : ℕ) :
    Function.Injective ((AffHom.cochainMap (π := π) K S.inc) i) ∧ Function.Surjective ((AffHom.cochainMap (π := π) K S.proj) i) ∧ LinearMap.range ((AffHom.cochainMap (π := π) K S.inc) i) =
      LinearMap.ker ((AffHom.cochainMap (π := π) K S.proj) i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hfg
    exact funext fun s => S.injective (K.affineInter π s) (congrFun hfg s)
  · intro g
    choose lift hlift using fun s => S.surjective (K.affineInter π s) (g s)
    exact ⟨lift, funext hlift⟩
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      refine LinearMap.mem_ker.mpr (funext fun s => ?_)
      change S.proj.app (K.affineInter π s) (S.inc.app (K.affineInter π s) (f s)) = 0
      have hzero : S.inc.app (K.affineInter π s) (f s) ∈ LinearMap.ker (S.proj.app (K.affineInter
        π s)) :=
        (S.exact (K.affineInter π s)) ▸ LinearMap.mem_range_self _ (f s)
      exact hzero
    · intro g hg
      have hgs : ∀ s, g s ∈ LinearMap.range (S.inc.app (K.affineInter π s)) := fun s =>
        (S.exact (K.affineInter π s)).symm ▸ LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp
          hg) s)
      choose lift hlift using hgs
      exact ⟨lift, funext hlift⟩

theorem ker_kerMap_le_range (i : ℕ) :
    LinearMap.ker (S.proj.kerMap K i) ≤ LinearMap.range (S.inc.kerMap K i) := by
  intro f hf
  have hf0 : f.1 ∈ LinearMap.range ((AffHom.cochainMap (π := π) K S.inc) i) :=
    (cochain_ses K S i).2.2 ▸ LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hf))
  obtain ⟨g, hg⟩ := hf0
  have hgc : g ∈ LinearMap.ker (F₁.d K i) :=
    LinearMap.mem_ker.mpr <| (cochain_ses K S (i + 1)).1 <| by
      rw [← LinearMap.comp_apply, AffHom.cochainMap_comp_d, LinearMap.comp_apply, hg,
        LinearMap.mem_ker.mp f.2, map_zero]
  exact ⟨⟨g, hgc⟩, Subtype.ext hg⟩

theorem ker_HSuccMap_le_range (i : ℕ) :
    LinearMap.ker (S.proj.HSuccMap K i) ≤ LinearMap.range (S.inc.HSuccMap K i) := by
  intro z hz
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hπf : ∃ w, F₃.d K i w = (S.proj.kerMap K (i + 1) f).1 := by
    rw [LinearMap.mem_ker, AffHom.HSuccMap_mk] at hz
    exact (mem_comap_range_iff K _).mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
  obtain ⟨w, hw⟩ := hπf
  obtain ⟨w', hw'⟩ := (cochain_ses K S i).2.1 w
  have hdiff : f.1 - F₂.d K i w' ∈ LinearMap.range ((AffHom.cochainMap (π := π) K S.inc) (i + 1)) := by
    rw [(cochain_ses K S (i + 1)).2.2]
    refine LinearMap.mem_ker.mpr ?_
    have hchain := LinearMap.congr_fun (AffHom.cochainMap_comp_d K S.proj i) w'
    simp only [LinearMap.comp_apply] at hchain
    rw [map_sub, hchain, hw', hw]
    exact sub_self _
  obtain ⟨g, hg⟩ := hdiff
  have hgc : g ∈ LinearMap.ker (F₁.d K (i + 1)) :=
    LinearMap.mem_ker.mpr <| (cochain_ses K S (i + 2)).1 <| by
      rw [← LinearMap.comp_apply, AffHom.cochainMap_comp_d, LinearMap.comp_apply, hg,
        map_sub, LinearMap.mem_ker.mp f.2, OModulePresheaf.d_comp_d_apply, sub_zero, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨g, hgc⟩, ?_⟩
  rw [AffHom.HSuccMap_mk]
  refine (Submodule.Quotient.eq _).mpr ((mem_comap_range_iff K _).mpr ⟨-w', ?_⟩)
  change F₂.d K i (-w') = (AffHom.cochainMap (π := π) K S.inc) (i + 1) g - f.1
  rw [map_neg, hg]; abel

end AlgebraicGeometry.OModulePresheaf.LES

universe u
end AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_affSES_mid
end ProofImplementation

universe u
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_affSES_mid AlgebraicGeometry CategoryTheory in
open AlgebraicCurves.Cohomology.Cech.Proofs in
open AlgebraicGeometry OModulePresheaf_cechFinite_of_affSES_mid.AlgebraicGeometry
  AlgebraicGeometry.OModulePresheaf
  OModulePresheaf_cechFinite_of_affSES_mid.AlgebraicGeometry.OModulePresheaf in
theorem AlgebraicGeometry.OModulePresheaf.cechFinite_of_affSES_mid {R : Type u} [CommRing
    R] [IsNoetherianRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    [IsSeparated π] {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K :
      V.OrderedAffineCover)
    (h₁ : F₁.CechFinite K) (h₃ : F₃.CechFinite K) : F₂.CechFinite K :=
  ⟨by have := h₁.1; have := h₃.1
      exact Module.Finite.of_ker_le_range_of_isNoetherianRing (S.inc.kerMap K 0) (S.proj.kerMap K 0)
        (LES.ker_kerMap_le_range K S 0),
    fun i => by
      have := h₁.2 i; have := h₃.2 i
      exact Module.Finite.of_ker_le_range_of_isNoetherianRing (S.inc.HSuccMap K i)
        (S.proj.HSuccMap K i)
        (LES.ker_HSuccMap_le_range K S i)⟩

end Src_DotTwoNeronPort223

section Src_DotTwoNeronPort235

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Opposite

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

structure Scheme.OrderedAffineCoverOf {V : Scheme.{u}} (W : V.Opens) where

  ι : Type u

  [instFintype : Fintype ι]

  [instLinearOrder : LinearOrder ι]

  U : ι → V.Opens

  isAffineOpen : ∀ i, IsAffineOpen (U i)

  le : ∀ i, U i ≤ W

  iSup_eq : ⨆ i, U i = W

instance Scheme.OrderedAffineCoverOf.instFintype_inst {V : Scheme.{u}} {W : V.Opens}
    (K : V.OrderedAffineCoverOf W) : Fintype K.ι := K.instFintype

instance Scheme.OrderedAffineCoverOf.instLinearOrder_inst {V : Scheme.{u}} {W : V.Opens}
    (K : V.OrderedAffineCoverOf W) : LinearOrder K.ι := K.instLinearOrder

namespace Scheme.OrderedAffineCoverOf

variable {W : V.Opens} (K : V.OrderedAffineCoverOf W)

def Idx (i : ℕ) : Type u := {s : Fin (i + 1) → K.ι // StrictMono s}

instance (i : ℕ) : Fintype (K.Idx i) := Subtype.fintype _
instance (i : ℕ) : DecidableEq (K.Idx i) := Classical.decEq _

def inter {i : ℕ} (s : K.Idx i) : V.Opens := ⨅ j, K.U (s.1 j)

def face {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) : K.Idx i :=
  ⟨s.1 ∘ Fin.succAbove j, s.2.comp (Fin.strictMono_succAbove j)⟩

theorem inter_le_inter_face {i : ℕ} (s : K.Idx (i + 1)) (j : Fin (i + 2)) :
    K.inter s ≤ K.inter (K.face s j) :=
  le_iInf fun k => iInf_le _ (j.succAbove k)

theorem inter_le {i : ℕ} (s : K.Idx i) (j : Fin (i + 1)) : K.inter s ≤ K.U (s.1 j) := iInf_le _ j

theorem inter_le_base {i : ℕ} (s : K.Idx i) : K.inter s ≤ W := (iInf_le _ 0).trans (K.le _)

abbrev altImg {i : ℕ} (s : K.Idx i) : Finset K.ι :=
  Finset.univ.image s.1

theorem card_altImg {i : ℕ} (s : K.Idx i) :
    (altImg K s).card = i + 1 := by
  rw [Finset.card_image_of_injective _ s.2.injective, Finset.card_univ, Fintype.card_fin]

theorem altIdx_canonical {i : ℕ} (s : K.Idx i) :
    s.1 = (altImg K s).orderEmbOfFin (card_altImg K s) :=
  Finset.orderEmbOfFin_unique _ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) s.2

theorem altIdx_eq_of_altImg {i : ℕ} {s t : K.Idx i}
    (h : altImg K s = altImg K t) : s = t := by
  apply Subtype.ext
  rw [altIdx_canonical K s]
  exact (Finset.orderEmbOfFin_unique (card_altImg K s)
    (fun k => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) t.2).symm

theorem altOpen_eq_biInf {i : ℕ} (s : K.Idx i) :
    K.inter s = ⨅ j ∈ altImg K s, K.U j := by
  refine le_antisymm (le_iInf₂ fun j hj => ?_) (le_iInf fun k => biInf_le _
    (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
  exact iInf_le _ k

theorem altImg_altFace {i : ℕ} (s : K.Idx (i + 1))
    (j : Fin (i + 2)) :
    altImg K (K.face s j)
      = (altImg K s).erase (s.1 j) := by
  ext x
  simp only [altImg, Scheme.OrderedAffineCoverOf.face, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨s.2.injective.ne (Fin.succAbove_ne j k), Fin.succAbove j k, rfl⟩
  · rintro ⟨hne, k, rfl⟩
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (fun h => hne (congrArg s.1 h))
    exact ⟨k', rfl⟩

def altOfFinset {i : ℕ} (T : Finset K.ι) (hT : T.card = i + 1) :
    K.Idx i :=
  ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono⟩

theorem altImg_altOfFinset {i : ℕ} (T : Finset K.ι) (hT : T.card = i + 1) :
    altImg K (altOfFinset K T hT) = T :=
  Finset.image_orderEmbOfFin_univ T hT

theorem altImg_deg0 (σ : K.Idx 0) :
    altImg K σ = {σ.1 0} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0), fun x hx => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx; rw [← hj, Fin.fin_one_eq_zero j]

def altPos {i : ℕ} (s : K.Idx i) (j : K.ι)
    (hj : j ∈ altImg K s) : Fin (i + 1) :=
  ((altImg K s).orderIsoOfFin (card_altImg K s)).symm ⟨j, hj⟩

theorem altIdx_val_altPos {i : ℕ} (s : K.Idx i)
    (j : K.ι) (hj : j ∈ altImg K s) :
    s.1 (altPos K s j hj) = j := by
  rw [altIdx_canonical K s, ← Finset.coe_orderIsoOfFin_apply,
    altPos, OrderIso.apply_symm_apply]

theorem altPos_val {i : ℕ} (s : K.Idx i) (p : Fin (i + 1)) :
    altPos K s (s.1 p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)) = p :=
  s.2.injective (altIdx_val_altPos K s (s.1 p) _)

def altInsert {i : ℕ} (s : K.Idx i) (j : K.ι)
    (hj : j ∉ altImg K s) : K.Idx (i + 1) :=
  altOfFinset K (insert j (altImg K s))
    (by rw [Finset.card_insert_of_notMem hj, card_altImg])

theorem altImg_altInsert {i : ℕ} (s : K.Idx i)
    (j : K.ι) (hj : j ∉ altImg K s) :
    altImg K (altInsert K s j hj)
      = insert j (altImg K s) :=
  altImg_altOfFinset K _ _

def insPos {i : ℕ} (s : K.Idx i) (j : K.ι)
    (hj : j ∉ altImg K s) : Fin (i + 2) :=
  altPos K (altInsert K s j hj) j
    (by rw [altImg_altInsert]; exact Finset.mem_insert_self j _)

theorem altInsert_val_insPos {i : ℕ} (s : K.Idx i)
    (j : K.ι) (hj : j ∉ altImg K s) :
    (altInsert K s j hj).1 (insPos K s j hj) = j :=
  altIdx_val_altPos K _ j _

theorem altFace_altInsert_insPos {i : ℕ} (s : K.Idx i)
    (j : K.ι) (hj : j ∉ altImg K s) :
    K.face (altInsert K s j hj)
      (insPos K s j hj) = s := by
  apply altIdx_eq_of_altImg
  rw [altImg_altFace, altInsert_val_insPos,
    altImg_altInsert, Finset.erase_insert hj]

theorem altPos_congr {i : ℕ} {s t : K.Idx i}
    (h : s = t) (j : K.ι) (hjs : j ∈ altImg K s)
    (hjt : j ∈ altImg K t) :
    altPos K s j hjs = altPos K t j hjt := by
  subst h; rfl

theorem altInsert_altFace_altPos {i : ℕ} (σ : K.Idx (i + 1))
    (j : K.ι) (hj : j ∈ altImg K σ)
    (hjp : j ∉ altImg K
      (K.face σ (altPos K σ j hj))) :
    altInsert K (K.face σ (altPos K σ j hj))
      j hjp = σ := by
  apply altIdx_eq_of_altImg
  rw [altImg_altInsert, altImg_altFace,
    altIdx_val_altPos, Finset.insert_erase hj]

theorem insPos_altFace_altPos {i : ℕ} (σ : K.Idx (i + 1))
    (j : K.ι) (hj : j ∈ altImg K σ)
    (hjp : j ∉ altImg K
      (K.face σ (altPos K σ j hj))) :
    insPos K (K.face σ (altPos K σ j hj)) j hjp
      = altPos K σ j hj := by
  unfold insPos
  exact altPos_congr K
    (altInsert_altFace_altPos K σ j hj hjp) j _ hj

theorem altFace_altInsert_ne {i : ℕ} (s : K.Idx (i + 1))
    (j : K.ι) (hj : j ∉ altImg K s)
    (k : Fin (i + 3)) (hk : k ≠ insPos K s j hj) :
    ∃ (p : Fin (i + 2)) (hjp : j ∉ altImg K (K.face s p)),
      K.face (altInsert K s j hj) k
        = altInsert K (K.face s p) j hjp
      ∧ (altInsert K s j hj).1 k = s.1 p := by
  set m := (altInsert K s j hj).1 k with hm_def
  have hmne : m ≠ j := fun heq => hk ((altInsert K s j hj).2.injective
    (heq.trans (altInsert_val_insPos K s j hj).symm))
  have hmem : m ∈ altImg K s := by
    have : m ∈ altImg K (altInsert K s j hj) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [altImg_altInsert] at this
    exact (Finset.mem_insert.mp this).resolve_left hmne
  refine ⟨altPos K s m hmem, ?_, ?_, ?_⟩
  · rw [altImg_altFace, altIdx_val_altPos]
    exact fun h => hj (Finset.mem_of_mem_erase h)
  · apply altIdx_eq_of_altImg
    rw [altImg_altFace, altImg_altInsert,
      altImg_altInsert, altImg_altFace,
      altIdx_val_altPos, Finset.erase_insert_of_ne hmne.symm]
  · exact (altIdx_val_altPos K s m hmem).symm

end Scheme.OrderedAffineCoverOf

namespace Scheme.OrderedAffineCover

def toCoverOf (K : V.OrderedAffineCover) : V.OrderedAffineCoverOf ⊤ where
  ι := K.ι
  U := K.U
  isAffineOpen := K.isAffineOpen
  le _ := le_top
  iSup_eq := K.iSup_eq_top

@[simp] theorem toCoverOf_U (K : V.OrderedAffineCover) (i : K.ι) : K.toCoverOf.U i = K.U i := rfl

def restrict (π : V ⟶ Spec (.of R)) [IsSeparated π] (K : V.OrderedAffineCover) {W : V.Opens}
    (hW : IsAffineOpen W) : V.OrderedAffineCoverOf W where
  ι := K.ι
  U i := K.U i ⊓ W
  isAffineOpen i := isAffineOpen_inf_of_isSeparated π (K.isAffineOpen i) hW
  le _ := inf_le_right
  iSup_eq := by rw [← iSup_inf_eq, K.iSup_eq_top, top_inf_eq]

@[simp] theorem restrict_U (π : V ⟶ Spec (.of R)) [IsSeparated π] (K : V.OrderedAffineCover) {W
    : V.Opens}
    (hW : IsAffineOpen W) (i : K.ι) : (K.restrict π hW).U i = K.U i ⊓ W := rfl

end Scheme.OrderedAffineCover

namespace Scheme.OrderedAffineCoverOf

variable (π : V ⟶ Spec (.of R)) {W : V.Opens} (K : V.OrderedAffineCoverOf W)

abbrev moduleSections : ∀ O : V.Opens, Module R Γ(V, O) :=
  fun O => (Scheme.TwoAffineOpenCover.algebraOfHom π O).toModule

abbrev cochain (i : ℕ) : Type u := ∀ s : K.Idx i, Γ(V, K.inter s)

def res {O O' : V.Opens} (h : O ≤ O') :
    letI := moduleSections π
    (Γ(V, O') : Type u) →ₗ[R] (Γ(V, O) : Type u) :=
  (OModulePresheaf.unit π).res h

theorem res_apply {O O' : V.Opens} (h : O ≤ O') (x : Γ(V, O')) :
    res π h x = (V.presheaf.map (homOfLE h).op).hom x := rfl

def d (i : ℕ) :
    letI := moduleSections π
    K.cochain i →ₗ[R] K.cochain (i + 1) :=
  letI := moduleSections π
  LinearMap.pi fun s => ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((res π (K.inter_le_inter_face s j)).comp (LinearMap.proj (K.face s j)))

theorem d_apply (i : ℕ) (f : K.cochain i) (s : K.Idx (i + 1)) :
    letI := moduleSections π
    K.d π i f s = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (V.presheaf.map (homOfLE (K.inter_le_inter_face s j)).op).hom (f (K.face s j)) := by
  simp only [d, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, res_apply]

def aug :
    letI := moduleSections π
    (Γ(V, W) : Type u) →ₗ[R] K.cochain 0 :=
  letI := moduleSections π
  LinearMap.pi fun s => res π (K.inter_le_base s)

theorem aug_apply (w : Γ(V, W)) (s : K.Idx 0) :
    letI := moduleSections π
    K.aug π w s = (V.presheaf.map (homOfLE (K.inter_le_base s)).op).hom w := rfl

abbrev H0 : Type u :=
  letI := moduleSections π
  LinearMap.ker (K.d π 0)

abbrev HSucc (i : ℕ) : Type u :=
  letI := moduleSections π
  LinearMap.ker (K.d π (i + 1)) ⧸ (LinearMap.range (K.d π i)).comap (LinearMap.ker (K.d π (i +
      1))).subtype

end Scheme.OrderedAffineCoverOf

theorem Scheme.OrderedAffineCover.d_toCoverOf (π : V ⟶ Spec (.of R)) (K : V.OrderedAffineCover)
    (i : ℕ) :
    K.toCoverOf.d π i = (OModulePresheaf.unit π).d K i := rfl

end AlgebraicGeometry

end

end Src_DotTwoNeronPort235

section Src_DotTwoSplitTorusAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace DotTwoMerel
noncomputable section
universe u v

private theorem homogroup_conj_add {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [BraidedCategory C]
    {A B : CommGrp C} (e : A ≅ B) (f g h : A ⟶ A)
    (hh : h.hom.hom.hom = f.hom.hom.hom * g.hom.hom.hom) :
    (e.homCongr e h).hom.hom.hom =
      (e.homCongr e f).hom.hom.hom * (e.homCongr e g).hom.hom.hom := by
  change e.inv.hom.hom.hom ≫ h.hom.hom.hom ≫ e.hom.hom.hom.hom =
    (e.inv.hom.hom.hom ≫ f.hom.hom.hom ≫ e.hom.hom.hom.hom) *
      (e.inv.hom.hom.hom ≫ g.hom.hom.hom ≫ e.hom.hom.hom.hom)
  rw [hh, MonObj.mul_comp, MonObj.comp_mul]

variable {K : Type u} [Field K]

variable {G : (CommGrp (Over (Spec (CommRingCat.of (K)))))} (E : SemiabelianExtension G)
variable (htriv : TorusProperHomTrivial (K := K))
variable {r : ℕ} (e : E.torus ≅ GroupSchemes.splitTorus K r)

def splitTorusRestrictedEnd (f : G ⟶ G) :
    GroupSchemes.splitTorus K r ⟶ GroupSchemes.splitTorus K r := by
  let v : E.torus ⟶ E.torus := torusRestrict E E htriv f
  exact Iso.homCongr e e v

theorem splitTorusRestrictedEnd_id :
    splitTorusRestrictedEnd E htriv e (𝟙 G) = 𝟙 _ := by
  unfold splitTorusRestrictedEnd
  rw [torusRestrict_id E htriv]
  change e.inv ≫ 𝟙 E.torus ≫ e.hom = 𝟙 _
  rw [Category.id_comp, e.inv_hom_id]

theorem splitTorusRestrictedEnd_comp (f g : G ⟶ G) :
    splitTorusRestrictedEnd E htriv e (f ≫ g) =
      splitTorusRestrictedEnd E htriv e f ≫ splitTorusRestrictedEnd E htriv e g := by
  unfold splitTorusRestrictedEnd
  rw [torusRestrict_comp E E htriv E]
  change e.inv ≫ (torusRestrict E E htriv f ≫ torusRestrict E E htriv g) ≫ e.hom =
    (e.inv ≫ torusRestrict E E htriv f ≫ e.hom) ≫ (e.inv ≫ torusRestrict E E htriv g ≫ e.hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem splitTorusRestrictedEnd_add (f g : G ⟶ G) :
    (splitTorusRestrictedEnd E htriv e (pointwiseTorusProduct f g)).hom.hom.hom =
      (splitTorusRestrictedEnd E htriv e f).hom.hom.hom *
        (splitTorusRestrictedEnd E htriv e g).hom.hom.hom := by
  dsimp only [splitTorusRestrictedEnd]
  rw [torusRestrict_add E E htriv f g]
  exact homogroup_conj_add e _ _ _ (pointwiseTorusProduct_hom _ _)

def semiabelianSplitTorusCharacterAction {S : Type*} [Ring S]
    (a : S → (G ⟶ G)) (hone : a 1 = 𝟙 G)
    (hmul : ∀ x y, a (x * y) = a y ≫ a x)
    (hadd : ∀ x y, a (x + y) = pointwiseTorusProduct (a x) (a y)) :
    Sᵐᵒᵖ →+* Module.End ℤ (Fin r → ℤ) :=
  GroupSchemes.splitTorusCharacterRingHom K (fun x => splitTorusRestrictedEnd E htriv e (a x))
    (by rw [hone, splitTorusRestrictedEnd_id])
    (fun x y => by rw [hmul, splitTorusRestrictedEnd_comp])
    (fun x y => by rw [hadd, splitTorusRestrictedEnd_add])

include htriv e in
theorem semiabelian_projection_isIso_of_split_torus_action
    {S D : Type*} [Ring S] [DivisionRing D] [Algebra ℚ D] {g : ℕ}
    (a : S → (G ⟶ G)) (hone : a 1 = 𝟙 G)
    (hmul : ∀ x y, a (x * y) = a y ≫ a x)
    (hadd : ∀ x y, a (x + y) = pointwiseTorusProduct (a x) (a y))
    (ed : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) (hg : 0 < g)
    (hD : Module.finrank ℚ D = 2 * g) (hr : r ≤ g) :
    IsIso E.projection.hom.hom.hom.left := by
  have hz := MerelToricCharacter.rationalCharacter_rank_zero
    (semiabelianSplitTorusCharacterAction E htriv e a hone hmul hadd) ed hg hD hr
  have e₀ : E.torus ≅ GroupSchemes.splitTorus K 0 :=
    cast (congrArg (fun n : ℕ => E.torus ≅ GroupSchemes.splitTorus K n) hz) e
  exact semiabelian_projection_isIso_of_zero_split_torus E e₀

include htriv e in
theorem semiabelian_projection_isIso_of_split_torus_action_dim
    {S D : Type*} [Ring S] [DivisionRing D] [Algebra ℚ D] {g : ℕ}
    (a : S → (G ⟶ G)) (hone : a 1 = 𝟙 G)
    (hmul : ∀ x y, a (x * y) = a y ≫ a x)
    (hadd : ∀ x y, a (x + y) = pointwiseTorusProduct (a x) (a y))
    (ed : D ≃ₐ[ℚ] (ℚ ⊗[ℤ] S)) (hg : 0 < g)
    (hD : Module.finrank ℚ D = 2 * g)
    (hdim : topologicalKrullDim G.X.left ≤ (g : WithBot ℕ∞)) :
    IsIso E.projection.hom.hom.hom.left := by
  exact semiabelian_projection_isIso_of_split_torus_action E htriv e a hone hmul hadd ed hg hD
    (semiabelian_split_torus_rank_bound E e hdim)

end
end DotTwoMerel

end Src_DotTwoSplitTorusAction

section Src_DotTwoTamePort015

noncomputable section

namespace RamificationTheory.HilbertRamification.DiscreteValuationRing

universe u v

private theorem principalUnitMultipliers_mem_inertia
    (R : Type u) [CommRing R] [IsLocalRing R]
    (G : Type v) [Group G] [MulSemiringAction G R] (σ : G)
    (hσ : ∀ x : R, ∃ a : Rˣ,
      σ • x = x * (a : R) ∧ (a : R) - 1 ∈ IsLocalRing.maximalIdeal R) :
    σ ∈ (IsLocalRing.maximalIdeal R).inertia G := by
  intro x
  obtain ⟨a, ha, hprincipal⟩ := hσ x
  rw [ha, ← mul_sub_one]
  exact (IsLocalRing.maximalIdeal R).mul_mem_left x hprincipal

open RamificationTheory.HilbertRamification.ValuationSubring in

theorem principalUnitMultipliers_pow_prime_eq_one
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField V) p] [Finite (decompositionGroup K V)]
    (σ : decompositionGroup K V)
    (hσ : ∀ x : V, ∃ a : Vˣ,
      σ • x = x * (a : V) ∧ (a : V) - 1 ∈ IsLocalRing.maximalIdeal V) :
    ∃ n : ℕ, σ ^ (p ^ n) = 1 := by
  have hIeq : (IsLocalRing.maximalIdeal V).inertia (decompositionGroup K V) =
      inertiaGroup K V :=
    TameAbhyankar.SGA1.TameInertiaCyclicCore.valuationSubring_maximalIdeal_inertia_eq K V
  have hI : σ ∈ inertiaGroup K V := hIeq ▸
    principalUnitMultipliers_mem_inertia V (decompositionGroup K V) σ hσ
  let τ : inertiaGroup K V := ⟨σ, hI⟩
  have hτ : τ ∈ ramificationGroup K V :=
    (mem_ramificationGroup_iff_principalUnitMultipliers K V τ).mpr hσ
  obtain ⟨n, hn⟩ :=
    ramificationGroup_isPGroup_of_residueChar K V p ⟨τ, hτ⟩
  refine ⟨n, ?_⟩
  exact congrArg (fun t : ramificationGroup K V =>
    ((t : inertiaGroup K V) : decompositionGroup K V)) hn

open RamificationTheory.HilbertRamification.ValuationSubring in

theorem principalUnitMultipliers_eq_one_of_residueCharZero
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L)
    [CharZero (IsLocalRing.ResidueField V)] [Finite (decompositionGroup K V)]
    (σ : decompositionGroup K V)
    (hσ : ∀ x : V, ∃ a : Vˣ,
      σ • x = x * (a : V) ∧ (a : V) - 1 ∈ IsLocalRing.maximalIdeal V) : σ = 1 := by
  have hIeq : (IsLocalRing.maximalIdeal V).inertia (decompositionGroup K V) =
      inertiaGroup K V :=
    TameAbhyankar.SGA1.TameInertiaCyclicCore.valuationSubring_maximalIdeal_inertia_eq K V
  have hI : σ ∈ inertiaGroup K V := hIeq ▸
    principalUnitMultipliers_mem_inertia V (decompositionGroup K V) σ hσ
  let τ : inertiaGroup K V := ⟨σ, hI⟩
  have hτ : τ ∈ ramificationGroup K V :=
    (mem_ramificationGroup_iff_principalUnitMultipliers K V τ).mpr hσ
  rw [ramificationGroup_eq_bot_of_residueCharZero K V] at hτ
  exact congrArg (fun t : inertiaGroup K V => (t : decompositionGroup K V)) hτ

open RamificationTheory.HilbertRamification.ValuationSubring in

theorem principalUnitInertia_isPGroup_of_residueChar
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField V) p]
    [Finite (decompositionGroup K V)] :
    IsPGroup p (principalUnitInertia V (decompositionGroup K V)) := by
  intro σ
  obtain ⟨n, hn⟩ := principalUnitMultipliers_pow_prime_eq_one K V p
    ((σ : (IsLocalRing.maximalIdeal V).inertia (decompositionGroup K V)) :
      decompositionGroup K V)
    ((mem_principalUnitInertia_iff_sub_one_mem V (decompositionGroup K V)
      (σ : (IsLocalRing.maximalIdeal V).inertia (decompositionGroup K V))).mp σ.property)
  refine ⟨n, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hn

open RamificationTheory.HilbertRamification.ValuationSubring in

theorem principalUnitInertia_eq_bot_of_residueCharZero
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V]
    [CharZero (IsLocalRing.ResidueField V)] [Finite (decompositionGroup K V)] :
    principalUnitInertia V (decompositionGroup K V) = ⊥ := by
  apply bot_unique
  intro σ hσ
  apply Subtype.ext
  exact principalUnitMultipliers_eq_one_of_residueCharZero K V
    (σ : decompositionGroup K V)
    ((mem_principalUnitInertia_iff_sub_one_mem V (decompositionGroup K V) σ).mp hσ)

end RamificationTheory.HilbertRamification.DiscreteValuationRing

end

end Src_DotTwoTamePort015

section Src_DotTwoTamePort066

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_extend_finite_prefix_one_step_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d n : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d)
    (pCorr qCorr : ℕ → R[X])
    (hprefix :
      ∀ r : ℕ, r ≤ n →
        ∃ fr : R[X],
          f - henselFactorization_henselIterate π g0 pCorr r *
              henselFactorization_henselIterate π h0 qCorr r =
            Polynomial.C (π ^ (r + 1)) * fr)
    {fn : R[X]}
    (hfactor :
      f - henselFactorization_henselIterate π g0 pCorr n *
          henselFactorization_henselIterate π h0 qCorr n =
        Polynomial.C (π ^ (n + 1)) * fn)
    (hgDeg : (henselFactorization_henselIterate π g0 pCorr n).natDegree ≤ m)
    (hhDeg : (henselFactorization_henselIterate π h0 qCorr n).natDegree ≤ d - m) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (∀ r : ℕ, r ≤ n →
          ∃ fr : R[X],
            f - henselFactorization_henselIterate π g0
                  (Function.update pCorr (n + 1) p) r *
                henselFactorization_henselIterate π h0
                  (Function.update qCorr (n + 1) q) r =
              Polynomial.C (π ^ (r + 1)) * fr) ∧
          f - henselFactorization_henselIterate π g0
                (Function.update pCorr (n + 1) p) (n + 1) *
              henselFactorization_henselIterate π h0
                (Function.update qCorr (n + 1) q) (n + 1) =
            Polynomial.C (π ^ (n + 2)) * fnNext ∧
            (henselFactorization_henselIterate π g0
                (Function.update pCorr (n + 1) p) (n + 1)).natDegree ≤ m ∧
              (henselFactorization_henselIterate π h0
                  (Function.update qCorr (n + 1) q) (n + 1)).natDegree ≤
                d - m ∧
                (∀ i : ℕ,
                  (henselFactorization_henselIterate π g0
                      (Function.update pCorr (n + 1) p) (n + 1) -
                    g0).coeff i ∈ IsLocalRing.maximalIdeal R) ∧
                  (∀ i : ℕ,
                    (henselFactorization_henselIterate π h0
                        (Function.update qCorr (n + 1) q) (n + 1) -
                      h0).coeff i ∈ IsLocalRing.maximalIdeal R) := by
  have hπpow : π ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hπne
  have hgSpan :
      ∀ i : ℕ,
        (henselFactorization_henselIterate π g0 pCorr n - g0).coeff i ∈
          Ideal.span ({π} : Set R) :=
    henselFactorization_henselIterate_span_singleton (π := π) g0 pCorr n
  have hhSpan :
      ∀ i : ℕ,
        (henselFactorization_henselIterate π h0 qCorr n - h0).coeff i ∈
          Ideal.span ({π} : Set R) :=
    henselFactorization_henselIterate_span_singleton (π := π) h0 qCorr n
  rcases henselFactorization_exists_one_step_update_with_degree_bounds_of_mem_span
      (π := π) (n := n + 1) (Nat.succ_pos n) hπpow hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (g := henselFactorization_henselIterate π g0 pCorr n)
      (h := henselFactorization_henselIterate π h0 qCorr n)
      (fn := fn) (a := a) (b := b) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hgSpan hhSpan hgDeg hhDeg hg0map hg0nat hgbar_nat hglead
      hh0 hbezFactor hfactor hmd with
    ⟨p, q, fnNext, hpDeg, hqDeg, hgNextDeg, hhNextDeg,
      _hgNextSpan, _hhNextSpan, hgNextRed, hhNextRed, hfactorNextRaw⟩
  have hfactorNext :
      f - (henselFactorization_henselIterate π g0 pCorr n +
            Polynomial.C (π ^ (n + 1)) * p) *
          (henselFactorization_henselIterate π h0 qCorr n +
            Polynomial.C (π ^ (n + 1)) * q) =
        Polynomial.C (π ^ (n + 2)) * fnNext := by
    simpa [Nat.add_assoc] using hfactorNextRaw
  refine ⟨p, q, fnNext, hpDeg, hqDeg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases hprefix r hr with ⟨fr, hfr⟩
    exact ⟨fr,
      henselFactorization_henselIterate_update_preserves_factor_of_le
        (π := π) (pCorr := pCorr) (qCorr := qCorr)
        (n := n) (r := r) hr p q fr hfr⟩
  · exact henselFactorization_henselIterate_update_next_factor
      (π := π) (f := f) (g0 := g0) (h0 := h0)
      pCorr qCorr n p q fnNext hfactorNext
  · rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := g0) (corr := pCorr) (n := n) (c := p)]
    exact hgNextDeg
  · rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := h0) (corr := qCorr) (n := n) (c := q)]
    exact hhNextDeg
  · intro i
    rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := g0) (corr := pCorr) (n := n) (c := p)]
    exact hgNextRed i
  · intro i
    rw [henselFactorization_henselIterate_update_next
      (π := π) (F0 := h0) (corr := qCorr) (n := n) (c := q)]
    exact hhNextRed i

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort066

section Src_DotTwoTamePort077

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

theorem principal_pow_mem_iff_abs_le
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π x : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0) (n : ℕ) :
    x ∈ (Ideal.span ({π} : Set
        (absoluteValueValuationSubring v hnonarch))) ^ n ↔
      v (x : K) ≤ v ((π : absoluteValueValuationSubring v hnonarch) : K) ^ n := by
  let V := absoluteValueValuationSubring v hnonarch
  have hπK_ne : ((π : V) : K) ≠ 0 := by
    intro hzero
    exact hπne (Subtype.ext hzero)
  constructor
  · intro hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨c, hc⟩
    have hc_abs : v ((c : V) : K) ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        v hnonarch ((c : V) : K)).1 c.property
    calc
      v (x : K) = v ((((π : V) : K) ^ n) * ((c : V) : K)) := by
        exact congrArg (fun y : V => v ((y : V) : K)) hc
      _ = v (((π : V) : K) ^ n) * v ((c : V) : K) := by rw [v.map_mul]
      _ = v ((π : V) : K) ^ n * v ((c : V) : K) := by rw [map_pow]
      _ ≤ v ((π : V) : K) ^ n * 1 :=
        mul_le_mul_of_nonneg_left hc_abs (pow_nonneg (v.nonneg _) n)
      _ = v ((π : V) : K) ^ n := by rw [mul_one]
  · intro hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    let cK : K := (x : K) / (((π : V) : K) ^ n)
    have hπpow_pos : 0 < v (((π : V) : K) ^ n) := by
      exact v.pos (pow_ne_zero n hπK_ne)
    have hcK_mem : cK ∈ V := by
      rw [mem_absoluteValueValuationSubring_iff]
      have hdiv :
          v cK = v (x : K) / v (((π : V) : K) ^ n) := by
        change v ((x : K) / (((π : V) : K) ^ n)) =
          v (x : K) / v (((π : V) : K) ^ n)
        rw [div_eq_mul_inv, v.map_mul, map_inv₀, div_eq_mul_inv]
      rw [hdiv]
      exact div_le_one_of_le₀ (by simpa [map_pow] using hx) (le_of_lt hπpow_pos)
    refine ⟨⟨cK, hcK_mem⟩, ?_⟩
    apply Subtype.ext
    change (x : K) = (((π : V) : K) ^ n) * cK
    change (x : K) =
      (((π : V) : K) ^ n) * ((x : K) / (((π : V) : K) ^ n))
    rw [mul_comm, div_mul_cancel₀]
    exact pow_ne_zero n hπK_ne

theorem principal_smodEq_iff_abs_sub_le
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π x y : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0) {n : ℕ} :
    x ≡ y [SMOD
      ((Ideal.span ({π} : Set
        (absoluteValueValuationSubring v hnonarch))) ^ n •
          ⊤ : Submodule
            (absoluteValueValuationSubring v hnonarch)
            (absoluteValueValuationSubring v hnonarch))] ↔
    v ((x : K) - (y : K)) ≤
      v ((π : absoluteValueValuationSubring v hnonarch) : K) ^ n := by
  let V := absoluteValueValuationSubring v hnonarch
  constructor
  · intro hxy
    have hmem : (x - y : V) ∈ (Ideal.span ({π} : Set V)) ^ n := by
      have h := SModEq.sub_mem.mp hxy
      simpa [smul_eq_mul, Ideal.mul_top, V] using h
    simpa using
      (principal_pow_mem_iff_abs_le
        v hnonarch (π := π) (x := x - y) hπne n).1 hmem
  · intro hxy
    rw [SModEq.sub_mem]
    have hmem : (x - y : V) ∈ (Ideal.span ({π} : Set V)) ^ n := by
      rw [principal_pow_mem_iff_abs_le
        v hnonarch (π := π) (x := x - y) hπne n]
      simpa using hxy
    simpa [smul_eq_mul, Ideal.mul_top, V] using hmem

theorem abs_sub_le_of_principal_smodEq
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π x y : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0) {n : ℕ}
    (hxy : x ≡ y [SMOD
      ((Ideal.span ({π} : Set
        (absoluteValueValuationSubring v hnonarch))) ^ n •
          ⊤ : Submodule
            (absoluteValueValuationSubring v hnonarch)
            (absoluteValueValuationSubring v hnonarch))]) :
    v ((x : K) - (y : K)) ≤
      v ((π : absoluteValueValuationSubring v hnonarch) : K) ^ n :=
  (principal_smodEq_iff_abs_sub_le
    v hnonarch (π := π) (x := x) (y := y) hπne).1 hxy

theorem principalHausdorff_of_nonzero_mem_maximalIdeal
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch)) :
    IsHausdorff (Ideal.span ({π} : Set
      (absoluteValueValuationSubring v hnonarch)))
      (absoluteValueValuationSubring v hnonarch) := by
  let V := absoluteValueValuationSubring v hnonarch
  refine ⟨?_⟩
  intro x hx
  have hπ_abs_lt : v ((π : V) : K) < 1 :=
    (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
      v hnonarch π).1 hπmem
  have hπK_ne : ((π : V) : K) ≠ 0 := by
    intro hzero
    exact hπne (Subtype.ext hzero)
  by_contra hxne
  have hxK_ne : (x : K) ≠ 0 := by
    intro hxzero
    exact hxne (Subtype.ext hxzero)
  have hx_abs_pos : 0 < v (x : K) := v.pos hxK_ne
  rcases exists_pow_lt_of_lt_one hx_abs_pos hπ_abs_lt with ⟨n, hn⟩
  have hxmem : x ∈ (Ideal.span ({π} : Set V)) ^ n := by
    have h := (SModEq.zero.mp (hx n))
    simpa [smul_eq_mul, Ideal.mul_top, V] using h
  have hx_abs_le :=
    (principal_pow_mem_iff_abs_le
      v hnonarch (π := π) (x := x) hπne n).1 hxmem
  exact not_lt_of_ge hx_abs_le hn

theorem principalPrecomplete_of_complete
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch)) :
    IsPrecomplete (Ideal.span ({π} : Set
      (absoluteValueValuationSubring v hnonarch)))
      (absoluteValueValuationSubring v hnonarch) := by
  let V := absoluteValueValuationSubring v hnonarch
  let I : Ideal V := Ideal.span ({π} : Set V)
  have hπ_abs_lt : v ((π : V) : K) < 1 :=
    (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
      v hnonarch π).1 hπmem
  have hπK_ne : ((π : V) : K) ≠ 0 := by
    intro hzero
    exact hπne (Subtype.ext hzero)
  have hπ_abs_pos : 0 < v ((π : V) : K) := v.pos hπK_ne
  refine ⟨?_⟩
  intro f hf
  let u : ℕ → WithAbs v := fun n => (WithAbs.equiv v).symm ((f n : V) : K)
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases exists_pow_lt_of_lt_one hε hπ_abs_lt with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm n hn
    wlog hmn : m ≤ n generalizing m n with H
    · have hnm : n ≤ m := le_of_not_ge hmn
      simpa [dist_comm] using H n hn m hm hnm
    have hsub_le :
        v (((f m : V) : K) - ((f n : V) : K)) ≤
          v ((π : V) : K) ^ m :=
      abs_sub_le_of_principal_smodEq
        v hnonarch (π := π) hπne (hf hmn)
    have hpow_le : v ((π : V) : K) ^ m ≤ v ((π : V) : K) ^ N :=
      pow_le_pow_of_le_one (le_of_lt hπ_abs_pos) hπ_abs_lt.le hm
    have hdist_le :
        dist (u m) (u n) ≤ v ((π : V) : K) ^ N := by
      calc
        dist (u m) (u n) =
            v (((f m : V) : K) - ((f n : V) : K)) := by
          simp [u, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs]
        _ ≤ v ((π : V) : K) ^ m := hsub_le
        _ ≤ v ((π : V) : K) ^ N := hpow_le
    exact hdist_le.trans_lt hN
  rcases (absoluteValueCompleteness_complete_iff_cauchySeq_converges v).1
      hcomplete u hu with
    ⟨a, ha⟩
  let aK : K := WithAbs.equiv v a
  have ha_dist_lt_one : ∃ N : ℕ, dist (u N) a < 1 := by
    rcases Filter.eventually_atTop.1
        ((Metric.tendsto_nhds.mp ha) 1 zero_lt_one) with
      ⟨N, hN⟩
    exact ⟨N, hN N le_rfl⟩
  rcases ha_dist_lt_one with ⟨N₁, hN₁⟩
  have ha_sub_lt_one :
      v (aK - ((f N₁ : V) : K)) < 1 := by
    have hfa : v (((f N₁ : V) : K) - aK) < 1 := by
      simpa [aK, u, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs] using hN₁
    have hneg : aK - ((f N₁ : V) : K) = -(((f N₁ : V) : K) - aK) := by
      ring
    rw [hneg]
    rw [v.map_neg]
    simpa using hfa
  have ha_mem : aK ∈ V := by
    rw [mem_absoluteValueValuationSubring_iff]
    have hfN_mem : v (((f N₁ : V) : K)) ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        v hnonarch (((f N₁ : V) : K))).1 (f N₁).property
    calc
      v aK = v (((f N₁ : V) : K) + (aK - ((f N₁ : V) : K))) := by
        ring_nf
      _ ≤ max (v (((f N₁ : V) : K))) (v (aK - ((f N₁ : V) : K))) :=
        LubinTate.Valuations.strong_triangle_of_nonarchimedean
          v hnonarch (((f N₁ : V) : K)) (aK - ((f N₁ : V) : K))
      _ ≤ 1 := max_le hfN_mem ha_sub_lt_one.le
  let L : V := ⟨aK, ha_mem⟩
  refine ⟨L, ?_⟩
  intro n
  have hπpow_pos : 0 < v ((π : V) : K) ^ n :=
    pow_pos hπ_abs_pos n
  rcases Filter.eventually_atTop.1
      ((Metric.tendsto_nhds.mp ha) (v ((π : V) : K) ^ n) hπpow_pos) with
    ⟨N₀, hN₀⟩
  let N : ℕ := max n N₀
  have hnN : n ≤ N := le_max_left n N₀
  have hN₀N : N₀ ≤ N := le_max_right n N₀
  have hsub_le :
      v (((f n : V) : K) - ((f N : V) : K)) ≤
        v ((π : V) : K) ^ n :=
    abs_sub_le_of_principal_smodEq
      v hnonarch (π := π) hπne (hf hnN)
  have hN_lim :
      v (((f N : V) : K) - aK) ≤ v ((π : V) : K) ^ n := by
    have hdist := hN₀ N hN₀N
    exact le_of_lt (by
      simpa [aK, u, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs] using hdist)
  have hdiff_le :
      v (((f n : V) : K) - (L : K)) ≤ v ((π : V) : K) ^ n := by
    calc
      v (((f n : V) : K) - (L : K)) =
          v ((((f n : V) : K) - ((f N : V) : K)) +
              (((f N : V) : K) - (L : K))) := by
        ring_nf
      _ ≤ max
          (v (((f n : V) : K) - ((f N : V) : K)))
          (v (((f N : V) : K) - (L : K))) :=
        LubinTate.Valuations.strong_triangle_of_nonarchimedean
          v hnonarch
          (((f n : V) : K) - ((f N : V) : K))
          (((f N : V) : K) - (L : K))
      _ ≤ v ((π : V) : K) ^ n := max_le hsub_le hN_lim
  exact
    (principal_smodEq_iff_abs_sub_le
      v hnonarch (π := π) (x := f n) (y := L) hπne).2
      (by simpa [L] using hdiff_le)

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort077

section Src_DotTwoTateCyclotomicRatioDraft

open Stacks.TorsionCount

namespace DotTwoMerel
noncomputable section

def galCyclotomic (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    (l : ℕ) [Fact l.Prime] : (Ω ≃ₐ[K] Ω) →* ℤ_[l]ˣ :=
  (cyclotomicCharacter Ω l).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω)

theorem cyclotomicMod_eq_one_of_fixes_primitive_root
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (l : ℕ) [Fact l.Prime] [∀ j : ℕ, HasEnoughRootsOfUnity Ω (l ^ j)] (n : ℕ)
    (σ : Ω ≃ₐ[K] Ω) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (l ^ n)) (h : σ ζ = ζ) :
    padicUnitReduce l n (galCyclotomic K Ω l σ) = 1 := by
  letI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  let ρ : Ω ≃+* Ω := MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω σ
  have hL : ζ ^ ((padicUnitReduce l n (galCyclotomic K Ω l σ) : (ZMod (l ^ n))ˣ) :
      ZMod (l ^ n)).val = ζ :=
    (cyclotomicCharacter.spec l ρ ζ hζ.pow_eq_one).symm.trans h
  have hR : ζ ^ (1 : ZMod (l ^ n)).val = ζ := by
    simpa using (cyclotomicCharacter.spec l (1 : Ω ≃+* Ω) ζ hζ.pow_eq_one).symm
  apply Units.ext
  apply ZMod.val_injective
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (hL.trans hR.symm)

variable {K Ω M : Type*} [Field K] [Field Ω] [Algebra K Ω]
variable [AddCommGroup M] [DistribMulAction (Ω ≃ₐ[K] Ω) M]
variable {l r : ℕ} [Fact l.Prime]

def tateCyclotomicRatio (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M)) (d : ℕ) :
    (Ω ≃ₐ[K] Ω) →* ℤ_[l]ˣ :=
  tateDetBasis b / (galCyclotomic K Ω l) ^ d

def tateCyclotomicRatioMod (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M)) (d n : ℕ) :
    (Ω ≃ₐ[K] Ω) →* (ZMod (l ^ n))ˣ :=
  (padicUnitReduce l n).comp (tateCyclotomicRatio (K := K) (Ω := Ω) b d)

theorem tateCyclotomicRatioMod_apply (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M))
    (d n : ℕ) (σ : Ω ≃ₐ[K] Ω) :
    tateCyclotomicRatioMod b d n σ =
      tateDetMod b n σ / (padicUnitReduce l n (galCyclotomic K Ω l σ)) ^ d := by
  change padicUnitReduce l n (tateDetBasis b σ / galCyclotomic K Ω l σ ^ d) = _
  rw [map_div, map_pow]
  rfl

theorem exists_tateCyclotomicRatioMod_descend [Normal K Ω]
    [∀ j : ℕ, HasEnoughRootsOfUnity Ω (l ^ j)]
    (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M))
    (hcard : ∀ j : ℕ, Nat.card (tors M (l ^ j)) = (l ^ j) ^ r) (d n : ℕ)
    (E : IntermediateField K Ω) [Normal K E]
    (hT : ∀ σ ∈ E.fixingSubgroup, ∀ x : tors M (l ^ n), σ • (x : M) = (x : M))
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ (l ^ n)) (hζE : ζ ∈ E) :
    ∃ δ : (E ≃ₐ[K] E) →* (ZMod (l ^ n))ˣ,
      δ.comp (AlgEquiv.restrictNormalHom E : (Ω ≃ₐ[K] Ω) →* (E ≃ₐ[K] E)) = tateCyclotomicRatioMod (K := K) (Ω := Ω) b d n := by
  let R := tateCyclotomicRatioMod (K := K) (Ω := Ω) b d n
  let f : (Ω ≃ₐ[K] Ω) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  have hf : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective Ω
  have hk : f.ker ≤ R.ker := by
    intro σ hσ
    have hfix : σ ∈ E.fixingSubgroup := by
      have hh : σ ∈ (AlgEquiv.restrictNormalHom E).ker := hσ
      rwa [E.restrictNormalHom_ker] at hh
    have hζfix : σ ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff E σ).mp hfix ζ hζE
    apply MonoidHom.mem_ker.mpr
    change tateCyclotomicRatioMod b d n σ = 1
    rw [tateCyclotomicRatioMod_apply, tateDetMod_eq_one_of_fixes_tors b hcard n σ (hT σ hfix),
      cyclotomicMod_eq_one_of_fixes_primitive_root l n σ hζ hζfix, one_pow, div_one]
  refine ⟨(f.liftOfSurjective hf) ⟨R, hk⟩, ?_⟩
  exact f.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hf) ⟨R, hk⟩

theorem tateDetBasis_eq_cyclotomic_of_forall_ratioMod_eq_one
    (b : Module.Basis (Fin r) ℤ_[l] (TateModule l M)) (d : ℕ)
    (h : ∀ n : ℕ, tateCyclotomicRatioMod (K := K) (Ω := Ω) b d n = 1) :
    tateDetBasis (G := Ω ≃ₐ[K] Ω) b = (galCyclotomic K Ω l) ^ d := by
  have hR : tateCyclotomicRatio (K := K) (Ω := Ω) b d = 1 := by
    apply MonoidHom.ext
    intro σ
    apply Units.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have hh := DFunLike.congr_fun (h n) σ
    change padicUnitReduce l n (tateCyclotomicRatio b d σ) = 1 at hh
    have hv := congrArg (fun x : (ZMod (l ^ n))ˣ => (x : ZMod (l ^ n))) hh
    simpa [padicUnitReduce] using hv
  exact div_eq_one.mp hR

end
end DotTwoMerel

end Src_DotTwoTateCyclotomicRatioDraft
