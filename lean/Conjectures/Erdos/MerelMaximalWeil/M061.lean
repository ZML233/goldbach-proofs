import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M036
import Conjectures.Erdos.MerelMaximalWeil.M053
import Conjectures.Erdos.MerelMaximalWeil.M055

section Src_DotTwoNeronPort149

section

namespace SchemeTheory
namespace Smoothness
namespace LocalRelativeDimension
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
private theorem exists_relativeDimension
    {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} (h : φ.IsStandardSmooth) :
    ∃ n : ℕ, φ.IsStandardSmoothOfRelativeDimension n := by
  let : Algebra R S := φ.toAlgebra
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h.out
  exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩

end LocalRelativeDimension
end Smoothness
end SchemeTheory

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits NeronModelInfra
open SchemeTheory.Smoothness.LocalRelativeDimension

theorem Smooth.exists_mem_and_smoothOfRelativeDimension_opensInclusion_comp
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (V : X.Opens) (d : ℕ), x ∈ V ∧ SmoothOfRelativeDimension d (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hx, e, hstd⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨d, hd⟩ := exists_relativeDimension hstd
  refine ⟨V, d, hx, ?_⟩
  have hres : SmoothOfRelativeDimension d (f.resLE U V e) := by
    have : IsAffine V := hV
    have : IsAffine U := hU
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension d)]
    have := (RingHom.toMorphismProperty_respectsIso_iff.mp
      (RingHom.locally_respectsIso
        (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))))
    refine ((MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)))
      (arrowResLEAppIso f U V e)).mpr ?_)
    exact RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)) _ hd
  rw [← Scheme.Hom.resLE_comp_ι f e]
  have : SmoothOfRelativeDimension (d + 0) (f.resLE U V e ≫ U.ι) := inferInstance
  simpa only [Nat.add_zero] using this

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace Smoothness
namespace RelativeDimensionDescent

universe u

open TensorProduct

namespace RelDimDescent

theorem rank_baseChange_eq {A : Type u} (B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Nontrivial B] (N : Type u) [AddCommGroup N] [Module A N] [Module.Free A N] :
    Module.rank B (B ⊗[A] N) = Module.rank A N := by
  have : Nontrivial A := (algebraMap A B).domain_nontrivial
  simpa only [Cardinal.lift_id] using (Module.rank_baseChange (R := B) (S := A) (M' := N))

theorem rank_eq_of_equiv {A : Type u} [CommRing A] {M N : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) : Module.rank A M = Module.rank A N :=
  e.rank_eq

section Key

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

noncomputable def omegaLocEquiv (T' : Type u) [CommRing T']
    [Algebra T T'] [Algebra R T'] [IsScalarTower R T T']
    (M : Submonoid T) [IsLocalization M T'] :
    Ω[T'⁄R] ≃ₗ[T'] T' ⊗[T] Ω[T⁄R] :=
  have : Algebra.FormallyEtale T T' := Algebra.FormallyEtale.of_isLocalization M
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R T T').symm

end Key

theorem isStandardSmoothOfRelativeDimension_of_faithfullyFlat
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Module.FaithfullyFlat R S] (n : ℕ)
    (hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap S (S ⊗[R] T)))
    (Tt : Type u) [CommRing Tt] [Algebra T Tt] [Algebra R Tt] [IsScalarTower R T Tt] (t : T)
    [IsLocalization.Away t Tt] [Nontrivial Tt] [Algebra.IsStandardSmooth R Tt] :
    Algebra.IsStandardSmoothOfRelativeDimension n R Tt := by
  classical
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
  let : Algebra T (S ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  have : Nontrivial (S ⊗[R] Tt) := by
    rw [Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right]; infer_instance
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (S ⊗[R] Tt)
  let φ : S ⊗[R] T →ₐ[S] S ⊗[R] Tt :=
    Algebra.TensorProduct.map (AlgHom.id S S) (IsScalarTower.toAlgHom R T Tt)
  let 𝔮 : Ideal (S ⊗[R] T) := 𝔪.comap φ
  have h𝔮 : 𝔮.IsPrime := Ideal.comap_isPrime φ 𝔪
  have ha : ((1 : S) ⊗ₜ[R] t : S ⊗[R] T) ∉ 𝔮 := by
    intro h
    have hu : IsUnit (φ ((1 : S) ⊗ₜ[R] t)) := by
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom']
      exact ((IsLocalization.Away.algebraMap_isUnit t).map
        (Algebra.TensorProduct.includeRight : Tt →ₐ[R] S ⊗[R] Tt))
    exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  obtain ⟨sA, hsA, hP⟩ := hloc
  obtain ⟨u, hu, hu𝔮⟩ : ∃ u ∈ sA, u ∉ 𝔮 := by
    by_contra hcon
    push Not at hcon
    have : Ideal.span sA ≤ 𝔮 := Ideal.span_le.mpr hcon
    rw [hsA, top_le_iff] at this
    exact h𝔮.ne_top this
  let Au := Localization.Away u
  let C := Localization.AtPrime 𝔮
  have hAu : Algebra.IsStandardSmoothOfRelativeDimension n S Au := by
    have := hP u hu
    rwa [← IsScalarTower.algebraMap_eq (R := S) (S := S ⊗[R] T) (A := Au),
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at this
  have : Algebra.IsStandardSmooth S Au := hAu.isStandardSmooth
  have hCt : IsUnit (algebraMap T C t) := by
    rw [IsScalarTower.algebraMap_apply T (S ⊗[R] T) C]
    exact IsLocalization.map_units C (⟨(1 : S) ⊗ₜ[R] t, ha⟩ : 𝔮.primeCompl)
  have hCu : IsUnit (algebraMap (S ⊗[R] T) C u) :=
    IsLocalization.map_units C (⟨u, hu𝔮⟩ : 𝔮.primeCompl)
  let algTtC : Algebra Tt C := (IsLocalization.Away.lift t hCt).toAlgebra
  have : IsScalarTower T Tt C := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq t hCt x).symm
  let algAuC : Algebra Au C := (IsLocalization.Away.lift u hCu).toAlgebra
  have : IsScalarTower (S ⊗[R] T) Au C := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq u hCu x).symm
  have : IsScalarTower T Au C := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply T (S ⊗[R] T) Au,
      IsScalarTower.algebraMap_apply T (S ⊗[R] T) C,
      ← IsScalarTower.algebraMap_apply (S ⊗[R] T) Au C]
  have : Nontrivial Au := (algebraMap Au C).domain_nontrivial
  have eT : Ω[Tt⁄R] ≃ₗ[Tt] Tt ⊗[T] Ω[T⁄R] := omegaLocEquiv (R := R) Tt (Submonoid.powers t)
  have eA : Ω[(S ⊗[R] T)⁄S] ≃ₗ[S ⊗[R] T] (S ⊗[R] T) ⊗[T] Ω[T⁄R] :=
    (KaehlerDifferential.tensorKaehlerEquiv R S T (S ⊗[R] T)).symm
  have : Algebra.FormallyEtale (S ⊗[R] T) Au :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers u)
  have eAu : Ω[Au⁄S] ≃ₗ[Au] Au ⊗[T] Ω[T⁄R] :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale S (S ⊗[R] T) Au).symm
      ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Au Au) eA
      ≪≫ₗ TensorProduct.AlgebraTensorModule.cancelBaseChange T (S ⊗[R] T) Au Au Ω[T⁄R]
  have e1 : C ⊗[T] Ω[T⁄R] ≃ₗ[C] C ⊗[Tt] Ω[Tt⁄R] :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange T Tt C C Ω[T⁄R]).symm
      ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C C) eT.symm
  have e2 : C ⊗[T] Ω[T⁄R] ≃ₗ[C] C ⊗[Au] Ω[Au⁄S] :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange T Au C C Ω[T⁄R]).symm
      ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C C) eAu.symm
  have h1 : Module.rank C (C ⊗[Tt] Ω[Tt⁄R]) = Module.rank Tt Ω[Tt⁄R] := rank_baseChange_eq C Ω[Tt⁄R]
  have h2 : Module.rank C (C ⊗[Au] Ω[Au⁄S]) = Module.rank Au Ω[Au⁄S] := rank_baseChange_eq C Ω[Au⁄S]
  have h3 : Module.rank Au Ω[Au⁄S] = n :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n
  rw [← h1, ← e1.rank_eq, e2.rank_eq, h2, h3]

theorem nontrivial_localization_away {T : Type u} [CommRing T] {t : T} (ht : ¬ IsNilpotent t) :
    Nontrivial (Localization.Away t) := by
  by_contra h
  have hs : Subsingleton (Localization.Away t) := not_nontrivial_iff_subsingleton.mp h
  have h01 : algebraMap T (Localization.Away t) 1 = algebraMap T (Localization.Away t) 0 :=
    hs.elim _ _
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers t) _).mp h01
  obtain ⟨m, hm⟩ := c.2
  apply ht
  refine ⟨m, ?_⟩
  have hm' : t ^ m = (c : T) := hm
  rw [hm']
  simpa only [mul_one, mul_zero] using hc

theorem span_not_isNilpotent_eq_top {T : Type u} [CommRing T] {s : Set T} (hs : Ideal.span s = ⊤) :
    Ideal.span {t ∈ s | ¬ IsNilpotent t} = ⊤ := by
  rw [← Ideal.radical_eq_top, eq_top_iff, ← hs]
  refine Ideal.span_le.mpr fun t ht => ?_
  by_cases hn : IsNilpotent t
  · obtain ⟨m, hm⟩ := hn
    exact ⟨m, by rw [hm]; exact Ideal.zero_mem _⟩
  · exact Ideal.le_radical (Ideal.subset_span ⟨ht, hn⟩)

theorem codescendsAlong (n : ℕ) :
    RingHom.CodescendsAlong (fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) =>
        RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) f)
      (fun {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) => RingHom.FaithfullyFlat f) := by
  refine RingHom.CodescendsAlong.mk _
    (RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso) ?_
  intro R S T _ _ _ _ _ h h'
  have : Module.FaithfullyFlat R S := (RingHom.faithfullyFlat_algebraMap_iff).mp h
  have hsm : Algebra.Smooth R T := by
    have hST : (algebraMap S (S ⊗[R] T)).Smooth := by
      rw [RingHom.smooth_iff_locally_isStandardSmooth]
      exact RingHom.locally_of_locally
        (fun {R' S' : Type u} [CommRing R'] [CommRing S'] (f : R' →+* S')
          (hf : RingHom.IsStandardSmoothOfRelativeDimension n f) =>
          RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth n f hf) h'
    rw [RingHom.smooth_algebraMap] at hST
    exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat S
  have hls : RingHom.Locally RingHom.IsStandardSmooth (algebraMap R T) := by
    rw [← RingHom.smooth_iff_locally_isStandardSmooth, RingHom.smooth_algebraMap]; exact hsm
  obtain ⟨s, hs, hstd⟩ := hls
  refine ⟨{t ∈ s | ¬ IsNilpotent t}, span_not_isNilpotent_eq_top hs, ?_⟩
  intro t ht
  have : Nontrivial (Localization.Away t) := nontrivial_localization_away ht.2
  have h1 := hstd t ht.1
  rw [← IsScalarTower.algebraMap_eq (R := R) (S := T) (A := Localization.Away t)] at h1 ⊢
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have : Algebra.IsStandardSmooth R (Localization.Away t) :=
    (RingHom.isStandardSmooth_algebraMap).mp h1
  exact isStandardSmoothOfRelativeDimension_of_faithfullyFlat n h' (Localization.Away t) t

end RelDimDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end RelativeDimensionDescent
end Smoothness
end SchemeTheory

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits NeronModelInfra
open SchemeTheory.Smoothness.RelativeDimensionDescent

theorem SmoothOfRelativeDimension.of_isPullback_of_flat_of_surjective (n : ℕ)
    {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (H : IsPullback fst snd f g) [Flat f] [Surjective f] [QuasiCompact f]
    [SmoothOfRelativeDimension n fst] : SmoothOfRelativeDimension n g := by
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension n) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  have : MorphismProperty.DescendsAlong (@SmoothOfRelativeDimension n)
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    HasRingHomProperty.descendsAlong_flat (RelDimDescent.codescendsAlong n)
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @SmoothOfRelativeDimension n)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) H ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ ‹_›

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace Smoothness
namespace RelativeDimensionComposition

universe u

open TensorProduct

namespace RelDimSub

open SchemeTheory.Smoothness.RelativeDimensionDescent.RelDimDescent
  (rank_baseChange_eq omegaLocEquiv)

theorem exists_kaehler_equiv_prod (R S C : Type u)
    [CommRing R] [CommRing S] [CommRing C] [Algebra R S]
    [Algebra S C] [Algebra R C] [IsScalarTower R S C] [Algebra.FormallySmooth S C]
    [Module.Projective C Ω[C⁄S]] :
    Nonempty (Ω[C⁄R] ≃ₗ[C] (C ⊗[S] Ω[S⁄R]) × Ω[C⁄S]) := by
  have hex : Function.Exact (KaehlerDifferential.mapBaseChange R S C)
      (KaehlerDifferential.map R S C C) :=
    KaehlerDifferential.exact_mapBaseChange_map R S C
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R S C) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R S C x).mp hx
    have : Subsingleton (Algebra.H1Cotangent S C) := Algebra.FormallySmooth.subsingleton_h1Cotangent
    rw [Subsingleton.elim y 0, map_zero]
  have hsurj : Function.Surjective (KaehlerDifferential.map R S C C) :=
    KaehlerDifferential.map_surjective R S C
  obtain ⟨l, hl⟩ :=
    Module.projective_lifting_property (KaehlerDifferential.map R S C C) LinearMap.id hsurj
  exact ⟨(hex.splitSurjectiveEquiv hinj ⟨l, hl⟩).1⟩

theorem rank_kaehler_eq_sub {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra.IsStandardSmooth R S] [Nontrivial T]
    (a b : ℕ)
    (hb : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension b) (algebraMap S T))
    (ha : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension a) (algebraMap R T)) :
    Module.rank S Ω[S⁄R] = ((a - b : ℕ) : Cardinal) ∧ b ≤ a := by
  classical
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal T
  obtain ⟨sb, hsb, hPb⟩ := hb
  obtain ⟨sa, hsa, hPa⟩ := ha
  obtain ⟨t, ht, ht𝔪⟩ : ∃ t ∈ sb, t ∉ 𝔪 := by
    by_contra hcon; push Not at hcon
    exact h𝔪.ne_top (top_le_iff.mp (hsb ▸ Ideal.span_le.mpr hcon))
  obtain ⟨t', ht', ht'𝔪⟩ : ∃ t' ∈ sa, t' ∉ 𝔪 := by
    by_contra hcon; push Not at hcon
    exact h𝔪.ne_top (top_le_iff.mp (hsa ▸ Ideal.span_le.mpr hcon))
  let Tb := Localization.Away t
  let Ta := Localization.Away t'
  let C := Localization.AtPrime 𝔪
  have hTb : Algebra.IsStandardSmoothOfRelativeDimension b S Tb := by
    have := hPb t ht
    rwa [← IsScalarTower.algebraMap_eq (R := S) (S := T) (A := Tb),
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at this
  have hTa : Algebra.IsStandardSmoothOfRelativeDimension a R Ta := by
    have := hPa t' ht'
    rwa [← IsScalarTower.algebraMap_eq (R := R) (S := T) (A := Ta),
      RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at this
  have : Algebra.IsStandardSmooth S Tb := hTb.isStandardSmooth
  have : Algebra.IsStandardSmooth R Ta := hTa.isStandardSmooth
  have hCt : IsUnit (algebraMap T C t) := IsLocalization.map_units C (⟨t, ht𝔪⟩ : 𝔪.primeCompl)
  have hCt' : IsUnit (algebraMap T C t') := IsLocalization.map_units C (⟨t', ht'𝔪⟩ : 𝔪.primeCompl)
  let : Algebra Tb C := (IsLocalization.Away.lift t hCt).toAlgebra
  have : IsScalarTower T Tb C := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq t hCt x).symm
  let : Algebra Ta C := (IsLocalization.Away.lift t' hCt').toAlgebra
  have : IsScalarTower T Ta C := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq t' hCt' x).symm
  have : Nontrivial Tb := (algebraMap Tb C).domain_nontrivial
  have : Nontrivial Ta := (algebraMap Ta C).domain_nontrivial
  have hTS : Algebra.Smooth S T := by
    rw [← RingHom.smooth_algebraMap, RingHom.smooth_iff_locally_isStandardSmooth]
    exact RingHom.locally_of_locally
      (fun {R' S' : Type u} [CommRing R'] [CommRing S'] (f : R' →+* S')
        (hf : RingHom.IsStandardSmoothOfRelativeDimension b f) =>
        RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth b f hf) ⟨sb, hsb, hPb⟩
  have : Algebra.FormallySmooth S T := hTS.formallySmooth
  have : Algebra.FormallySmooth T C := Algebra.FormallySmooth.of_isLocalization 𝔪.primeCompl
  have : Algebra.FormallySmooth S C := Algebra.FormallySmooth.comp S T C
  have eb : Ω[C⁄S] ≃ₗ[C] C ⊗[Tb] Ω[Tb⁄S] :=
    omegaLocEquiv (R := S) C 𝔪.primeCompl
      ≪≫ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange T Tb C C Ω[T⁄S]).symm
      ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C C)
            (omegaLocEquiv (R := S) Tb (Submonoid.powers t)).symm
  have ea : Ω[C⁄R] ≃ₗ[C] C ⊗[Ta] Ω[Ta⁄R] :=
    omegaLocEquiv (R := R) C 𝔪.primeCompl
      ≪≫ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange T Ta C C Ω[T⁄R]).symm
      ≪≫ₗ TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C C)
            (omegaLocEquiv (R := R) Ta (Submonoid.powers t')).symm
  have : Module.Free C Ω[C⁄S] := Module.Free.of_equiv eb.symm
  have : Module.Projective C Ω[C⁄S] := Module.Projective.of_free
  obtain ⟨e⟩ := exists_kaehler_equiv_prod R S C
  have hrb : Module.rank C Ω[C⁄S] = b := by
    rw [eb.rank_eq, rank_baseChange_eq C Ω[Tb⁄S]]
    exact Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential b
  have hra : Module.rank C Ω[C⁄R] = a := by
    rw [ea.rank_eq, rank_baseChange_eq C Ω[Ta⁄R]]
    exact Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential a
  have hsum : (a : Cardinal) = Module.rank S Ω[S⁄R] + b := by
    rw [← hra, e.rank_eq, rank_prod', rank_baseChange_eq C Ω[S⁄R], hrb]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, Module.rank S Ω[S⁄R] = r := by
    refine Cardinal.lt_aleph0.mp ?_
    calc Module.rank S Ω[S⁄R] ≤ Module.rank S Ω[S⁄R] + b := self_le_add_right _ _
      _ = a := hsum.symm
      _ < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0 (n := a)
  rw [hr] at hsum ⊢
  norm_cast at hsum
  refine ⟨?_, by omega⟩
  congr 1
  omega

end RelDimSub

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end RelativeDimensionComposition
end Smoothness
end SchemeTheory

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits NeronModelInfra
open SchemeTheory.Smoothness.RelativeDimensionComposition

theorem SmoothOfRelativeDimension.of_comp_of_smoothOfRelativeDimension_of_surjective
    {X Y Z : Scheme.{u}} [Nonempty X] (f : X ⟶ Y) (g : Y ⟶ Z) (a b : ℕ)
    [SmoothOfRelativeDimension a (f ≫ g)] [SmoothOfRelativeDimension b f]
    [Surjective f] [Smooth g] :
    SmoothOfRelativeDimension (a - b) g ∧ b ≤ a := by
  have key : ∀ (y : Y) (U : Z.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
      (hy : y ∈ V) (e : V ≤ g ⁻¹ᵁ U), (g.appLE U V e).hom.IsStandardSmooth →
      (g.appLE U V e).hom.IsStandardSmoothOfRelativeDimension (a - b) ∧ b ≤ a := by
    intro y U hU V hV hy e hstd
    obtain ⟨x, hx⟩ := f.surjective y
    obtain ⟨W, hW, hxW, hWV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ f ⁻¹ᵁ V by change f x ∈ V; rwa [hx])
    have hb : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension b)
        (f.appLE V W hWV).hom :=
      HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension b) f inferInstance
        ⟨V, hV⟩ ⟨W, hW⟩ hWV
    have ha : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension a)
        ((f.appLE V W hWV).hom.comp (g.appLE U V e).hom) := by
      rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
      exact HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension a) (f ≫ g)
        inferInstance ⟨U, hU⟩ ⟨W, hW⟩ _
    have : Nontrivial Γ(X, W) := (X.presheaf.germ W x hxW).hom.domain_nontrivial
    have : Nontrivial Γ(Y, V) := (Y.presheaf.germ V y hy).hom.domain_nontrivial
    let algRS : Algebra Γ(Z, U) Γ(Y, V) := (g.appLE U V e).hom.toAlgebra
    let algST : Algebra Γ(Y, V) Γ(X, W) := (f.appLE V W hWV).hom.toAlgebra
    let algRT : Algebra Γ(Z, U) Γ(X, W) :=
      ((f.appLE V W hWV).hom.comp (g.appLE U V e).hom).toAlgebra
    have : IsScalarTower Γ(Z, U) Γ(Y, V) Γ(X, W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.IsStandardSmooth Γ(Z, U) Γ(Y, V) := hstd
    obtain ⟨hr, hle⟩ := RelDimSub.rank_kaehler_eq_sub
      (R := Γ(Z, U)) (S := Γ(Y, V)) (T := Γ(X, W)) a b hb ha
    exact ⟨(Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth
      (a - b)).mpr hr, hle⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨⟨fun y => ?_⟩, ?_⟩
  · obtain ⟨U, hU, V, hV, hy, e, hstd⟩ := Smooth.exists_isStandardSmooth g y
    exact ⟨U, hU, V, hV, hy, e, (key y U hU V hV hy e hstd).1⟩
  · obtain ⟨U, hU, V, hV, hy, e, hstd⟩ := Smooth.exists_isStandardSmooth g (f.base x₀)
    exact (key _ U hU V hV hy e hstd).2

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace Smoothness
namespace GenericRelativeDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace GenericSpread

open RingHom in
theorem appLE_basicOpen_of_appLE
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hPa : StableUnderCompositionWithLocalizationAwayTarget P) (hPl : LocalizationAwayPreserves P)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U.1)
    (h : P (f.appLE U V e).hom) (r : Γ(Y, U)) (s : Γ(X, V))
    (e' : X.basicOpen s ≤ f ⁻¹ᵁ Y.basicOpen r) :
    P (f.appLE (Y.basicOpen r) (X.basicOpen s) e').hom := by
  have hle : X.basicOpen s ≤ X.basicOpen (f.appLE U V e r) := by
    rw [Scheme.basicOpen_appLE]
    exact le_inf (X.basicOpen_le s) e'
  have ha : IsAffineOpen (X.basicOpen (f.appLE U V e r)) := V.2.basicOpen _
  set s' := X.presheaf.map (homOfLE (X.basicOpen_le (f.appLE U V e r))).op s with hs'
  have hBss' : X.basicOpen s = X.basicOpen s' := by
    rw [hs', Scheme.basicOpen_res]
    exact (inf_eq_right.mpr hle).symm
  have : IsLocalization.Away (f.appLE U V e r)
      Γ(X, X.basicOpen (f.appLE U V e r)) := V.2.isLocalization_basicOpen _
  have : IsLocalization.Away r Γ(Y, Y.basicOpen r) := U.2.isLocalization_basicOpen r
  have : IsLocalization.Away s' Γ(X, X.basicOpen s') := ha.isLocalization_basicOpen s'
  have heq : f.appLE (Y.basicOpen r) (X.basicOpen s') (hBss' ▸ e') =
      f.appLE (Y.basicOpen r) (X.basicOpen (f.appLE U V e r))
        (by rw [Scheme.basicOpen_appLE]; exact inf_le_right) ≫
        CommRingCat.ofHom (algebraMap _ _) := by
    change _ = _ ≫ X.presheaf.map (homOfLE (X.basicOpen_le s')).op
    exact (f.appLE_map _ _).symm
  rw [f.appLE_congr _ rfl hBss' (fun f => P f.hom), heq]
  apply hPa _ s' _
  rw [U.2.appLE_eq_away_map f V.2]
  exact hPl _ _ _ _ h

theorem bot_mem_of_isOpen {R : Type u} [CommRing R] [IsDomain R] {O : Set (PrimeSpectrum R)}
    (hO : IsOpen O) {p : PrimeSpectrum R} (hp : p ∈ O) :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ O := by
  by_contra hc
  have hcl : p ∈ closure ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum R)) :=
    (PrimeSpectrum.le_iff_mem_closure ⟨⊥, Ideal.isPrime_bot⟩ p).mp bot_le
  exact (closure_minimal (Set.singleton_subset_iff.mpr hc) hO.isClosed_compl) hcl hp

end GenericSpread

open GenericSpread

end GenericRelativeDimension
end Smoothness
end SchemeTheory

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits NeronModelInfra
open SchemeTheory.Smoothness.GenericRelativeDimension
open SchemeTheory.Smoothness.GenericRelativeDimension.GenericSpread

theorem smoothOfRelativeDimension_of_smooth_of_genericFibre
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] (d : ℕ)
    [SmoothOfRelativeDimension d (pullback.snd f (specGenericFibreInclusion R K))] :
    SmoothOfRelativeDimension d f := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : IsLocalization.Away ϖ K :=
    SchemeTheory.isLocalizationAway_fractionField_of_isDiscreteValuationRing
      R K ϖ hϖ.ne_zero hϖ.not_isUnit
  have : IsOpenImmersion (specGenericFibreInclusion R K) := by
    rw [specGenericFibreInclusion_eq]; exact IsOpenImmersion.of_isLocalization ϖ
  have hι : SmoothOfRelativeDimension 0 (specGenericFibreInclusion R K) := by
    rw [specGenericFibreInclusion_eq,
      HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 0)]
    apply RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 0))
    change (algebraMap R K).IsStandardSmoothOfRelativeDimension 0
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact Algebra.IsStandardSmoothOfRelativeDimension.localization_away ϖ
  have ho : SmoothOfRelativeDimension d (pullback.fst f (specGenericFibreInclusion R K) ≫ f) := by
    rw [pullback.condition]
    exact (inferInstance : SmoothOfRelativeDimension (d + 0)
      (pullback.snd f (specGenericFibreInclusion R K) ≫ specGenericFibreInclusion R K))
  have hopen : IsOpenMap f.base := f.isOpenMap
  have hPa := fun n =>
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
      (n := n)).2
  have hPl := fun n =>
    (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves (n := n)).away
  refine ⟨fun x => ?_⟩
  obtain ⟨U₂, hU₂, V₂, hV₂, hxV₂, e₂, h₂⟩ := Smooth.exists_isStandardSmooth f x
  obtain ⟨m, hm⟩ :=
    SchemeTheory.Smoothness.LocalRelativeDimension.exists_relativeDimension h₂
  have hη := bot_mem_of_isOpen (hopen _ V₂.isOpen) ⟨x, hxV₂, rfl⟩
  obtain ⟨y, hyV₂, hy⟩ := hη
  have hιpt : f.base y = (specGenericFibreInclusion R K).base ⟨⊥, Ideal.isPrime_bot⟩ := by
    rw [hy]
    apply PrimeSpectrum.ext
    simp only [specGenericFibreInclusion_eq]
    exact (Ideal.comap_bot_of_injective (algebraMap R K) (IsFractionRing.injective R K)).symm
  obtain ⟨y', hy'1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := specGenericFibreInclusion R K) y ⟨⊥, Ideal.isPrime_bot⟩ hιpt
  obtain ⟨U₃, hU₃, V₃, hV₃, hy'V₃, e₃, h₃⟩ :=
    ho.exists_isStandardSmoothOfRelativeDimension y'
  set o := pullback.fst f (specGenericFibreInclusion R K) with hodef
  have : IsOpenImmersion o := by rw [hodef]; infer_instance
  have hW : IsAffineOpen (o ''ᵁ V₃) := hV₃.image_of_isOpenImmersion o
  have hyW : y ∈ o ''ᵁ V₃ := ⟨y', hy'V₃, hy'1⟩
  have eW : o ''ᵁ V₃ ≤ f ⁻¹ᵁ U₃ := by
    rintro _ ⟨v, hv, rfl⟩
    exact e₃ hv
  have h₃' : (f.appLE U₃ (o ''ᵁ V₃) eW).hom.IsStandardSmoothOfRelativeDimension d := by
    have hiso := RingHom.toMorphismProperty_respectsIso_iff.mp
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))
    have key : RingHom.toMorphismProperty (fun g => g.IsStandardSmoothOfRelativeDimension d)
        (f.appLE U₃ (o ''ᵁ V₃) eW ≫ (o.appIso V₃).hom) := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
      exact h₃
    exact (MorphismProperty.cancel_right_of_respectsIso
      (RingHom.toMorphismProperty (fun g => g.IsStandardSmoothOfRelativeDimension d))
      (f.appLE U₃ (o ''ᵁ V₃) eW) (o.appIso V₃).hom).mp key
  obtain ⟨r, s, hys, ers, hd⟩ := exists_basicOpen_le_appLE_of_appLE_of_isAffine (hPa d) (hPl d) y
    ⟨U₂, hU₂⟩ ⟨U₃, hU₃⟩ ⟨V₂, hV₂⟩ ⟨o ''ᵁ V₃, hW⟩ hyV₂ hyW eW h₃' (e₂ hyV₂)
  have hm' : RingHom.IsStandardSmoothOfRelativeDimension m
      (f.appLE (Scheme.basicOpen _ r) (Y.basicOpen s) ers).hom :=
    appLE_basicOpen_of_appLE (hPa m) (hPl m) f ⟨U₂, hU₂⟩ ⟨V₂, hV₂⟩ e₂ hm r s ers
  have : Nontrivial Γ(Y, Y.basicOpen s) :=
    (Y.presheaf.germ (Y.basicOpen s) y hys).hom.domain_nontrivial
  have hmd : m = d := by
    let alg : Algebra Γ(Spec (CommRingCat.of R), Scheme.basicOpen _ r)
        Γ(Y, Y.basicOpen s) :=
      (f.appLE (Scheme.basicOpen _ r) (Y.basicOpen s) ers).hom.toAlgebra
    have h1 := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      _ _ _ _ alg _ m hm'
    have h2 := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
      _ _ _ _ alg _ d hd
    exact_mod_cast h1.symm.trans h2
  exact ⟨U₂, hU₂, V₂, hV₂, hxV₂, e₂, hmd ▸ hm⟩

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace Smoothness
namespace SmoothDescent

universe u

open TensorProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end SmoothDescent
end Smoothness
end SchemeTheory

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits NeronModelInfra
open SchemeTheory.Smoothness.SmoothDescent

theorem Smooth.of_comp_of_smooth_of_surjective_of_locallyOfFinitePresentation
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth f] [Surjective f] [QuasiCompact f]
    [Smooth (f ≫ g)] [LocallyOfFinitePresentation g] : Smooth g := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (f x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyU (U.2.preimage g.continuous)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V from hyV)
      (V.2.preimage f.continuous)
  have hWU : W ≤ (f ≫ g) ⁻¹ᵁ U := fun w hw => hVU (hWV hw)
  have hfp := g.finitePresentation_appLE hU hV hVU
  have hsm := f.smooth_appLE hV hW hWV
  let algRS : Algebra Γ(Z, U) Γ(Y, V) := (g.appLE U V hVU).hom.toAlgebra
  let algST : Algebra Γ(Y, V) Γ(X, W) := (f.appLE V W hWV).hom.toAlgebra
  let algRT : Algebra Γ(Z, U) Γ(X, W) := ((f ≫ g).appLE U W hWU).hom.toAlgebra
  have : IsScalarTower Γ(Z, U) Γ(Y, V) Γ(X, W) := IsScalarTower.of_algebraMap_eq fun r => by
    simp only [RingHom.algebraMap_toAlgebra]
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE f g U V W hVU hWV]
  have : Algebra.FinitePresentation Γ(Z, U) Γ(Y, V) := hfp
  have : Algebra.Smooth Γ(Y, V) Γ(X, W) := hsm
  have hx' : Algebra.IsSmoothAt Γ(Z, U) (hW.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    have H : ((f ≫ g).stalkMap x).hom.FormallySmooth :=
      (Scheme.Hom.mem_smoothLocus (f := f ≫ g)).mp (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial)
    exact (formallySmooth_stalkMap_iff U hU W hW hWU hxW).mp H
  rw [Scheme.Hom.mem_smoothLocus, formallySmooth_stalkMap_iff U hU V hV hVU hyV]
  have hunder : (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.under Γ(Y, V) =
      (hV.primeIdealOf ⟨f x, hyV⟩).asIdeal := by
    rw [Ideal.under_def]
    exact (congrArg (fun zq => zq.1) (IsAffineOpen.comap_primeIdealOf_appLE V hV W hW hWV hxW))
  exact Algebra.IsSmoothAt.of_isSmoothAt_of_smooth Γ(Z, U) Γ(Y, V) Γ(X, W) _ hx' _ hunder

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace Smoothness
namespace SmoothComposition

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end SmoothComposition
end Smoothness
end SchemeTheory

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits NeronModelInfra
open SchemeTheory.Smoothness.SmoothComposition

theorem Smooth.of_comp_of_smooth_of_surjective
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Smooth f] [Surjective f] [QuasiCompact f]
    [Smooth (f ≫ g)] : Smooth g := by
  have : LocallyOfFinitePresentation g :=
    AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_flat_of_surjective f g
  exact AlgebraicGeometry.Smooth.of_comp_of_smooth_of_surjective_of_locallyOfFinitePresentation f g

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace Smoothness
namespace RelativeDimensionOverField

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

end RelativeDimensionOverField
end Smoothness
end SchemeTheory

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits NeronModelInfra
open SchemeTheory.Smoothness.RelativeDimensionOverField

theorem SmoothOfRelativeDimension.of_comp_of_surjective_of_field
    {k : Type u} [Field k] {G Q : Scheme.{u}} [Nonempty G]
    (fQ : Q ⟶ Spec (CommRingCat.of k)) (q : G ⟶ Q)
    (g h : ℕ) [SmoothOfRelativeDimension g (q ≫ fQ)] [SmoothOfRelativeDimension h q] [Surjective q]
    [QuasiCompact q] : SmoothOfRelativeDimension (g - h) fQ ∧ h ≤ g := by
  have : Smooth q := SmoothOfRelativeDimension.smooth h q
  have : Smooth (q ≫ fQ) := SmoothOfRelativeDimension.smooth g (q ≫ fQ)
  have : Smooth fQ := AlgebraicGeometry.Smooth.of_comp_of_smooth_of_surjective q fQ
  exact SmoothOfRelativeDimension.of_comp_of_smoothOfRelativeDimension_of_surjective q fQ g h

end AlgebraicGeometry
end

end Src_DotTwoNeronPort149

section Src_DotTwoNeronPort255

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.OrderedAffineCoverOf
namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_OrderedAffineCoverOf_ker_d_succ_le_range_d_of_isAffineOpen

open CategoryTheory
open TopologicalSpace
open Opposite

noncomputable section

namespace AlgebraicGeometry
namespace Scheme
namespace OrderedAffineCoverOf
namespace Acyclic

universe u
section ResHelpers

variable {V : Scheme.{u}}

theorem res_refl {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) :
    (V.presheaf.map (homOfLE h).op).hom x = x := by
  have : (homOfLE h : O ⟶ O) = 𝟙 O := rfl
  rw [this, op_id, V.presheaf.map_id]; rfl

theorem res_res {O₁ O₂ O₃ : V.Opens} (h12 : O₁ ≤ O₂) (h23 : O₂ ≤ O₃)
    (x : Γ(V, O₃)) :
    (V.presheaf.map (homOfLE h12).op).hom ((V.presheaf.map (homOfLE h23).op).hom x)
      = (V.presheaf.map (homOfLE (h12.trans h23)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]; rfl

theorem altC_at_eq {W : V.Opens} {K : Scheme.OrderedAffineCoverOf W}
    {n : ℕ} (z : K.cochain n) {σ τ : K.Idx n} (h : σ = τ)
    {O : V.Opens} (hσ : O ≤ K.inter σ) (hτ : O ≤ K.inter τ) :
    (V.presheaf.map (homOfLE hσ).op).hom (z σ)
      = (V.presheaf.map (homOfLE hτ).op).hom (z τ) := by
  subst h; rfl

end ResHelpers

section WholeSpace

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
variable {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W) (i₀ : K.ι) (hi₀ : K.U i₀ = W)
include hi₀

theorem altOpen_altInsert {i : ℕ} (s : K.Idx i)
    (hj : i₀ ∉ altImg K s) :
    K.inter (altInsert K s i₀ hj)
      = K.inter s := by
  refine le_antisymm ?_ (le_iInf fun k => ?_)
  · have := K.inter_le_inter_face (altInsert K s i₀ hj)
      (insPos K s i₀ hj)
    rwa [altFace_altInsert_insPos] at this
  · by_cases hk : k = insPos K s i₀ hj
    · rw [hk, altInsert_val_insPos, hi₀]
      exact K.inter_le_base s
    · have hmem : (altInsert K s i₀ hj).1 k ∈ altImg K s := by
        have h1 : (altInsert K s i₀ hj).1 k
            ∈ altImg K (altInsert K s i₀ hj) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ k)
        rw [altImg_altInsert] at h1
        refine (Finset.mem_insert.mp h1).resolve_left fun heq => hk ?_
        exact (altInsert K s i₀ hj).2.injective
          (heq.trans (altInsert_val_insPos K s i₀ hj).symm)
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem
      rw [← hp]; exact iInf_le _ p

def htpy (i : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.cochain (i + 1) →ₗ[R] K.cochain i :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections π
  LinearMap.pi fun σ =>
    if hσ : i₀ ∈ altImg K σ then 0
    else ((-1 : ℤ) ^ ((insPos K σ i₀ hσ : ℕ))) •
      ((Scheme.OrderedAffineCoverOf.res π
        (ge_of_eq (altOpen_altInsert K i₀ hi₀ σ hσ))).comp
        (LinearMap.proj (R := R) (altInsert K σ i₀ hσ)))

theorem htpy_apply (i : ℕ) (z : K.cochain (i + 1))
    (σ : K.Idx i) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    htpy π K i₀ hi₀ i z σ =
      if hσ : i₀ ∈ altImg K σ then 0
      else ((-1 : ℤ) ^ ((insPos K σ i₀ hσ : ℕ))) •
        (V.presheaf.map (homOfLE (ge_of_eq
          (altOpen_altInsert K i₀ hi₀ σ hσ))).op).hom
          (z (altInsert K σ i₀ hσ)) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  simp only [htpy, LinearMap.pi_apply]
  split_ifs with h
  · rfl
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Scheme.OrderedAffineCoverOf.res_apply]

omit hi₀ in
theorem notMem_altImg_altFace {i : ℕ} (σ : K.Idx (i + 1))
    (hσ : i₀ ∉ altImg K σ) (p : Fin (i + 2)) :
    i₀ ∉ altImg K (K.face σ p) := by
  rw [altImg_altFace]; exact fun h => hσ (Finset.mem_of_mem_erase h)

omit hi₀ in
theorem sign_rel {i : ℕ} (σ : K.Idx (i + 1))
    (hσ : i₀ ∉ altImg K σ) (p : Fin (i + 2)) :
    K.face (altInsert K σ i₀ hσ)
        ((insPos K σ i₀ hσ).succAbove p)
      = altInsert K (K.face σ p) i₀
          (notMem_altImg_altFace K i₀ σ hσ p)
    ∧ (insPos K σ i₀ hσ : ℕ)
        + ((insPos K σ i₀ hσ).succAbove p : ℕ)
      = (p : ℕ) + (insPos K (K.face σ p) i₀
          (notMem_altImg_altFace K i₀ σ hσ p) : ℕ) + 1 := by
  have hjp := notMem_altImg_altFace K i₀ σ hσ p
  have hval : (altInsert K σ i₀ hσ).1
      ((insPos K σ i₀ hσ).succAbove p) = σ.1 p :=
    congrFun (congrArg Subtype.val (altFace_altInsert_insPos K σ i₀ hσ)) p
  have heq : K.face (altInsert K σ i₀ hσ)
        ((insPos K σ i₀ hσ).succAbove p)
      = altInsert K (K.face σ p) i₀ hjp := by
    apply altIdx_eq_of_altImg
    rw [altImg_altFace, altImg_altInsert,
      altImg_altInsert, altImg_altFace, hval,
      Finset.erase_insert_of_ne
        (fun h => hσ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, h.symm⟩))]
  refine ⟨heq, ?_⟩
  have hq_eq : (insPos K σ i₀ hσ : Fin _)
      = ((insPos K σ i₀ hσ).succAbove p).succAbove
          (insPos K (K.face σ p) i₀ hjp) := by
    refine (altInsert K σ i₀ hσ).2.injective ?_
    have step : (altInsert K σ i₀ hσ).1
        (((insPos K σ i₀ hσ).succAbove p).succAbove
          (insPos K (K.face σ p) i₀ hjp))
        = (altInsert K (K.face σ p) i₀ hjp).1
            (insPos K (K.face σ p) i₀ hjp) :=
      congrFun (congrArg Subtype.val heq) _
    rw [altInsert_val_insPos K σ i₀ hσ, step,
      altInsert_val_insPos]
  set q := insPos K σ i₀ hσ
  set q' := insPos K (K.face σ p) i₀ hjp
  have hcast : ∀ {n} (a : Fin n), (a.castSucc : ℕ) = (a : ℕ) := fun _ => rfl
  rcases lt_or_ge p.castSucc q with hpq | hpq
  · have hkp : (q.succAbove p : ℕ) = (p : ℕ) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hpq, hcast]
    have hpqN : (p : ℕ) < (q : ℕ) := by have := hpq; rwa [Fin.lt_def, hcast] at this
    have hqq' : (q : ℕ) = (q' : ℕ) + 1 := by
      rcases lt_or_ge q'.castSucc (q.succAbove p) with h | h
      · exfalso
        have hN : (q' : ℕ) < (q.succAbove p : ℕ) := by rwa [Fin.lt_def, hcast] at h
        have : (q : ℕ) = (q' : ℕ) := by
          rw [show (q : ℕ) = ((q.succAbove p).succAbove q':ℕ) from congrArg Fin.val hq_eq,
            Fin.succAbove_of_castSucc_lt _ _ h, hcast]
        omega
      · rw [show (q : ℕ) = ((q.succAbove p).succAbove q':ℕ) from congrArg Fin.val hq_eq,
          Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
    omega
  · have hkp : (q.succAbove p : ℕ) = (p : ℕ) + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ hpq, Fin.val_succ]
    have hpqN : (q : ℕ) ≤ (p : ℕ) := by have := hpq; rwa [Fin.le_def, hcast] at this
    have hqq' : (q : ℕ) = (q' : ℕ) := by
      rcases lt_or_ge q'.castSucc (q.succAbove p) with h | h
      · rw [show (q : ℕ) = ((q.succAbove p).succAbove q':ℕ) from congrArg Fin.val hq_eq,
          Fin.succAbove_of_castSucc_lt _ _ h, hcast]
      · exfalso
        have hN : (q.succAbove p : ℕ) ≤ (q' : ℕ) := by rwa [Fin.le_def, hcast] at h
        have : (q : ℕ) = (q' : ℕ) + 1 := by
          rw [show (q : ℕ) = ((q.succAbove p).succAbove q':ℕ) from congrArg Fin.val hq_eq,
            Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
        omega
    omega

theorem htpy_rel (i : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.d π i ∘ₗ htpy π K i₀ hi₀ i
      + htpy π K i₀ hi₀ (i + 1) ∘ₗ K.d π (i + 1)
      = LinearMap.id := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  refine LinearMap.ext fun z => funext fun σ => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply]
  by_cases hσ : i₀ ∈ altImg K σ
  · rw [htpy_apply π K i₀ hi₀, dite_eq_left hσ, add_zero,
      Scheme.OrderedAffineCoverOf.d_apply]
    set p₀ := altPos K σ i₀ hσ with hp₀
    have hjp₀ : i₀ ∉ altImg K (K.face σ p₀) := by
      rw [altImg_altFace, hp₀, altIdx_val_altPos]
      exact Finset.notMem_erase _ _
    rw [Finset.sum_eq_single p₀]
    · rw [htpy_apply π K i₀ hi₀, dite_eq_right hjp₀,
        insPos_altFace_altPos K σ i₀ hσ hjp₀, map_zsmul, smul_smul,
        ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul,
        res_res,
        altC_at_eq z (altInsert_altFace_altPos K σ i₀ hσ hjp₀)
          _ le_rfl,
        res_refl]
    · intro j _ hj
      have hjmem : i₀ ∈ altImg K (K.face σ j) := by
        rw [altImg_altFace]
        refine Finset.mem_erase.mpr ⟨fun heq => hj ?_, hσ⟩
        have h1 : σ.1 j = σ.1 p₀ :=
          heq.symm.trans (altIdx_val_altPos K σ i₀ hσ).symm
        exact σ.2.injective h1
      rw [htpy_apply π K i₀ hi₀, dite_eq_left hjmem, map_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [htpy_apply π K i₀ hi₀, dite_eq_right hσ,
      Scheme.OrderedAffineCoverOf.d_apply π K (i + 1) z,
      Fin.sum_univ_succAbove _ (insPos K σ i₀ hσ), map_add, smul_add,
      map_zsmul, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul,
      res_res,
      altC_at_eq z (altFace_altInsert_insPos K σ i₀ hσ) _ le_rfl,
      res_refl, map_sum, Finset.smul_sum,
      Scheme.OrderedAffineCoverOf.d_apply π K i, add_comm (z σ), ← add_assoc, add_eq_right, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hjp := notMem_altImg_altFace K i₀ σ hσ p
    obtain ⟨heq, hparity⟩ := sign_rel K i₀ σ hσ p
    rw [htpy_apply π K i₀ hi₀, dite_eq_right hjp,
      map_zsmul, smul_smul, ← pow_add, res_res,
      map_zsmul, smul_smul, ← pow_add, res_res,
      altC_at_eq z heq _
        ((K.inter_le_inter_face σ p).trans
          (ge_of_eq (altOpen_altInsert K i₀ hi₀ _ hjp))),
      hparity, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

omit hi₀ in

def idx0 : K.Idx 0 :=
  ⟨fun _ => i₀, fun a b h => absurd (Subsingleton.elim (α := Fin 1) a b) (ne_of_lt h)⟩

theorem altOpen_idx0 :
    K.inter (idx0 K i₀) = W := by
  refine le_antisymm ((iInf_le _ 0).trans (le_of_eq hi₀)) (le_iInf fun j => ge_of_eq hi₀)

def hAug :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.cochain 0 →ₗ[R] Γ(V, W) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections π
  (Scheme.OrderedAffineCoverOf.res π (altOpen_idx0 K i₀ hi₀).ge).comp
    (LinearMap.proj (idx0 K i₀))

theorem htpy_rel₀ :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    (htpy π K i₀ hi₀ 0 ∘ₗ K.d π 0
        + K.aug π ∘ₗ hAug π K i₀ hi₀ = LinearMap.id)
      ∧ hAug π K i₀ hi₀ ∘ₗ K.aug π = LinearMap.id := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  have hone : ∀ (a : Fin 2), (a : ℕ) + ((a.succAbove 0 : Fin 2) : ℕ) = 1 := by decide
  have hle_idx0 : ∀ (σ : K.Idx 0),
      K.inter σ ≤ K.inter (idx0 K i₀) :=
    fun σ => (K.inter_le_base σ).trans (altOpen_idx0 K i₀ hi₀).ge
  refine ⟨LinearMap.ext fun z => funext fun σ => ?_, LinearMap.ext fun w => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply,
      Scheme.OrderedAffineCoverOf.aug, hAug, LinearMap.pi_apply, LinearMap.proj_apply,
      Scheme.OrderedAffineCoverOf.res_apply, res_res]
    by_cases hσ : i₀ ∈ altImg K σ
    · have hσ0 : σ.1 0 = i₀ := by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hσ; rwa [Fin.fin_one_eq_zero j] at hj
      have hσeq : σ = idx0 K i₀ :=
        Subtype.ext (funext fun j => by rw [Fin.fin_one_eq_zero j]; exact hσ0)
      rw [htpy_apply, dite_eq_left hσ, zero_add,
        altC_at_eq z hσeq.symm (hle_idx0 σ) le_rfl, res_refl]
    · rw [htpy_apply, dite_eq_right hσ, Scheme.OrderedAffineCoverOf.d_apply,
        Fin.sum_univ_succAbove _ (insPos K σ i₀ hσ), Fin.sum_univ_one,
        map_add, smul_add, map_zsmul, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul,
        res_res,
        altC_at_eq z (altFace_altInsert_insPos K σ i₀ hσ) _ le_rfl,
        res_refl,
        map_zsmul, smul_smul, ← pow_add, hone, pow_one, neg_one_smul,
        res_res]
      have hne : i₀ ≠ σ.1 0 := fun h =>
        hσ (altImg_deg0 K σ ▸ Finset.mem_singleton.mpr h)
      have hface0 : K.face (altInsert K σ i₀ hσ)
          ((insPos K σ i₀ hσ).succAbove 0) = idx0 K i₀ := by
        apply altIdx_eq_of_altImg
        have hval0 : (altInsert K σ i₀ hσ).1
            ((insPos K σ i₀ hσ).succAbove 0) = σ.1 0 :=
          congrFun (congrArg Subtype.val
            (altFace_altInsert_insPos K σ i₀ hσ)) 0
        rw [altImg_altFace, altImg_altInsert, hval0,
          altImg_deg0, altImg_deg0,
          Finset.erase_insert_of_ne hne]
        simp only [Finset.erase_singleton, Finset.insert_empty]
        rfl
      rw [altC_at_eq z hface0 _ (hle_idx0 σ)]
      abel
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, hAug,
      Scheme.OrderedAffineCoverOf.aug, LinearMap.pi_apply, LinearMap.proj_apply,
      Scheme.OrderedAffineCoverOf.res_apply, res_res, res_refl]

theorem wholeSpace_exact (i : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    LinearMap.ker (K.d π (i + 1))
      ≤ LinearMap.range (K.d π i) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  intro z hz
  have key := htpy_rel π K i₀ hi₀ i
  have : z = K.d π i (htpy π K i₀ hi₀ i z) := by
    have := LinearMap.congr_fun key z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.mem_ker.mp hz, map_zero, add_zero] at this
    exact this.symm
  exact ⟨_, this.symm⟩

theorem wholeSpace_exact₀ :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    LinearMap.ker (K.d π 0) = LinearMap.range (K.aug π) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  obtain ⟨hrel, hid⟩ := htpy_rel₀ π K i₀ hi₀
  refine le_antisymm (fun z hz => ?_) ?_
  · have := LinearMap.congr_fun hrel z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.mem_ker.mp hz, map_zero, zero_add] at this
    exact ⟨_, this⟩
  · rintro _ ⟨w, rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun τ => ?_)
    rw [Scheme.OrderedAffineCoverOf.d_apply, Fin.sum_univ_two]
    simp only [Scheme.OrderedAffineCoverOf.aug, LinearMap.pi_apply,
        Scheme.OrderedAffineCoverOf.res_apply,
      res_res, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_one_smul, Pi.zero_apply, add_neg_cancel]

end WholeSpace

section AffineAcyclic

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
variable [IsSeparated π] {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W)
include π

theorem isAffineOpen_altOpen :
    ∀ {i : ℕ} (σ : K.Idx i),
      IsAffineOpen (K.inter σ) := by
  intro i
  induction i with
  | zero =>
    intro σ
    have heq : K.inter σ = K.U (σ.1 0) :=
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by rw [Fin.fin_one_eq_zero j])
    exact heq ▸ K.isAffineOpen _
  | succ n ih =>
    intro σ
    have heq : K.inter σ
        = K.U (σ.1 0) ⊓ K.inter (K.face σ 0) := by
      refine le_antisymm (le_inf (iInf_le _ 0) (K.inter_le_inter_face σ 0))
        (le_iInf fun j => ?_)
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · exact inf_le_left
      · exact inf_le_right.trans (iInf_le _ k)
    exact heq ▸ Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π (K.isAffineOpen _)
        (ih _)

omit π in

noncomputable abbrev moduleW_altC (i : ℕ) :
    Module Γ(V, W) (K.cochain i) :=
  @Pi.module _ _ _ _ _ (fun σ =>
    ((V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom).toModule)

omit π in
theorem smulW_apply {i : ℕ} (a : Γ(V, W)) (x : K.cochain i)
    (σ : K.Idx i) :
    letI := moduleW_altC K i
    (a • x) σ = (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom a * x σ :=
  rfl

omit [IsSeparated π] in
theorem altd_smulW (i : ℕ) (a : Γ(V, W)) (x : K.cochain i) :
    letI := moduleW_altC K i
    letI := moduleW_altC K (i + 1)
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.d π i (a • x) = a • K.d π i x := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  funext τ
  rw [Scheme.OrderedAffineCoverOf.d_apply, smulW_apply, Scheme.OrderedAffineCoverOf.d_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smulW_apply, map_mul, res_res, mul_smul_comm]

noncomputable def rangeW (p : ℕ) :
    letI := moduleW_altC K (p + 1)
    Submodule Γ(V, W) (K.cochain (p + 1)) :=
  letI := moduleW_altC K (p + 1)
  letI := moduleW_altC K p
  letI := Scheme.OrderedAffineCoverOf.moduleSections π
  { carrier := Set.range (K.d π p), add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, by rw [map_add, h₁, h₂]⟩
    zero_mem' := ⟨0, map_zero _⟩
    smul_mem' := fun a _ ⟨w, hw⟩ =>
      ⟨a • w, (altd_smulW π K p a w).trans (congrArg (a • ·) hw)⟩ }

noncomputable def restrictBasic (hW : IsAffineOpen W) (f : Γ(V, W)) :
    Scheme.OrderedAffineCoverOf (V.basicOpen f) :=
  { ι := K.ι
    U := fun i => K.U i ⊓ V.basicOpen f
    isAffineOpen := fun i => Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π
        (K.isAffineOpen i) (hW.basicOpen f)
    le := fun _ => inf_le_right
    iSup_eq := by rw [← iSup_inf_eq, K.iSup_eq]; exact inf_of_le_right (V.basicOpen_le f) }

theorem altOpen_restrictBasic (hW : IsAffineOpen W) (f : Γ(V, W))
    {i : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) i) :
    Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ
      = K.inter σ ⊓ V.basicOpen f := by
  refine le_antisymm (le_inf (le_iInf fun j => (iInf_le _ j).trans inf_le_left)
    ((iInf_le _ 0).trans inf_le_right)) (le_iInf fun j => inf_le_inf_right _ (iInf_le _ j))

theorem altOpen_restrictBasic_le (hW : IsAffineOpen W) (f : Γ(V, W))
    {i : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) i) :
    Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ
      ≤ K.inter σ :=
  (altOpen_restrictBasic π K hW f σ).le.trans inf_le_left

noncomputable def resBasic (hW : IsAffineOpen W) (f : Γ(V, W)) (q : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.cochain q
      →ₗ[R] Scheme.OrderedAffineCoverOf.cochain (restrictBasic π K hW f) q :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections π
  LinearMap.pi fun σ =>
    (Scheme.OrderedAffineCoverOf.res π (altOpen_restrictBasic_le π K hW f σ)).comp
      (LinearMap.proj (R := R) (φ := fun τ : K.Idx q => Γ(V, K.inter τ))
        (show K.Idx q from σ))

theorem resBasic_apply (hW : IsAffineOpen W) (f : Γ(V, W)) (q : ℕ)
    (x : K.cochain q)
    (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) q) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    resBasic π K hW f q x σ
      = (V.presheaf.map (homOfLE
          (altOpen_restrictBasic_le π K hW f σ)).op).hom (x σ) := by
  rfl

theorem altd_resBasic (hW : IsAffineOpen W) (f : Γ(V, W)) (q : ℕ)
    (x : K.cochain q) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    Scheme.OrderedAffineCoverOf.d π (restrictBasic π K hW f) q
        (resBasic π K hW f q x)
      = resBasic π K hW f (q + 1) (K.d π q x) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  funext τ
  erw [Scheme.OrderedAffineCoverOf.d_apply, resBasic_apply, Scheme.OrderedAffineCoverOf.d_apply,
    map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [resBasic_apply, map_zsmul, res_res,
    res_res]
  rfl

theorem away_surj (hW : IsAffineOpen W) (f : Γ(V, W))
    {q : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) q)
    (y : Γ(V, Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ)) :
    ∃ (n : ℕ) (a : Γ(V, K.inter σ)),
      (V.presheaf.map (homOfLE
          (altOpen_restrictBasic_le π K hW f σ)).op).hom a
        = (V.presheaf.map (homOfLE
            (((altOpen_restrictBasic π K hW f σ).le.trans inf_le_right).trans
              (V.basicOpen_le f))).op).hom f ^ n * y := by
  set g : Γ(V, K.inter σ) :=
    (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f
  have hDg : V.basicOpen g = Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ := by
    rw [Scheme.basicOpen_res, altOpen_restrictBasic]
  have := (isAffineOpen_altOpen π K σ).isLocalization_basicOpen g
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g ((V.presheaf.map (homOfLE hDg.le).op).hom y)
  refine ⟨n, a, ?_⟩
  have key := congrArg (V.presheaf.map (homOfLE hDg.ge).op).hom ha
  rw [map_mul, map_pow,
    show (algebraMap (V.presheaf.obj (Opposite.op (K.inter σ))) (V.presheaf.obj (Opposite.op
        (V.basicOpen g))) : _ →+* _)
        = (V.presheaf.map (homOfLE (V.basicOpen_le g)).op).hom from rfl,
    res_res, res_res, res_res,
    res_refl, res_res, mul_comm] at key
  exact key.symm

theorem away_ker (hW : IsAffineOpen W) (f : Γ(V, W))
    {q : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) q)
    (x : Γ(V, K.inter σ))
    (hx : (V.presheaf.map (homOfLE
        (altOpen_restrictBasic_le π K hW f σ)).op).hom x = 0) :
    ∃ m : ℕ,
      (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f ^ m * x = 0 := by
  set g : Γ(V, K.inter σ) :=
    (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f
  have hDg : V.basicOpen g = Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ := by
    rw [Scheme.basicOpen_res, altOpen_restrictBasic]
  have := (isAffineOpen_altOpen π K σ).isLocalization_basicOpen g
  have hx' : (algebraMap (V.presheaf.obj (Opposite.op (K.inter σ))) (V.presheaf.obj (Opposite.op
      (V.basicOpen g)))) x = 0 := by
    rw [show (algebraMap _ _ : _ →+* _)
          = (V.presheaf.map (homOfLE (V.basicOpen_le g)).op).hom from rfl,
      ← res_res hDg.le (altOpen_restrictBasic_le π K hW f σ),
      hx, map_zero]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers g) Γ(V, V.basicOpen g) x).mp hx'
  exact ⟨m, hm⟩

omit π in
theorem exists_refinement (hW : IsAffineOpen W) :
    ∃ (s : Set Γ(V, W)) (ι : s → K.ι),
      Ideal.span s = ⊤ ∧ ∀ r : s, V.basicOpen (r : Γ(V, W)) ≤ K.U (ι r) := by
  have hch : ∀ x : W, ∃ (g : Γ(V, W)) (i : K.ι),
      V.basicOpen g ≤ K.U i ∧ (x : V) ∈ V.basicOpen g := by
    intro x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (K.iSup_eq.ge x.2)
    obtain ⟨g, hgle, hxg⟩ := hW.exists_basicOpen_le ⟨x, hxi⟩ x.2
    exact ⟨g, i, hgle, hxg⟩
  choose g ιg hgle hxg using hch
  refine ⟨Set.range g, fun r => ιg r.2.choose, ?_, fun r => ?_⟩
  · rw [← hW.iSup_basicOpen_eq_self_iff]
    refine le_antisymm (iSup_le fun r => V.basicOpen_le _) (fun x hxW => ?_)
    exact Opens.mem_iSup.mpr ⟨⟨g ⟨x, hxW⟩, ⟨_, rfl⟩⟩, hxg ⟨x, hxW⟩⟩
  · have : g r.2.choose = r.1 := r.2.choose_spec
    exact this ▸ hgle r.2.choose

theorem smul_pow_mem_range (hW : IsAffineOpen W)
    (f : Γ(V, W)) (i₀ : K.ι) (hfi : V.basicOpen f ≤ K.U i₀)
    (p : ℕ) (z : K.cochain (p + 1))
    (hz : letI := Scheme.OrderedAffineCoverOf.moduleSections π
          K.d π (p + 1) z = 0) :
    letI := moduleW_altC K (p + 1)
    ∃ N : ℕ, f ^ N • z ∈ rangeW π K p := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  let := moduleW_altC K (p + 1)
  let := moduleW_altC K p
  set Kf := restrictBasic π K hW f with hKf
  have hi₀f : Kf.U i₀ = V.basicOpen f := inf_eq_right.mpr hfi
  have hzf : Scheme.OrderedAffineCoverOf.d π Kf (p + 1) (resBasic π K hW f (p + 1) z)
      = 0 := by
    rw [altd_resBasic, hz, map_zero]
  obtain ⟨w, hw⟩ := wholeSpace_exact π Kf i₀ hi₀f p
    (LinearMap.mem_ker.mpr hzf)
  choose nσ aσ haσ using fun σ => away_surj π K hW f σ (w σ)
  set N₁ : ℕ := Finset.univ.sup nσ with hN₁
  have hN₁le : ∀ σ, nσ σ ≤ N₁ := fun σ => Finset.le_sup (Finset.mem_univ σ)
  set a : K.cochain p := fun σ =>
    (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f ^ (N₁ - nσ σ) * aσ σ
    with ha_def
  have hresA : ∀ σ, resBasic π K hW f p a σ
      = (V.presheaf.map (homOfLE (((altOpen_restrictBasic π K hW f σ).le.trans
          inf_le_right).trans (V.basicOpen_le f))).op).hom f ^ N₁ * w σ := by
    intro σ
    rw [resBasic_apply, ha_def, map_mul, map_pow, res_res,
      haσ σ, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hN₁le σ)]
  have hstep : resBasic π K hW f (p + 1) (K.d π p a)
      = resBasic π K hW f (p + 1) (f ^ N₁ • z) := by
    rw [← altd_resBasic]
    funext τ
    erw [Scheme.OrderedAffineCoverOf.d_apply]
    conv_rhs =>
      erw [resBasic_apply, smulW_apply, map_pow, map_mul, map_pow, res_res]
    have hwτ := congrFun hw τ
    erw [Scheme.OrderedAffineCoverOf.d_apply, resBasic_apply] at hwτ
    rw [← hwτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [hresA, map_mul, map_pow, res_res, mul_smul_comm]
  have hker : ∀ τ : K.Idx (p + 1), ∃ m : ℕ,
      (V.presheaf.map (homOfLE (K.inter_le_base τ)).op).hom f ^ m
        * (K.d π p a τ - (f ^ N₁ • z) τ) = 0 := by
    intro τ
    refine away_ker π K hW f τ _ ?_
    have := congrFun hstep τ
    erw [resBasic_apply, resBasic_apply] at this
    rw [map_sub, this, sub_self]
  choose mτ hmτ using hker
  set N₂ : ℕ := Finset.univ.sup mτ
  refine ⟨N₁ + N₂, f ^ N₂ • a, ?_⟩
  rw [altd_smulW]
  funext τ
  rw [smulW_apply, smulW_apply, map_pow, map_pow]
  have hN₂le : mτ τ ≤ N₂ := Finset.le_sup (f := mτ) (Finset.mem_univ τ)
  have key := hmτ τ
  rw [smulW_apply, map_pow] at key
  have key2 : (V.presheaf.map (homOfLE (K.inter_le_base τ)).op).hom f ^ N₂
      * (K.d π p a τ
        - (V.presheaf.map (homOfLE (K.inter_le_base τ)).op).hom f ^ N₁ * z τ)
      = 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel hN₂le, pow_add, mul_assoc, key]
    exact mul_zero _
  rw [mul_sub, ← mul_assoc, ← pow_add, sub_eq_zero, add_comm N₂ N₁] at key2
  exact key2

theorem affine_acyclic (hW : IsAffineOpen W) (p : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    LinearMap.ker (K.d π (p + 1))
      ≤ LinearMap.range (K.d π p) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  let := moduleW_altC K (p + 1)
  intro z hz
  obtain ⟨s, ιs, hspan, hle⟩ := exists_refinement K hW
  have : z ∈ rangeW π K p :=
    Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hspan z fun r =>
      smul_pow_mem_range π K hW r (ιs r) (hle r) p z hz
  exact this

end AffineAcyclic

end AlgebraicGeometry.Scheme.OrderedAffineCoverOf.Acyclic

end

end Scheme_OrderedAffineCoverOf_ker_d_succ_le_range_d_of_isAffineOpen
end AlgebraicCurves.Geometry.Schemes.Proofs
end ProofImplementation

section

universe u

open CategoryTheory TopologicalSpace Opposite
open AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_OrderedAffineCoverOf_ker_d_succ_le_range_d_of_isAffineOpen
open AlgebraicGeometry
  AlgebraicCurves.Geometry.Schemes.Proofs.Scheme_OrderedAffineCoverOf_ker_d_succ_le_range_d_of_isAffineOpen.AlgebraicGeometry

theorem
    AlgebraicGeometry.Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsSeparated π] {W : V.Opens}
    (K : V.OrderedAffineCoverOf W) (hW : IsAffineOpen W) (p : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    LinearMap.ker (K.d π (p + 1)) ≤ LinearMap.range (K.d π p) :=
  Scheme.OrderedAffineCoverOf.Acyclic.affine_acyclic π K hW p

end

end Src_DotTwoNeronPort255

section Src_DotTwoTamePort067

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

structure HenselFactorizationFinitePrefixState
    {R : Type*} [CommRing R] [IsLocalRing R] (π : R)
    (f g0 h0 : R[X]) (m d N : ℕ) where

  pCorr : ℕ → R[X]

  qCorr : ℕ → R[X]

  fErr : R[X]

  prefixFactor :
    ∀ r : ℕ, r ≤ N →
      ∃ fr : R[X],
        f - henselFactorization_henselIterate π g0 pCorr r *
            henselFactorization_henselIterate π h0 qCorr r =
          Polynomial.C (π ^ (r + 1)) * fr

  pCorrDeg : ∀ r : ℕ, (pCorr r).natDegree ≤ m

  qCorrDeg : ∀ r : ℕ, (qCorr r).natDegree ≤ d - m

  factor :
    f - henselFactorization_henselIterate π g0 pCorr N *
        henselFactorization_henselIterate π h0 qCorr N =
      Polynomial.C (π ^ (N + 1)) * fErr

  gDeg : (henselFactorization_henselIterate π g0 pCorr N).natDegree ≤ m

  hDeg : (henselFactorization_henselIterate π h0 qCorr N).natDegree ≤ d - m

  gRed :
    ∀ i : ℕ,
      (henselFactorization_henselIterate π g0 pCorr N - g0).coeff i ∈
        IsLocalRing.maximalIdeal R

  hRed :
    ∀ i : ℕ,
      (henselFactorization_henselIterate π h0 qCorr N - h0).coeff i ∈
        IsLocalRing.maximalIdeal R

def henselFactorization_initialPrefixState_of_factor
    {R : Type*} [CommRing R] [IsLocalRing R]
    {π : R} {f g0 h0 f1 : R[X]} {m d : ℕ}
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hg0nat : g0.natDegree = m)
    (hh0deg : h0.natDegree ≤ d - m) :
    HenselFactorizationFinitePrefixState π f g0 h0 m d 0 := by
  refine
    { pCorr := fun _ => 0
      qCorr := fun _ => 0
      fErr := f1
      prefixFactor := ?_
      pCorrDeg := ?_
      qCorrDeg := ?_
      factor := ?_
      gDeg := ?_
      hDeg := ?_
      gRed := ?_
      hRed := ?_ }
  · intro r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst r
    exact ⟨f1, by
      simpa only [henselFactorization_henselIterate_zero, zero_add, pow_one] using hfactor0⟩
  · intro r
    exact Nat.zero_le m
  · intro r
    exact Nat.zero_le (d - m)
  · simpa only [henselFactorization_henselIterate_zero, zero_add, pow_one] using hfactor0
  · rw [henselFactorization_henselIterate_zero, hg0nat]
  · exact hh0deg
  · intro i
    rw [henselFactorization_henselIterate_zero, sub_self, Polynomial.coeff_zero]
    exact (IsLocalRing.maximalIdeal R).zero_mem
  · intro i
    rw [henselFactorization_henselIterate_zero, sub_self, Polynomial.coeff_zero]
    exact (IsLocalRing.maximalIdeal R).zero_mem

def henselFactorization_chosenNextPrefixState_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d N : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d)
    (s : HenselFactorizationFinitePrefixState π f g0 h0 m d N) :
    HenselFactorizationFinitePrefixState π f g0 h0 m d (N + 1) := by
  classical
  let hstep := henselFactorization_extend_finite_prefix_one_step_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b) (e := e)
      (gbar := gbar) (m := m) (d := d) (n := N)
      hf hg0map hg0nat hgbar_nat hglead hh0deg hbezFactor hmd
      s.pCorr s.qCorr s.prefixFactor s.factor s.gDeg s.hDeg
  let p := Classical.choose hstep
  have hpstep := Classical.choose_spec hstep
  let q := Classical.choose hpstep
  have hqstep := Classical.choose_spec hpstep
  let fnNext := Classical.choose hqstep
  have hspec := Classical.choose_spec hqstep
  have hpdeg : p.natDegree ≤ m := hspec.1
  have hqdeg : q.natDegree ≤ d - m := hspec.2.1
  have hprefixOld :
      ∀ r : ℕ, r ≤ N →
        ∃ fr : R[X],
          f - henselFactorization_henselIterate π g0
                (Function.update s.pCorr (N + 1) p) r *
              henselFactorization_henselIterate π h0
                (Function.update s.qCorr (N + 1) q) r =
            Polynomial.C (π ^ (r + 1)) * fr := hspec.2.2.1
  have hfactorNext :
      f - henselFactorization_henselIterate π g0
            (Function.update s.pCorr (N + 1) p) (N + 1) *
          henselFactorization_henselIterate π h0
            (Function.update s.qCorr (N + 1) q) (N + 1) =
        Polynomial.C (π ^ (N + 2)) * fnNext := hspec.2.2.2.1
  have hgNextDeg :
      (henselFactorization_henselIterate π g0
        (Function.update s.pCorr (N + 1) p) (N + 1)).natDegree ≤ m :=
    hspec.2.2.2.2.1
  have hhNextDeg :
      (henselFactorization_henselIterate π h0
        (Function.update s.qCorr (N + 1) q) (N + 1)).natDegree ≤ d - m :=
    hspec.2.2.2.2.2.1
  have hgNextRed :
      ∀ i : ℕ,
        (henselFactorization_henselIterate π g0
            (Function.update s.pCorr (N + 1) p) (N + 1) - g0).coeff i ∈
          IsLocalRing.maximalIdeal R :=
    hspec.2.2.2.2.2.2.1
  have hhNextRed :
      ∀ i : ℕ,
        (henselFactorization_henselIterate π h0
            (Function.update s.qCorr (N + 1) q) (N + 1) - h0).coeff i ∈
          IsLocalRing.maximalIdeal R :=
    hspec.2.2.2.2.2.2.2
  refine
    { pCorr := Function.update s.pCorr (N + 1) p
      qCorr := Function.update s.qCorr (N + 1) q
      fErr := fnNext
      prefixFactor := ?_
      pCorrDeg := ?_
      qCorrDeg := ?_
      factor := ?_
      gDeg := hgNextDeg
      hDeg := hhNextDeg
      gRed := hgNextRed
      hRed := hhNextRed }
  · intro r hr
    by_cases htop : r = N + 1
    · subst r
      exact ⟨fnNext, by simpa [Nat.add_assoc] using hfactorNext⟩
    · have hrn : r ≤ N := Nat.lt_succ_iff.mp (lt_of_le_of_ne hr htop)
      exact hprefixOld r hrn
  · exact henselFactorization_update_corr_natDegree_le s.pCorrDeg hpdeg
  · exact henselFactorization_update_corr_natDegree_le s.qCorrDeg hqdeg
  · simpa [Nat.add_assoc] using hfactorNext

theorem henselFactorization_chosenNextPrefixState_pCorr_of_ne_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d N r : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d)
    (s : HenselFactorizationFinitePrefixState π f g0 h0 m d N)
    (hr : r ≠ N + 1) :
    (henselFactorization_chosenNextPrefixState_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b) (e := e)
        (gbar := gbar) (m := m) (d := d) (N := N)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hbezFactor hmd s).pCorr r =
      s.pCorr r := by
  unfold henselFactorization_chosenNextPrefixState_of_mem_span
  simp [Function.update_of_ne hr]

theorem henselFactorization_chosenNextPrefixState_qCorr_of_ne_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d N r : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d)
    (s : HenselFactorizationFinitePrefixState π f g0 h0 m d N)
    (hr : r ≠ N + 1) :
    (henselFactorization_chosenNextPrefixState_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b) (e := e)
        (gbar := gbar) (m := m) (d := d) (N := N)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hbezFactor hmd s).qCorr r =
      s.qCorr r := by
  unfold henselFactorization_chosenNextPrefixState_of_mem_span
  simp [Function.update_of_ne hr]

def henselFactorization_prefixStateSeq_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    (N : ℕ) → HenselFactorizationFinitePrefixState π f g0 h0 m d N
  | 0 =>
      henselFactorization_initialPrefixState_of_factor
        (π := π) (f := f) (g0 := g0) (h0 := h0)
        (f1 := f1) (m := m) (d := d)
        hfactor0 hg0nat hh0deg
  | N + 1 =>
      henselFactorization_chosenNextPrefixState_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b) (e := e)
        (gbar := gbar) (m := m) (d := d) (N := N)
        hf hg0map hg0nat hgbar_nat hglead hh0deg hbezFactor hmd
        (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N)

theorem henselFactorization_prefixStateSeq_pCorr_eq_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {M N : ℕ}, M ≤ N →
      (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N).pCorr M =
        (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd M).pCorr M := by
  intro M N hMN
  induction N generalizing M with
  | zero =>
      have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN
      subst M
      rfl
  | succ N ih =>
      by_cases htop : M = N + 1
      · subst M
        rfl
      · have hMN' : M ≤ N := Nat.lt_succ_iff.mp (lt_of_le_of_ne hMN htop)
        calc
          (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd (N + 1)).pCorr M =
            (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd N).pCorr M := by
              simpa [henselFactorization_prefixStateSeq_of_mem_span] using
                henselFactorization_chosenNextPrefixState_pCorr_of_ne_of_mem_span
                  (π := π) hπne hπmem
                  (f := f) (g0 := g0) (h0 := h0)
                  (a := a) (b := b) (e := e)
                  (gbar := gbar) (m := m) (d := d) (N := N) (r := M)
                  hf hg0map hg0nat hgbar_nat hglead hh0deg
                  hbezFactor hmd
                  (henselFactorization_prefixStateSeq_of_mem_span
                    (π := π) (f := f) (g0 := g0) (h0 := h0)
                    (a := a) (b := b) (f1 := f1) (e := e)
                    (gbar := gbar) (m := m) (d := d)
                    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
                    hfactor0 hbezFactor hmd N)
                  htop
          _ =
            (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd M).pCorr M := ih hMN'

theorem henselFactorization_prefixStateSeq_qCorr_eq_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {M N : ℕ}, M ≤ N →
      (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N).qCorr M =
        (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd M).qCorr M := by
  intro M N hMN
  induction N generalizing M with
  | zero =>
      have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN
      subst M
      rfl
  | succ N ih =>
      by_cases htop : M = N + 1
      · subst M
        rfl
      · have hMN' : M ≤ N := Nat.lt_succ_iff.mp (lt_of_le_of_ne hMN htop)
        calc
          (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd (N + 1)).qCorr M =
            (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd N).qCorr M := by
              simpa [henselFactorization_prefixStateSeq_of_mem_span] using
                henselFactorization_chosenNextPrefixState_qCorr_of_ne_of_mem_span
                  (π := π) hπne hπmem
                  (f := f) (g0 := g0) (h0 := h0)
                  (a := a) (b := b) (e := e)
                  (gbar := gbar) (m := m) (d := d) (N := N) (r := M)
                  hf hg0map hg0nat hgbar_nat hglead hh0deg
                  hbezFactor hmd
                  (henselFactorization_prefixStateSeq_of_mem_span
                    (π := π) (f := f) (g0 := g0) (h0 := h0)
                    (a := a) (b := b) (f1 := f1) (e := e)
                    (gbar := gbar) (m := m) (d := d)
                    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
                    hfactor0 hbezFactor hmd N)
                  htop
          _ =
            (henselFactorization_prefixStateSeq_of_mem_span
              (π := π) (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd M).qCorr M := ih hMN'

def henselFactorization_infinitePCorr_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (n : ℕ) : R[X] :=
  (henselFactorization_prefixStateSeq_of_mem_span
    (π := π) (f := f) (g0 := g0) (h0 := h0)
    (a := a) (b := b) (f1 := f1) (e := e)
    (gbar := gbar) (m := m) (d := d)
    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
    hfactor0 hbezFactor hmd n).pCorr n

def henselFactorization_infiniteQCorr_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) (n : ℕ) : R[X] :=
  (henselFactorization_prefixStateSeq_of_mem_span
    (π := π) (f := f) (g0 := g0) (h0 := h0)
    (a := a) (b := b) (f1 := f1) (e := e)
    (gbar := gbar) (m := m) (d := d)
    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
    hfactor0 hbezFactor hmd n).qCorr n

theorem henselFactorization_infinitePCorr_natDegree_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ n : ℕ,
      (henselFactorization_infinitePCorr_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd n).natDegree ≤ m := by
  intro n
  unfold henselFactorization_infinitePCorr_of_mem_span
  exact
    (henselFactorization_prefixStateSeq_of_mem_span
      (π := π) (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd n).pCorrDeg n

theorem henselFactorization_infiniteQCorr_natDegree_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ n : ℕ,
      (henselFactorization_infiniteQCorr_of_mem_span
        (π := π) hπne hπmem
        (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd n).natDegree ≤ d - m := by
  intro n
  unfold henselFactorization_infiniteQCorr_of_mem_span
  exact
    (henselFactorization_prefixStateSeq_of_mem_span
      (π := π) (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd n).qCorrDeg n

theorem henselFactorization_prefixStateSeq_pCorr_eq_infinite_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {r N : ℕ}, r ≤ N →
      (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N).pCorr r =
        henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd r := by
  intro r N hr
  unfold henselFactorization_infinitePCorr_of_mem_span
  exact henselFactorization_prefixStateSeq_pCorr_eq_of_le_of_mem_span
    (π := π) (f := f) (g0 := g0) (h0 := h0)
    (a := a) (b := b) (f1 := f1) (e := e)
    (gbar := gbar) (m := m) (d := d)
    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
    hfactor0 hbezFactor hmd hr

theorem henselFactorization_prefixStateSeq_qCorr_eq_infinite_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {r N : ℕ}, r ≤ N →
      (henselFactorization_prefixStateSeq_of_mem_span
          (π := π) (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd N).qCorr r =
        henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd r := by
  intro r N hr
  unfold henselFactorization_infiniteQCorr_of_mem_span
  exact henselFactorization_prefixStateSeq_qCorr_eq_of_le_of_mem_span
    (π := π) (f := f) (g0 := g0) (h0 := h0)
    (a := a) (b := b) (f1 := f1) (e := e)
    (gbar := gbar) (m := m) (d := d)
    hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
    hfactor0 hbezFactor hmd hr

theorem henselFactorization_infiniteCorr_factor_prefix_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N : ℕ,
      ∃ fN : R[X],
        f - henselFactorization_henselIterate π g0
              (henselFactorization_infinitePCorr_of_mem_span
                (π := π) hπne hπmem
                (f := f) (g0 := g0) (h0 := h0)
                (a := a) (b := b) (f1 := f1) (e := e)
                (gbar := gbar) (m := m) (d := d)
                hf hg0map hg0nat hgbar_nat hglead hh0deg
                hfactor0 hbezFactor hmd) N *
            henselFactorization_henselIterate π h0
              (henselFactorization_infiniteQCorr_of_mem_span
                (π := π) hπne hπmem
                (f := f) (g0 := g0) (h0 := h0)
                (a := a) (b := b) (f1 := f1) (e := e)
                (gbar := gbar) (m := m) (d := d)
                hf hg0map hg0nat hgbar_nat hglead hh0deg
                hfactor0 hbezFactor hmd) N =
          Polynomial.C (π ^ (N + 1)) * fN := by
  intro N
  let S :=
    henselFactorization_prefixStateSeq_of_mem_span
      (π := π) (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd N
  have hp :
      henselFactorization_henselIterate π g0 S.pCorr N =
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N := by
    apply henselFactorization_henselIterate_eq_of_corr_eq_le
    intro k hk
    simpa [S] using
      henselFactorization_prefixStateSeq_pCorr_eq_infinite_of_le_of_mem_span
        (π := π) (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd (r := k) (N := N) hk
  have hq :
      henselFactorization_henselIterate π h0 S.qCorr N =
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N := by
    apply henselFactorization_henselIterate_eq_of_corr_eq_le
    intro k hk
    simpa [S] using
      henselFactorization_prefixStateSeq_qCorr_eq_infinite_of_le_of_mem_span
        (π := π) (f := f) (g0 := g0) (h0 := h0)
        (a := a) (b := b) (f1 := f1) (e := e)
        (gbar := gbar) (m := m) (d := d)
        hπne hπmem hf hg0map hg0nat hgbar_nat hglead hh0deg
        hfactor0 hbezFactor hmd (r := k) (N := N) hk
  exact ⟨S.fErr, by simpa [S, hp, hq] using S.factor⟩

theorem henselFactorization_infiniteCorr_error_coeff_mem_maximalIdeal_pow_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N i : ℕ,
      (f - henselFactorization_henselIterate π g0
            (henselFactorization_infinitePCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) N *
          henselFactorization_henselIterate π h0
            (henselFactorization_infiniteQCorr_of_mem_span
              (π := π) hπne hπmem
              (f := f) (g0 := g0) (h0 := h0)
              (a := a) (b := b) (f1 := f1) (e := e)
              (gbar := gbar) (m := m) (d := d)
              hf hg0map hg0nat hgbar_nat hglead hh0deg
              hfactor0 hbezFactor hmd) N).coeff i ∈
        IsLocalRing.maximalIdeal R ^ (N + 1) := by
  intro N i
  rcases henselFactorization_infiniteCorr_factor_prefix_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd N with
    ⟨fN, hfactor⟩
  exact henselFactorization_coeff_mem_maximalIdeal_pow_of_factor_of_mem
    (π := π) (n := N + 1) hπmem hfactor i

theorem henselFactorization_infiniteGIter_natDegree_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N : ℕ,
      (henselFactorization_henselIterate π g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N).natDegree ≤ m := by
  exact henselFactorization_henselIterate_natDegree_le
    (π := π) (F0 := g0)
    (corr := henselFactorization_infinitePCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)
    (M := m)
    (by simp [hg0nat])
    (henselFactorization_infinitePCorr_natDegree_le_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteHIter_natDegree_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N : ℕ,
      (henselFactorization_henselIterate π h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N).natDegree ≤ d - m := by
  exact henselFactorization_henselIterate_natDegree_le
    (π := π) (F0 := h0)
    (corr := henselFactorization_infiniteQCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)
    (M := d - m)
    hh0deg
    (henselFactorization_infiniteQCorr_natDegree_le_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteGIter_reduction_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N i : ℕ,
      (henselFactorization_henselIterate π g0
        (henselFactorization_infinitePCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N - g0).coeff i ∈
        IsLocalRing.maximalIdeal R :=
  henselFactorization_henselIterate_reduction_of_mem
    (π := π) hπmem g0
    (henselFactorization_infinitePCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteHIter_reduction_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ N i : ℕ,
      (henselFactorization_henselIterate π h0
        (henselFactorization_infiniteQCorr_of_mem_span
          (π := π) hπne hπmem
          (f := f) (g0 := g0) (h0 := h0)
          (a := a) (b := b) (f1 := f1) (e := e)
          (gbar := gbar) (m := m) (d := d)
          hf hg0map hg0nat hgbar_nat hglead hh0deg
          hfactor0 hbezFactor hmd)
        N - h0).coeff i ∈
        IsLocalRing.maximalIdeal R :=
  henselFactorization_henselIterate_reduction_of_mem
    (π := π) hπmem h0
    (henselFactorization_infiniteQCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteGIter_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {M N : ℕ}, M ≤ N → ∀ i : ℕ,
      (henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N -
        henselFactorization_henselIterate π g0
          (henselFactorization_infinitePCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          M).coeff i ∈
        IsLocalRing.maximalIdeal R ^ (M + 1) :=
  henselFactorization_henselIterate_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem
    (π := π) hπmem g0
    (henselFactorization_infinitePCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

theorem henselFactorization_infiniteHIter_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 a b f1 e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hfactor0 : f - g0 * h0 = Polynomial.C π * f1)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hmd : m ≤ d) :
    ∀ {M N : ℕ}, M ≤ N → ∀ i : ℕ,
      (henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          N -
        henselFactorization_henselIterate π h0
          (henselFactorization_infiniteQCorr_of_mem_span
            (π := π) hπne hπmem
            (f := f) (g0 := g0) (h0 := h0)
            (a := a) (b := b) (f1 := f1) (e := e)
            (gbar := gbar) (m := m) (d := d)
            hf hg0map hg0nat hgbar_nat hglead hh0deg
            hfactor0 hbezFactor hmd)
          M).coeff i ∈
        IsLocalRing.maximalIdeal R ^ (M + 1) :=
  henselFactorization_henselIterate_sub_coeff_mem_maximalIdeal_pow_of_le_of_mem
    (π := π) hπmem h0
    (henselFactorization_infiniteQCorr_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (m := m) (d := d)
      hf hg0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd)

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort067
