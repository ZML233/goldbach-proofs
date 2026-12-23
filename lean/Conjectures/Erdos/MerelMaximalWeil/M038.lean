import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.Tactic.Choose
import Mathlib.Topology.Connected.Clopen
import Conjectures.Erdos.MerelMaximalWeil.M004
import Conjectures.Erdos.MerelMaximalWeil.M019
import Conjectures.Erdos.MerelMaximalWeil.M026
import Conjectures.Erdos.MerelMaximalWeil.M028
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034

section Src_DotTwoChevalleyPort016

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.exists_eq_snd_comp_of_comp_eq_const_of_isProper

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Polynomial

export AlgebraicGeometry (Spec.map_comp Scheme.Hom.resLE_comp_ι Scheme.Hom.congr_app
  Scheme.Hom.map_appLE Surjective HasAffineProperty IsProper basicOpen_eq_bot_iff Scheme.Hom.id_app
  Scheme.Hom Scheme.Hom.appLE_comp_appLE Scheme.Γ IsIntegralHom.SpecMap_iff Scheme.isoSpec_hom
  ext_of_isAffine IsIntegralHom UniversallyClosed QuasiCompact Scheme.Pullback.range_fst IsAffine
  isPullback_morphismRestrict Scheme.preimage_basicOpen Spec IsIntegral Scheme.Hom.id_appTop
  Spec.map Scheme.toSpecΓ_naturality Scheme Scheme.Hom.appTop
  QuasiCompact.compactSpace_of_compactSpace Scheme.Hom.comp_appLE Scheme.basicOpen_zero
  Scheme.Hom.comp_base HasAffineProperty.iff_of_isAffine Scheme.Hom.comp_appTop IsClosedImmersion
  IsSeparated IsIntegralHom.iff_universallyClosed_and_isAffineHom Scheme.Hom.comp_app
  SpecMap_ΓSpecIso_hom Spec.map_id IsProper.of_comp UniversallyClosed.of_comp_surjective
  IsAffineOpen Scheme.Hom.appLE_map Scheme.Hom.app_eq_appLE Scheme.toSpecΓ_preimage_basicOpen
  Scheme.Cover.hom_ext Scheme.Hom.resLE_eq_morphismRestrict Scheme.Hom.resLE_app_top toSpecΓ
  quasiSeparated_iff_quasiSeparatedSpace range_eq_univ IsIntegral.component_integral Scheme.Cover
  Scheme.ΓSpecIso bijective_appTop_pullback_snd_of_bijective_appTop)
namespace AlgebraicGeometry
end AlgebraicGeometry

theorem AlgebraicGeometry.bijective_algebraMap_appTop_of_isProper_of_isIntegral_of_section
    (k : Type u) [Field k] {X : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) [IsProper fX] [IsIntegral X]
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom := by
  set φ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom with hφ
  have : Nonempty (⊤ : X.Opens) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨⟨x, trivial⟩⟩
  have : IsDomain Γ(X, ⊤) := IsIntegral.component_integral ⊤
  let ev : Γ(X, ⊤) →+* k := (x₀.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom
  have hev : ∀ c : k, ev (φ c) = c := by
    intro c
    change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop) ≫
      (x₀.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom)).hom c = c
    rw [Category.assoc, ← Category.assoc fX.appTop, ← Scheme.Hom.comp_appTop, hx₀,
      Scheme.Hom.id_appTop,
      Category.id_comp, Iso.inv_hom_id]
    rfl
  refine ⟨φ.injective, fun a => ?_⟩
  suffices key : ∀ a' : Γ(X, ⊤), ev a' = 0 → a' = 0 by
    refine ⟨ev a, ?_⟩
    have h := key (a - φ (ev a)) (by rw [map_sub, hev, sub_self])
    exact (sub_eq_zero.mp h).symm
  intro a' ha'
  let ψ : k[X] →+* Γ(X, ⊤) := Polynomial.eval₂RingHom φ a'
  let g : X ⟶ Spec (CommRingCat.of k[X]) := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)
  let π : Spec (CommRingCat.of k[X]) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
  have hψC : ψ.comp (algebraMap k k[X]) = φ := by
    ext x
    simp [ψ, Polynomial.algebraMap_eq]
  have hfX : fX = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
    have h1 := Scheme.toSpecΓ_naturality fX
    rw [← SpecMap_ΓSpecIso_hom] at h1
    calc fX = (fX ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom) ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
            rw [Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
      _ = X.toSpecΓ ≫ Spec.map fX.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
            rw [h1, Category.assoc]
      _ = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
            rw [← Spec.map_comp, hφ, CommRingCat.ofHom_hom]
  have hgπ : g ≫ π = fX := by
    rw [hfX]
    change (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k
      k[X])) = _
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψC]
  have : IsProper (g ≫ π) := by rw [hgπ]; infer_instance
  have : IsProper g := IsProper.of_comp g π
  have hgx : ∀ x : X, (g.base x).asIdeal = Ideal.comap ψ (X.toSpecΓ.base x).asIdeal := fun x => rfl
  have hT : ∀ x : X, Polynomial.X ∈ (g.base x).asIdeal ↔ x ∉ X.basicOpen a' := by
    intro x
    rw [hgx, Ideal.mem_comap, show ψ Polynomial.X = a' by simp [ψ]]
    constructor
    · intro h hx
      have h5 : x ∈ X.toSpecΓ ⁻¹ᵁ (PrimeSpectrum.basicOpen a') := by
        rw [Scheme.toSpecΓ_preimage_basicOpen]; exact hx
      exact (PrimeSpectrum.mem_basicOpen _ _).mp h5 h
    · intro hx
      by_contra h
      apply hx
      have h5 : x ∈ X.toSpecΓ ⁻¹ᵁ (PrimeSpectrum.basicOpen a') := (PrimeSpectrum.mem_basicOpen _
        _).mpr h
      rwa [Scheme.toSpecΓ_preimage_basicOpen] at h5
  let pt : ↥(Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
  have hx₀a : x₀.appTop a' = 0 := by
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of k)).hom (x₀.appTop a') = 0 := ha'
    have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1
    exact hinj (h1.trans (map_zero _).symm)
  have hpt : x₀.base pt ∉ X.basicOpen a' := by
    intro h
    have h2 : pt ∈ x₀ ⁻¹ᵁ (X.basicOpen a') := h
    rw [Scheme.preimage_basicOpen] at h2
    change pt ∈ (Spec (CommRingCat.of k)).basicOpen (x₀.appTop a') at h2
    rw [hx₀a, Scheme.basicOpen_zero] at h2
    exact h2
  have hnsurj : ¬ Function.Surjective g.base := by
    intro hsurj
    have : Surjective g := ⟨hsurj⟩
    have hπ : UniversallyClosed π := UniversallyClosed.of_comp_surjective g π
    have hint : IsIntegralHom π :=
      IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨hπ, inferInstance⟩
    have hI : (algebraMap k k[X]).IsIntegral := IsIntegralHom.SpecMap_iff.mp hint
    have : Algebra.IsIntegral k k[X] := ⟨hI⟩
    exact Polynomial.not_finite (Algebra.IsIntegral.finite (R := k) (A := k[X]))
  have hclosed : IsClosed (Set.range g.base) := g.isClosedMap.isClosed_range
  have hirr : IsIrreducible (Set.range g.base) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ X).image _ g.base.hom.continuous.continuousOn
  set 𝔭 := PrimeSpectrum.vanishingIdeal (Set.range g.base) with h𝔭def
  have h𝔭 : 𝔭.IsPrime := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hirr
  have hrange : Set.range g.base = PrimeSpectrum.zeroLocus (𝔭 : Set k[X]) := by
    rw [h𝔭def, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hclosed.closure_eq.symm
  have hne : 𝔭 ≠ ⊥ := by
    intro h
    apply hnsurj
    intro P
    have : P ∈ Set.range g.base := by
      rw [hrange, h, PrimeSpectrum.zeroLocus_bot]
      exact Set.mem_univ _
    exact this
  have hmax : 𝔭.IsMaximal := h𝔭.isMaximal hne
  have hall : ∀ x : X, (g.base x).asIdeal = 𝔭 := by
    intro x
    have hmem : g.base x ∈ PrimeSpectrum.zeroLocus (𝔭 : Set k[X]) := hrange ▸ ⟨x, rfl⟩
    exact (hmax.eq_of_le (g.base x).2.ne_top hmem).symm
  have hTp : Polynomial.X ∈ 𝔭 := by
    rw [← hall (x₀.base pt)]
    exact (hT _).mpr hpt
  have hval : ∀ x : X, x ∉ X.basicOpen a' := fun x => (hT x).mp ((hall x).symm ▸ hTp)
  have hbot : X.basicOpen a' = ⊥ := le_bot_iff.mp fun x hx => (hval x hx).elim
  exact (basicOpen_eq_bot_iff _).mp hbot

theorem AlgebraicGeometry.exists_opens_ι_comp_eq_of_isClosedMap_of_app_bijective_of_isAffineOpen
    {S X Y : Scheme.{u}} (p : X ⟶ S) (hp : IsClosedMap p.base)
    (hO : ∀ U : S.Opens, IsAffineOpen U → Function.Bijective (p.app U).hom)
    (ε : S ⟶ X) (hε : ε ≫ p = 𝟙 S)
    (f : X ⟶ Y) (s : S) (y₀ : Y) (hs : ∀ x : X, p.base x = s → f.base x = y₀) :
    ∃ U : S.Opens, s ∈ U ∧ (p ⁻¹ᵁ U).ι ≫ f = (p ⁻¹ᵁ U).ι ≫ p ≫ ε ≫ f := by
  obtain ⟨V, hV, hy₀V⟩ : ∃ V : Y.Opens, IsAffineOpen V ∧ y₀ ∈ V := by
    obtain ⟨V, hV, hmem, -⟩ := (Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens) (show y₀ ∈ (⊤ :
      Y.Opens) from trivial)
    exact ⟨V, hV, hmem⟩
  have hclosed : IsClosed (p.base '' ((f ⁻¹ᵁ V : Set X)ᶜ)) := hp _ (f ⁻¹ᵁ V).2.isClosed_compl
  let U0 : S.Opens := ⟨(p.base '' ((f ⁻¹ᵁ V : Set X)ᶜ))ᶜ, hclosed.isOpen_compl⟩
  have hsU0 : s ∈ U0 := by
    rintro ⟨x, hx, hxs⟩
    exact hx (show f.base x ∈ V from (hs x hxs).symm ▸ hy₀V)
  obtain ⟨U, hUaff, hsU, hUU0⟩ : ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ U ≤ U0 := by
    obtain ⟨U, hU, hmem, hle⟩ := (Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens) hsU0
    exact ⟨U, hU, hmem, hle⟩
  have hε_base : ∀ u : S, p.base (ε.base u) = u := fun u => by
    change (ε ≫ p).base u = u
    rw [hε]; rfl
  set W : X.Opens := p ⁻¹ᵁ U with hW
  have e₁ : W ≤ f ⁻¹ᵁ V := by
    intro x hx
    by_contra hxV
    exact hUU0 hx ⟨x, hxV, rfl⟩
  have hle : U ≤ (ε ≫ f) ⁻¹ᵁ V := by
    intro u hu
    have : ε.base u ∈ W := by
      change p.base (ε.base u) ∈ U
      rw [hε_base]; exact hu
    exact e₁ this
  have e₂ : W ≤ (p ≫ ε ≫ f) ⁻¹ᵁ V := fun x hx => hle hx
  refine ⟨U, hsU, ?_⟩
  have : IsAffine V := hV
  suffices key : f.appLE V W e₁ = (p ≫ ε ≫ f).appLE V W e₂ by
    have h1 : f.resLE V W e₁ = (p ≫ ε ≫ f).resLE V W e₂ := by
      apply ext_of_isAffine
      change (f.resLE V W e₁).app ⊤ = ((p ≫ ε ≫ f).resLE V W e₂).app ⊤
      rw [Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_app_top, key]
    have h2 := congrArg (· ≫ V.ι) h1
    simp only [Scheme.Hom.resLE_comp_ι] at h2
    exact h2
  let r : Γ(S, U) ⟶ Γ(X, W) := p.app U
  have hr : Function.Bijective r.hom := hO U hUaff
  let t : Γ(X, W) ⟶ Γ(S, ε ⁻¹ᵁ W) := ε.app W
  have heqW : ε ⁻¹ᵁ W = U := by
    change (ε ≫ p) ⁻¹ᵁ U = U
    rw [hε]; rfl
  have hrt : r ≫ t = S.presheaf.map (eqToHom heqW).op := by
    change p.app U ≫ ε.app (p ⁻¹ᵁ U) = _
    rw [← Scheme.Hom.comp_app, Scheme.Hom.congr_app hε U, Scheme.Hom.id_app]
    exact Category.id_comp _
  ext φ₀
  obtain ⟨b, hb⟩ := hr.2 (f.appLE V W e₁ φ₀)
  have hB : (p ≫ ε ≫ f).appLE V W e₂ =
      (ε ≫ f).app V ≫ S.presheaf.map (homOfLE hle).op ≫ r := by
    rw [Scheme.Hom.comp_appLE]
    congr 1
    rw [show r = p.appLE U W le_rfl from Scheme.Hom.app_eq_appLE p, Scheme.Hom.map_appLE]
  have hA : f.appLE V W e₁ ≫ t = (ε ≫ f).appLE V (ε ⁻¹ᵁ W) (by rw [heqW]; exact hle) := by
    change f.appLE V W e₁ ≫ ε.app W = _
    rw [Scheme.Hom.app_eq_appLE ε, Scheme.Hom.appLE_comp_appLE]
  have hC : ((ε ≫ f).app V ≫ S.presheaf.map (homOfLE hle).op) ≫ S.presheaf.map (eqToHom heqW).op =
      (ε ≫ f).appLE V (ε ⁻¹ᵁ W) (by rw [heqW]; exact hle) := by
    rw [Scheme.Hom.app_eq_appLE, Category.assoc, ← Functor.map_comp, Scheme.Hom.appLE_map]
  have hb' : (S.presheaf.map (eqToHom heqW).op) b =
      (S.presheaf.map (eqToHom heqW).op) (((ε ≫ f).app V ≫ S.presheaf.map (homOfLE hle).op) φ₀) :=
        by
    have h1 : (S.presheaf.map (eqToHom heqW).op) b = (r ≫ t) b := by rw [hrt]
    rw [h1, CommRingCat.comp_apply, hb, ← CommRingCat.comp_apply, hA, ← CommRingCat.comp_apply, hC]
  have hinj : Function.Injective (S.presheaf.map (eqToHom heqW).op).hom :=
    (ConcreteCategory.bijective_of_isIso (S.presheaf.map (eqToHom heqW).op)).1
  have hbb := hinj hb'
  rw [← hb, hB, hbb]
  rfl

namespace AlgebraicGeometry
namespace RigidityAux
end AlgebraicGeometry.RigidityAux

theorem AlgebraicGeometry.RigidityAux.bijective_iso_comp_iso_iff {A B C D : CommRingCat.{u}}
    (e : A ⟶ B) (he : Function.Bijective e.hom) (f : B ⟶ C) (e' : C ⟶ D) (he' : Function.Bijective
      e'.hom) :
    Function.Bijective (e ≫ f ≫ e').hom ↔ Function.Bijective f.hom := by
  change Function.Bijective (e'.hom ∘ f.hom ∘ e.hom) ↔ _
  rw [← Function.comp_assoc, Function.Bijective.of_comp_iff _ he, Function.Bijective.of_comp_iff'
    he']

theorem AlgebraicGeometry.RigidityAux.bijective_app_pullback_snd_of_isAffineOpen
    {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of k))
    [CompactSpace X] [QuasiSeparatedSpace X]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (fY : Y ⟶ Spec (CommRingCat.of k)) (V : Y.Opens) (hV : IsAffineOpen V) :
    Function.Bijective ((pullback.snd fX fY).app V).hom := by
  have : IsAffine V := hV
  let q := (pullback.snd fX fY).resLE V ((pullback.snd fX fY) ⁻¹ᵁ V) le_rfl
  have hq : q.appTop = V.topIso.hom ≫ (pullback.snd fX fY).app V ≫ ((pullback.snd fX fY) ⁻¹ᵁ
    V).topIso.inv := by
    change q.app ⊤ = _
    rw [Scheme.Hom.resLE_app_top, ← Scheme.Hom.app_eq_appLE]
  rw [← AlgebraicGeometry.RigidityAux.bijective_iso_comp_iso_iff V.topIso.hom
    (ConcreteCategory.bijective_of_isIso _)
    _ ((pullback.snd fX fY) ⁻¹ᵁ V).topIso.inv (ConcreteCategory.bijective_of_isIso _), ← hq]
  let gV : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of k) := V.ι ≫ fY
  have H1 : IsPullback q (((pullback.snd fX fY) ⁻¹ᵁ V).ι ≫ pullback.fst fX fY) gV fX := by
    have h := (isPullback_morphismRestrict (pullback.snd fX fY) V)
    rw [← Scheme.Hom.resLE_eq_morphismRestrict] at h
    exact h.paste_vert (IsPullback.of_hasPullback fX fY).flip
  let B : CommRingCat.{u} := Γ(V, ⊤)
  let r : k →+* B := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ gV.appTop).hom
  let : Algebra k B := r.toAlgebra
  have hgV : gV = (V : Scheme.{u}).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    rw [Scheme.isoSpec_hom, RingHom.algebraMap_toAlgebra]
    have h1 := Scheme.toSpecΓ_naturality gV
    rw [← SpecMap_ΓSpecIso_hom] at h1
    calc gV = (gV ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom) ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
            rw [Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
      _ = (V : Scheme.{u}).toSpecΓ ≫ Spec.map gV.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of
        k)).inv := by
            rw [h1, Category.assoc]
      _ = (V : Scheme.{u}).toSpecΓ ≫ Spec.map (CommRingCat.ofHom r) := by
            rw [← Spec.map_comp]; rfl
  have H2 : IsPullback (((pullback.snd fX fY) ⁻¹ᵁ V).ι ≫ pullback.fst fX fY)
      (q ≫ (V : Scheme.{u}).isoSpec.hom) fX (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
    refine H1.flip.of_iso (Iso.refl _) (Iso.refl _) (V : Scheme.{u}).isoSpec (Iso.refl _) ?_ ?_ ?_
      ?_
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.id_comp]
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · rw [Iso.refl_hom, Category.comp_id, ← hgV]
  have hC := AlgebraicGeometry.bijective_appTop_pullback_snd_of_bijective_appTop fX hX B
  have e2 : H2.isoPullback.hom ≫ pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k B))) =
      q ≫ (V : Scheme.{u}).isoSpec.hom := H2.isoPullback_hom_snd
  have hj : Function.Bijective (Scheme.Hom.appTop H2.isoPullback.hom).hom :=
    ConcreteCategory.bijective_of_isIso (Scheme.Γ.map H2.isoPullback.hom.op)
  have hiso : Function.Bijective ((Scheme.ΓSpecIso B).inv ≫ Scheme.Hom.appTop (V :
    Scheme.{u}).isoSpec.hom).hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.Γ.map (V : Scheme.{u}).isoSpec.hom.op)).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv)
  have hC' : Function.Bijective ((Scheme.ΓSpecIso B).inv ≫ (q ≫ (V :
    Scheme.{u}).isoSpec.hom).appTop).hom := by
    have h := (AlgebraicGeometry.RigidityAux.bijective_iso_comp_iso_iff (𝟙 _) Function.bijective_id
      ((Scheme.ΓSpecIso B).inv ≫ (pullback.snd fX (Spec.map (CommRingCat.ofHom (algebraMap k
        B)))).appTop)
      (Scheme.Hom.appTop H2.isoPullback.hom) hj).mpr hC
    erw [← e2, Scheme.Hom.comp_appTop]
    simp only [Category.id_comp, Category.assoc] at h
    exact h
  rw [Scheme.Hom.comp_appTop, ← Category.assoc] at hC'
  exact (AlgebraicGeometry.RigidityAux.bijective_iso_comp_iso_iff
    ((Scheme.ΓSpecIso B).inv ≫ Scheme.Hom.appTop (V : Scheme.{u}).isoSpec.hom) hiso q.appTop (𝟙 _)
    Function.bijective_id).mp
    (by simpa only [Category.comp_id, Category.assoc] using hC')

end exists_eq_snd_comp_of_comp_eq_const_of_isProper
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.exists_eq_snd_comp_of_comp_eq_const_of_isProper
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Polynomial
theorem AlgebraicGeometry.exists_eq_snd_comp_of_comp_eq_const_of_isProper
    (k : Type u) [Field k] {X Y Z : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) [IsProper fX] [IsIntegral X]
    (fY : Y ⟶ Spec (CommRingCat.of k)) (hY : ConnectedSpace Y)
    (fZ : Z ⟶ Spec (CommRingCat.of k)) [IsSeparated fZ]
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (y₀ : Spec (CommRingCat.of k) ⟶ Y) (hy₀ : y₀ ≫ fY = 𝟙 _)
    (φ : pullback fX fY ⟶ Z) (_hφ : φ ≫ fZ = pullback.fst fX fY ≫ fX)
    (z₀ : Spec (CommRingCat.of k) ⟶ Z)
    (hconst : pullback.lift (𝟙 X) (fX ≫ y₀)
      (by rw [Category.id_comp, Category.assoc, hy₀, Category.comp_id]) ≫ φ = fX ≫ z₀) :
    φ = pullback.snd fX fY ≫ (pullback.lift (fY ≫ x₀) (𝟙 Y)
      (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp]) ≫ φ) := by
  have hεp : (pullback.lift (fY ≫ x₀) (𝟙 Y)
      (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ≫
      (pullback.snd fX fY) = 𝟙 Y := pullback.lift_snd _ _ _
  have hpc : IsClosedMap (pullback.snd fX fY).base := (pullback.snd fX fY).isClosedMap
  have hpo : IsOpenMap (pullback.snd fX fY).base := (pullback.snd fX fY).isOpenMap
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace fX
  have : QuasiSeparatedSpace X := (quasiSeparated_iff_quasiSeparatedSpace fX).mp inferInstance
  have hXΓ := AlgebraicGeometry.bijective_algebraMap_appTop_of_isProper_of_isIntegral_of_section k
    fX x₀ hx₀
  have hO : ∀ U : Y.Opens, IsAffineOpen U → Function.Bijective ((pullback.snd fX fY).app U).hom :=
    fun U hU =>
    AlgebraicGeometry.RigidityAux.bijective_app_pullback_snd_of_isAffineOpen fX hXΓ fY U hU
  have hloc : ∀ (y : Y) (z : Z), (∀ w : ↥(pullback fX fY), (pullback.snd fX fY).base w = y → φ.base
    w = z) →
      ∃ U : Y.Opens, y ∈ U ∧ ((pullback.snd fX fY) ⁻¹ᵁ U).ι ≫ φ = ((pullback.snd fX fY) ⁻¹ᵁ U).ι ≫
        (pullback.snd fX fY) ≫ (pullback.lift (fY ≫ x₀) (𝟙 Y)
        (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ≫ φ :=
    fun y z h =>
      AlgebraicGeometry.exists_opens_ι_comp_eq_of_isClosedMap_of_app_bijective_of_isAffineOpen
      (pullback.snd fX fY) hpc hO (pullback.lift (fY ≫ x₀) (𝟙 Y)
        (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) hεp φ y z h
  have : Z.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from fZ]
    infer_instance
  let ι := equalizer.ι φ ((pullback.snd fX fY) ≫ (pullback.lift (fY ≫ x₀) (𝟙 Y)
    (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ≫ φ)
  have : IsClosedImmersion ι := inferInstance
  have hEclosed : IsClosed (Set.range ι.base) := ι.isClosedEmbedding.isClosed_range
  let T : Set Y := {y | ∃ U : Y.Opens, y ∈ U ∧ ((pullback.snd fX fY) ⁻¹ᵁ U).ι ≫ φ = ((pullback.snd
    fX fY) ⁻¹ᵁ U).ι ≫ (pullback.snd fX fY) ≫ (pullback.lift (fY ≫ x₀) (𝟙 Y)
    (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ≫ φ}
  have hTopen : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨U, hyU, hU⟩
    exact ⟨U, fun y' hy' => ⟨U, hy', hU⟩, U.2, hyU⟩
  have hT : T = ((pullback.snd fX fY).base '' (Set.range ι.base)ᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨U, hyU, hU⟩ ⟨w, hw, hwy⟩
      apply hw
      have hwU : w ∈ (pullback.snd fX fY) ⁻¹ᵁ U :=
        by change (pullback.snd fX fY).base w ∈ U; rw [hwy]; exact hyU
      refine ⟨(equalizer.lift ((pullback.snd fX fY) ⁻¹ᵁ U).ι hU).base ⟨w, hwU⟩, ?_⟩
      change ((equalizer.lift ((pullback.snd fX fY) ⁻¹ᵁ U).ι hU) ≫ ι).base ⟨w, hwU⟩ = w
      rw [equalizer.lift_ι]
      rfl
    · intro hy
      have hfib : ∀ w : ↥(pullback fX fY), (pullback.snd fX fY).base w = y → φ.base w =
        ((pullback.lift (fY ≫ x₀) (𝟙 Y)
        (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ≫ φ).base y := by
        intro w hwy
        have hwE : w ∈ Set.range ι.base := by
          by_contra hw
          exact hy ⟨w, hw, hwy⟩
        obtain ⟨e, rfl⟩ := hwE
        change (ι ≫ φ).base e = _
        rw [equalizer.condition]
        change ((pullback.lift (fY ≫ x₀) (𝟙 Y)
          (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ≫ φ).base
          ((pullback.snd fX fY).base (ι.base e)) = _
        rw [hwy]
      exact hloc y _ hfib
  have hTclosed : IsClosed T := by
    rw [hT]
    exact (hpo _ hEclosed.isOpen_compl).isClosed_compl
  have hy₀T : T.Nonempty := by
    let pt : ↥(Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
    refine ⟨y₀.base pt, hloc _ (z₀.base pt) fun w hw => ?_⟩
    let sl : X ⟶ pullback fX fY := pullback.lift (𝟙 X) (fX ≫ y₀)
      (by rw [Category.id_comp, Category.assoc, hy₀, Category.comp_id])
    have hw' : w ∈ Set.range sl.base := by
      have hsq : IsPullback sl fX (pullback.snd fX fY) y₀ := by
        refine IsPullback.of_right (h₁₂ := pullback.fst fX fY) (h₂₂ := fY) ?_ (pullback.lift_snd _
          _ _) (IsPullback.of_hasPullback fX fY)
        have e1 : sl ≫ pullback.fst fX fY = 𝟙 X := pullback.lift_fst _ _ _
        rw [e1, hy₀]
        exact IsPullback.id_horiz fX
      have hr : Set.range sl.base = (pullback.snd fX fY).base ⁻¹' Set.range y₀.base := by
        rw [← Scheme.Pullback.range_fst (pullback.snd fX fY) y₀, ← hsq.isoPullback_hom_fst]
        rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          Set.range_eq_univ.mpr (ConcreteCategory.bijective_of_isIso hsq.isoPullback.hom.base).2,
            Set.image_univ]
      rw [hr]
      exact ⟨pt, hw.symm⟩
    obtain ⟨x, rfl⟩ := hw'
    change (sl ≫ φ).base x = _
    rw [hconst]
    change z₀.base (fX.base x) = z₀.base pt
    congr 1
    exact Subsingleton.elim _ _
  have hTuniv : T = Set.univ := by
    have := hY
    exact IsClopen.eq_univ ⟨hTclosed, hTopen⟩ hy₀T
  have hcov : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ((pullback.snd fX fY) ⁻¹ᵁ U).ι ≫ φ = ((pullback.snd
    fX fY) ⁻¹ᵁ U).ι ≫ (pullback.snd fX fY) ≫ (pullback.lift (fY ≫ x₀) (𝟙 Y)
    (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) ≫ φ :=
    fun y => (hTuniv ▸ Set.mem_univ y : y ∈ T)
  choose U hU using hcov
  let 𝒰 := (pullback fX fY).openCoverOfIsOpenCover (fun y : Y => (pullback.snd fX fY) ⁻¹ᵁ U y)
    (IsOpenCover.mk (eq_top_iff.mpr fun w _ => Opens.mem_iSup.mpr ⟨(pullback.snd fX fY).base w, (hU
      _).1⟩))
  exact Scheme.Cover.hom_ext 𝒰 _ _ fun y => (hU y).2
end
end ProofImplementation

end Src_DotTwoChevalleyPort016

section Src_DotTwoNeronPort084

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite

namespace AlgebraicGeometry
namespace HartogsAffine

section Affine

variable {X : Scheme.{u}} [IsAffine X]

noncomputable def pointOfPrime (p : PrimeSpectrum Γ(X, ⊤)) : (⊤ : X.Opens) :=
  ⟨(isAffineOpen_top X).fromSpec.base p, trivial⟩

theorem primeIdealOf_pointOfPrime (p : PrimeSpectrum Γ(X, ⊤)) :
    (isAffineOpen_top X).primeIdealOf (pointOfPrime p) = p := by
  have h := (isAffineOpen_top X).fromSpec_primeIdealOf (pointOfPrime p)
  change (isAffineOpen_top X).fromSpec.base _ = (isAffineOpen_top X).fromSpec.base p at h
  exact (isAffineOpen_top X).fromSpec.isOpenEmbedding.injective h

scoped instance isLocalization_stalk_pointOfPrime (p : PrimeSpectrum Γ(X, ⊤)) :
    IsLocalization.AtPrime (X.presheaf.stalk (pointOfPrime p).1) p.asIdeal := by
  have := (isAffineOpen_top X).isLocalization_stalk (pointOfPrime p)
  rwa [primeIdealOf_pointOfPrime] at this

theorem ringKrullDim_stalk_pointOfPrime (p : PrimeSpectrum Γ(X, ⊤)) :
    ringKrullDim (X.presheaf.stalk (pointOfPrime p).1) = p.asIdeal.height :=
  IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (X.presheaf.stalk (pointOfPrime p).1)

theorem isIntegrallyClosed_sections [IsDomain Γ(X, ⊤)]
    (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) : IsIntegrallyClosed Γ(X, ⊤) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  have := h (pointOfPrime ⟨p, hp.isPrime⟩).1
  have := isLocalization_stalk_pointOfPrime (X := X) ⟨p, hp.isPrime⟩
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk (pointOfPrime ⟨p, hp.isPrime⟩).1)
      (Localization.AtPrime p)).toRingEquiv

end Affine

section Sections

variable {X : Scheme.{u}} [IsIntegral X]

theorem genericPoint_mem_of_ringKrullDim (V : X.Opens) (hV : ∀ x : X, ringKrullDim
  (X.presheaf.stalk x) ≤ 1 → x ∈ V) :
    genericPoint X ∈ V := by
  apply hV
  have : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 := ringKrullDim_eq_zero_of_field
    X.functionField
  rw [this]
  exact zero_le_one

theorem restrict_injective (V : X.Opens) (hV : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈
  V) :
    Function.Injective (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) := by
  intro a b h
  have hξ := genericPoint_mem_of_ringKrullDim V hV
  apply germ_injective_of_isIntegral X (U := ⊤) (genericPoint X) trivial
  have ha := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top : V ≤ ⊤)) (genericPoint X)
    hξ a
  have hb := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top : V ≤ ⊤)) (genericPoint X)
    hξ b
  rw [← ha, ← hb, h]

variable [IsAffine X]

theorem restrict_surjective [IsLocallyNoetherian X] (hX : ∀ x : X, IsIntegrallyClosed
  (X.presheaf.stalk x))
    (V : X.Opens) (hV : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ V) :
    Function.Surjective (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) := by
  intro σ
  have hξ := genericPoint_mem_of_ringKrullDim V hV
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have : IsIntegrallyClosed Γ(X, ⊤) := isIntegrallyClosed_sections hX
  have : IsNoetherianRing Γ(X, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top
    X⟩
  have : IsFractionRing Γ(X, ⊤) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
  let x : X.functionField := X.presheaf.germ V (genericPoint X) hξ σ
  have hx : ∀ (p : Ideal Γ(X, ⊤)) [p.IsPrime], p.height = 1 →
      ∃ r s : Γ(X, ⊤), s ∉ p ∧ x * algebraMap Γ(X, ⊤) X.functionField s = algebraMap Γ(X, ⊤)
        X.functionField r := by
    intro p _ hp
    let y : (⊤ : X.Opens) := pointOfPrime ⟨p, ‹_›⟩
    have := isLocalization_stalk_pointOfPrime (X := X) ⟨p, ‹_›⟩
    have hy : y.1 ∈ V := hV y.1 (by
      rw [show y = pointOfPrime ⟨p, ‹_›⟩ from rfl, ringKrullDim_stalk_pointOfPrime]; exact_mod_cast
        hp.le)
    obtain ⟨⟨r, s⟩, hrs⟩ :=
      IsLocalization.surj (M := p.primeCompl) (S := X.presheaf.stalk y.1) (X.presheaf.germ V y.1 hy
        σ)
    refine ⟨r, s, s.2, ?_⟩
    have hspec : genericPoint X ⤳ y.1 := genericPoint_specializes y.1
    have key := congrArg (X.presheaf.stalkSpecializes hspec) hrs
    simp only [map_mul] at key
    have e1 : X.presheaf.stalkSpecializes hspec (X.presheaf.germ V y.1 hy σ) = x :=
      TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
    have e2 : ∀ t : Γ(X, ⊤), X.presheaf.stalkSpecializes hspec (algebraMap Γ(X, ⊤)
      (X.presheaf.stalk y.1) t) =
        algebraMap Γ(X, ⊤) X.functionField t := by
      intro t
      change X.presheaf.stalkSpecializes hspec (X.presheaf.germ ⊤ y.1 y.2 t) =
        X.presheaf.germ ⊤ (genericPoint X) trivial t
      exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
    rw [e1, e2, e2] at key
    exact key
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_forall_height_eq_one X.functionField
    x hx
  refine ⟨r, ?_⟩
  apply germ_injective_of_isIntegral X (genericPoint X) hξ
  rw [TopCat.Presheaf.germ_res_apply X.presheaf]
  exact hr

theorem appTop_bijective [IsLocallyNoetherian X] (hX : ∀ x : X, IsIntegrallyClosed
  (X.presheaf.stalk x))
    (V : X.Opens) (hV : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ V) :
    Function.Bijective V.ι.appTop := by
  have heq : V.ι ''ᵁ (V.ι ⁻¹ᵁ ⊤) = V := by
    rw [Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top]
  have hV' : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ V.ι ''ᵁ (V.ι ⁻¹ᵁ ⊤) := fun x hx
    => by
    rw [heq]; exact hV x hx
  rw [Scheme.Hom.appTop, Scheme.Opens.ι_app]
  exact ⟨restrict_injective _ hV', restrict_surjective hX _ hV'⟩

theorem existsUnique_extension [IsLocallyNoetherian X] (hX : ∀ x : X, IsIntegrallyClosed
  (X.presheaf.stalk x))
    {Y : Scheme.{u}} [IsAffine Y] (V : X.Opens) (hV : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤
      1 → x ∈ V)
    (v : (V : Scheme.{u}) ⟶ Y) : ∃! φ : X ⟶ Y, V.ι ≫ φ = v := by
  have hb := appTop_bijective hX V hV
  have : Mono V.ι.appTop := ConcreteCategory.mono_of_injective _ hb.1
  have huniq : ∀ φ₁ φ₂ : X ⟶ Y, V.ι ≫ φ₁ = v → V.ι ≫ φ₂ = v → φ₁ = φ₂ := by
    intro φ₁ φ₂ h₁ h₂
    apply ext_of_isAffine
    rw [← cancel_mono V.ι.appTop, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h₁, h₂]
  let ρ : Γ(X, ⊤) ≅ Γ(V, ⊤) := (RingEquiv.ofBijective V.ι.appTop.hom hb).toCommRingCatIso
  have hρ : ρ.hom = V.ι.appTop := rfl
  let ψ : Γ(Y, ⊤) ⟶ Γ(X, ⊤) := v.appTop ≫ ρ.inv
  let φ₀ : X ⟶ Spec Γ(Y, ⊤) := ΓSpec.adjunction.homEquiv X (op Γ(Y, ⊤)) ψ.op
  have hφ₀ : φ₀.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).hom ≫ ψ := ΓSpec_adjunction_homEquiv_eq ψ
  have hext : V.ι ≫ φ₀ ≫ Y.isoSpec.inv = v := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hφ₀, Scheme.isoSpec_hom,
      Scheme.toSpecΓ_appTop,
      Category.assoc, Category.assoc, ← hρ, Iso.inv_hom_id, Category.comp_id]
  exact ⟨φ₀ ≫ Y.isoSpec.inv, hext, fun φ' hφ' => huniq _ _ hφ' hext⟩

end Sections

section LocallyIntegral

open IsLocalization in
theorem exists_isDomain_away {B : Type*} [CommRing B] [IsNoetherianRing B] [IsReduced B]
    (p : Ideal B) [p.IsPrime] (Bp : Type*) [CommRing Bp] [Algebra B Bp] [IsLocalization.AtPrime Bp
      p] [IsDomain Bp] :
    ∃ f : B, f ∉ p ∧ ∀ (C : Type*) [CommRing C] [Algebra B C] [IsLocalization.Away f C], IsDomain C
      := by
  classical
  let e := IsLocalization.AtPrime.orderIsoOfPrime Bp p
  let q₀ : Ideal B := (e ⟨⊥, Ideal.isPrime_bot⟩).1
  have hq₀p : q₀ ≤ p := (e ⟨⊥, Ideal.isPrime_bot⟩).2.2
  have hq₀ : q₀.IsPrime := (e ⟨⊥, Ideal.isPrime_bot⟩).2.1
  have hleast : ∀ q : Ideal B, q.IsPrime → q ≤ p → q₀ ≤ q := by
    intro q hq hqp
    have : e ⟨⊥, Ideal.isPrime_bot⟩ ≤ e (e.symm ⟨q, hq, hqp⟩) :=
      e.monotone (show (⟨⊥, Ideal.isPrime_bot⟩ : {P : Ideal Bp // P.IsPrime}) ≤ e.symm ⟨q, hq, hqp⟩
        from
        (bot_le : (⊥ : Ideal Bp) ≤ (e.symm ⟨q, hq, hqp⟩).1))
    rw [OrderIso.apply_symm_apply] at this
    exact this
  have hpick : ∀ q ∈ minimalPrimes B, q ≠ q₀ → ∃ a ∈ q, a ∉ p := by
    intro q hq hne
    by_contra hcon
    push Not at hcon
    have hqp : q ≤ p := fun a ha => hcon a ha
    have h1 : q₀ ≤ q := hleast q hq.1.1 hqp
    exact hne (le_antisymm (hq.2 ⟨hq₀, bot_le⟩ h1) h1)
  choose! a ha using hpick
  let S : Finset (Ideal B) := (minimalPrimes.finite_of_isNoetherianRing B).toFinset.erase q₀
  let f : B := ∏ q ∈ S, a q
  have hS : ∀ q ∈ S, q ∈ minimalPrimes B ∧ q ≠ q₀ := fun q hq => by
    simpa [S, and_comm] using hq
  have hfp : f ∉ p := by
    rw [Ideal.IsPrime.prod_mem_iff]
    push Not
    exact fun q hq => (ha q (hS q hq).1 (hS q hq).2).2
  have hfq : ∀ q ∈ minimalPrimes B, q ≠ q₀ → f ∈ q := by
    intro q hq hne
    have hqS : q ∈ S := by simp [S, hq, hne]
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a hqS
    rw [show f = a q * c from hc]
    exact Ideal.mul_mem_right _ _ (ha q hq hne).1
  have hkill : ∀ b : B, algebraMap B Bp b = 0 → f * b = 0 := by
    intro b hb
    obtain ⟨⟨s, hs⟩, hsb⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl Bp b).mp hb
    have hbq₀ : b ∈ q₀ := by
      have : s * b ∈ q₀ := by rw [hsb]; exact q₀.zero_mem
      exact (hq₀.mem_or_mem this).resolve_left fun h => hs (hq₀p h)
    have hmem : ∀ q ∈ minimalPrimes B, f * b ∈ q := by
      intro q hq
      by_cases hne : q = q₀
      · subst hne; exact Ideal.mul_mem_left _ _ hbq₀
      · exact Ideal.mul_mem_right _ _ (hfq q hq hne)
    have hnil : f * b ∈ nilradical B := by
      rw [nilradical, ← Ideal.sInf_minimalPrimes]
      exact Ideal.mem_sInf.mpr fun q hq => hmem q hq
    simpa [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot] using hnil
  refine ⟨f, hfp, fun C _ _ _ => ?_⟩
  have hunit : ∀ y : Submonoid.powers f, IsUnit (algebraMap B Bp y) := by
    rintro ⟨y, n, rfl⟩
    apply IsLocalization.map_units Bp (⟨f ^ n, ?_⟩ : p.primeCompl)
    exact fun h => hfp (Ideal.IsPrime.mem_of_pow_mem ‹_› n h)
  let φ : C →+* Bp := IsLocalization.lift (M := Submonoid.powers f) hunit
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) z
    rw [IsLocalization.lift_mk', Units.mul_left_eq_zero] at hz
    have hfb := hkill b hz
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨f, 1, pow_one f⟩, hfb⟩
  have : Nontrivial C := ⟨⟨0, 1, fun h => zero_ne_one (α := Bp) (by simpa using congrArg φ h)⟩⟩
  have : NoZeroDivisors C := Function.Injective.noZeroDivisors φ hinj (map_zero φ) (fun x y =>
    map_mul φ x y)
  exact NoZeroDivisors.to_isDomain C

end LocallyIntegral

section Wrapper

variable {T : Scheme.{u}} [IsLocallyNoetherian T]

theorem exists_isIntegral_affineOpen (hT : ∀ x : T, IsDomain (T.presheaf.stalk x)) (x : T) :
    ∃ U : T.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsIntegral (U : Scheme.{u}) := by
  obtain ⟨U₀, hU₀, hxU₀, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ x)
  have : IsNoetherianRing Γ(T, U₀) := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  have : ∀ y : T, IsReduced (T.presheaf.stalk y) := fun y => inferInstance
  have : IsReduced T := isReduced_of_isReduced_stalk T
  obtain ⟨x', hx'⟩ : ∃ x' : U₀, x'.1 = x := ⟨⟨x, hxU₀⟩, rfl⟩
  have := hU₀.isLocalization_stalk x'
  have : IsDomain (T.presheaf.stalk x'.1) := hT x'.1
  obtain ⟨f, hfp, hdom⟩ := exists_isDomain_away (hU₀.primeIdealOf x').asIdeal (T.presheaf.stalk
    x'.1)
  have hxf : x ∈ T.basicOpen f := by
    have h1 : hU₀.primeIdealOf x' ∈ hU₀.fromSpec ⁻¹ᵁ T.basicOpen f := by
      rw [hU₀.fromSpec_preimage_basicOpen]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr hfp
    have h2 : hU₀.fromSpec.base (hU₀.primeIdealOf x') ∈ T.basicOpen f := h1
    rwa [hU₀.fromSpec_primeIdealOf, hx'] at h2
  refine ⟨T.basicOpen f, hxf, hU₀.basicOpen f, ?_⟩
  · have : IsAffine (T.basicOpen f : Scheme.{u}) := hU₀.basicOpen f
    have : Nonempty (T.basicOpen f : Scheme.{u}) := ⟨⟨x, hxf⟩⟩
    have := hU₀.isLocalization_basicOpen f
    have : IsDomain Γ(T, T.basicOpen f) := hdom _
    have : IsDomain Γ(T.basicOpen f, ⊤) :=
      MulEquiv.isDomain Γ(T, T.basicOpen f) (T.basicOpen
        f).topIso.commRingCatIsoToRingEquiv.toMulEquiv
    exact isIntegral_of_isAffine_of_isDomain _

end Wrapper

section Glue

variable {T : Scheme.{u}}

theorem hyp_restrict (hT : ∀ x : T, IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed
  (T.presheaf.stalk x))
    (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V) (U : T.Opens) :
    (∀ y : (U : Scheme.{u}), IsIntegrallyClosed ((U : Scheme.{u}).presheaf.stalk y)) ∧
    (∀ y : (U : Scheme.{u}), ringKrullDim ((U : Scheme.{u}).presheaf.stalk y) ≤ 1 → y ∈ U.ι ⁻¹ᵁ V)
      := by
  constructor
  · intro y
    have := (hT y.1).2
    exact IsIntegrallyClosed.of_equiv (U.stalkIso y).commRingCatIsoToRingEquiv.symm
  · intro y hy
    change U.ι.base y ∈ V
    exact hV y.1 ((ringKrullDim_eq_of_ringEquiv
      (U.stalkIso y).commRingCatIsoToRingEquiv).symm.trans_le hy)

theorem exists_piece [IsLocallyNoetherian T]
    (hT : ∀ x : T, IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed (T.presheaf.stalk x))
    {Y : Scheme.{u}} [IsAffine Y] (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤
      1 → x ∈ V)
    (v : (V : Scheme.{u}) ⟶ Y) (U : T.Opens) (hU : IsAffineOpen U) [IsIntegral (U : Scheme.{u})] :
    ∃! φ : (U : Scheme.{u}) ⟶ Y, (U.ι ⁻¹ᵁ V).ι ≫ φ = U.ι.resLE V (U.ι ⁻¹ᵁ V) le_rfl ≫ v := by
  have : IsAffine (U : Scheme.{u}) := hU
  have : IsLocallyNoetherian (U : Scheme.{u}) := isLocallyNoetherian_of_isOpenImmersion U.ι
  exact existsUnique_extension (hyp_restrict hT V hV U).1 (U.ι ⁻¹ᵁ V) (hyp_restrict hT V hV U).2 _

theorem ext_of_agree {P Y : Scheme.{u}} [IsIntegral P] [IsAffine Y] (W : P.Opens) (hW : (W : Set
  P).Nonempty)
    (g₁ g₂ : P ⟶ Y) (h : W.ι ≫ g₁ = W.ι ≫ g₂) : g₁ = g₂ := by
  have : IsDominant W.ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    exact W.2.dense hW
  exact ext_of_isDominant W.ι h

end Glue

section Main

theorem hartogs {T Y : Scheme.{u}} [IsLocallyNoetherian T]
    (hT : ∀ x : T, IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed (T.presheaf.stalk x))
    [IsAffine Y] (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : (V : Scheme.{u}) ⟶ Y) : ∃! φ : T ⟶ Y, V.ι ≫ φ = v := by
  classical
  let I := {U : T.Opens // IsAffineOpen U ∧ IsIntegral (U : Scheme.{u})}
  let U : I → T.Opens := fun i => i.1
  have hcov : TopologicalSpace.IsOpenCover U := by
    refine .mk (top_le_iff.mp fun x _ => ?_)
    obtain ⟨W, hxW, hW, hint⟩ := exists_isIntegral_affineOpen (fun x => (hT x).1) x
    exact Opens.mem_iSup.mpr ⟨⟨W, hW, hint⟩, hxW⟩
  let 𝒰 : T.OpenCover := T.openCoverOfIsOpenCover U hcov
  have hpiece : ∀ i : I, ∃! φ : (U i : Scheme.{u}) ⟶ Y,
      ((U i).ι ⁻¹ᵁ V).ι ≫ φ = (U i).ι.resLE V ((U i).ι ⁻¹ᵁ V) le_rfl ≫ v := fun i => by
    have := i.2.2
    exact exists_piece hT V hV v (U i) i.2.1
  choose φ hφ using fun i => (hpiece i).exists
  have hrestr : ∀ (ψ : T ⟶ Y), V.ι ≫ ψ = v → ∀ i : I,
      ((U i).ι ⁻¹ᵁ V).ι ≫ ((U i).ι ≫ ψ) = (U i).ι.resLE V ((U i).ι ⁻¹ᵁ V) le_rfl ≫ v := by
    intro ψ hψ i
    rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι _ le_rfl, Category.assoc, hψ]
  have huniq : ∀ ψ₁ ψ₂ : T ⟶ Y, V.ι ≫ ψ₁ = v → V.ι ≫ ψ₂ = v → ψ₁ = ψ₂ := by
    intro ψ₁ ψ₂ h₁ h₂
    apply Scheme.Cover.hom_ext 𝒰
    intro i
    change (U i).ι ≫ ψ₁ = (U i).ι ≫ ψ₂
    exact (hpiece i).unique (hrestr ψ₁ h₁ i) (hrestr ψ₂ h₂ i)
  have hcompat : ∀ i j : I, pullback.fst (𝒰.f i) (𝒰.f j) ≫ φ i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ φ j
    := by
    intro i j
    change pullback.fst (U i).ι (U j).ι ≫ φ i = pullback.snd (U i).ι (U j).ι ≫ φ j
    rcases isEmpty_or_nonempty ↥(pullback (U i).ι (U j).ι) with hP | hP
    · exact (isInitialOfIsEmpty (X := pullback (U i).ι (U j).ι)).hom_ext _ _
    have := i.2.2
    have := j.2.2
    have : IsIntegral (pullback (U i).ι (U j).ι) := isIntegral_of_isOpenImmersion (pullback.fst (U
      i).ι (U j).ι)
    let W : (pullback (U i).ι (U j).ι).Opens := pullback.fst (U i).ι (U j).ι ⁻¹ᵁ ((U i).ι ⁻¹ᵁ V)
    have hWj : W ≤ pullback.snd (U i).ι (U j).ι ⁻¹ᵁ ((U j).ι ⁻¹ᵁ V) := by
      change pullback.fst (U i).ι (U j).ι ⁻¹ᵁ ((U i).ι ⁻¹ᵁ V) ≤ _
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition]
    have hW : (W : Set ↥(pullback (U i).ι (U j).ι)).Nonempty := by
      let P := pullback (U i).ι (U j).ι
      refine ⟨genericPoint P, ?_⟩
      let g := pullback.fst (U i).ι (U j).ι ≫ (U i).ι
      change genericPoint P ∈ pullback.fst (U i).ι (U j).ι ⁻¹ᵁ ((U i).ι ⁻¹ᵁ V)
      rw [← Scheme.Hom.comp_preimage]
      change g (genericPoint P) ∈ V
      apply hV
      have e : T.presheaf.stalk (g (genericPoint P)) ≃+* P.presheaf.stalk (genericPoint P) :=
        (asIso (g.stalkMap (genericPoint P))).commRingCatIsoToRingEquiv
      rw [ringKrullDim_eq_of_ringEquiv e]
      have : ringKrullDim (P.presheaf.stalk (genericPoint P)) = 0 := ringKrullDim_eq_zero_of_field
        P.functionField
      rw [this]
      exact zero_le_one
    have l : W.ι ≫ pullback.fst (U i).ι (U j).ι ≫ φ i =
        (pullback.fst (U i).ι (U j).ι).resLE ((U i).ι ⁻¹ᵁ V) W le_rfl ≫
          (U i).ι.resLE V ((U i).ι ⁻¹ᵁ V) le_rfl ≫ v := by
      rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι _ le_rfl, Category.assoc, hφ i]
    have r : W.ι ≫ pullback.snd (U i).ι (U j).ι ≫ φ j =
        (pullback.snd (U i).ι (U j).ι).resLE ((U j).ι ⁻¹ᵁ V) W hWj ≫
          (U j).ι.resLE V ((U j).ι ⁻¹ᵁ V) le_rfl ≫ v := by
      rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι _ hWj, Category.assoc, hφ j]
    have m : (pullback.fst (U i).ι (U j).ι).resLE ((U i).ι ⁻¹ᵁ V) W le_rfl ≫
          (U i).ι.resLE V ((U i).ι ⁻¹ᵁ V) le_rfl =
        (pullback.snd (U i).ι (U j).ι).resLE ((U j).ι ⁻¹ᵁ V) W hWj ≫
          (U j).ι.resLE V ((U j).ι ⁻¹ᵁ V) le_rfl := by
      rw [← cancel_mono V.ι]
      simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc]
      rw [pullback.condition]
    apply ext_of_agree W hW
    rw [l, r, ← Category.assoc, m, Category.assoc]
  have hglue : V.ι ≫ 𝒰.glueMorphisms φ hcompat = v := by
    have hVcov : TopologicalSpace.IsOpenCover (fun i : I => V.ι ⁻¹ᵁ U i) := by
      refine .mk ?_
      rw [← Scheme.Hom.preimage_iSup, hcov.iSup_eq_top]
      exact Opens.map_top _
    apply Scheme.Cover.hom_ext ((V : Scheme.{u}).openCoverOfIsOpenCover _ hVcov)
    change ∀ i : I, (V.ι ⁻¹ᵁ U i).ι ≫ V.ι ≫ 𝒰.glueMorphisms φ hcompat =
      (V.ι ⁻¹ᵁ U i).ι ≫ v
    intro i
    let κ := V.ι.resLE (U i) (V.ι ⁻¹ᵁ U i) le_rfl
    have hκ : κ ≫ (U i).ι = (V.ι ⁻¹ᵁ U i).ι ≫ V.ι := Scheme.Hom.resLE_comp_ι _ _
    have hrange : Set.range κ ⊆ Set.range ((U i).ι ⁻¹ᵁ V).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      change (U i).ι (κ y) ∈ V
      rw [← Scheme.Hom.comp_apply, hκ, Scheme.Hom.comp_apply]
      exact ((V.ι ⁻¹ᵁ U i).ι y).2
    let g := IsOpenImmersion.lift ((U i).ι ⁻¹ᵁ V).ι κ hrange
    have hg : g ≫ ((U i).ι ⁻¹ᵁ V).ι = κ := IsOpenImmersion.lift_fac _ _ _
    have hg' : g ≫ (U i).ι.resLE V ((U i).ι ⁻¹ᵁ V) le_rfl = (V.ι ⁻¹ᵁ U i).ι := by
      rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hg, hκ]
    have hιg : (U i).ι ≫ 𝒰.glueMorphisms φ hcompat = φ i := by
      exact 𝒰.ι_glueMorphisms φ hcompat i
    calc (V.ι ⁻¹ᵁ U i).ι ≫ V.ι ≫ 𝒰.glueMorphisms φ hcompat
        = κ ≫ (U i).ι ≫ 𝒰.glueMorphisms φ hcompat := by rw [← Category.assoc, ← hκ, Category.assoc]
      _ = κ ≫ φ i := by rw [hιg]
      _ = g ≫ ((U i).ι ⁻¹ᵁ V).ι ≫ φ i := by rw [← Category.assoc, hg]
      _ = g ≫ (U i).ι.resLE V ((U i).ι ⁻¹ᵁ V) le_rfl ≫ v := by rw [hφ i]
      _ = (V.ι ⁻¹ᵁ U i).ι ≫ v := by rw [← Category.assoc, hg']
  exact ⟨𝒰.glueMorphisms φ hcompat, hglue, fun ψ hψ => huniq _ _ hψ hglue⟩

end Main

end AlgebraicGeometry.HartogsAffine

end existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace
open Opposite
theorem AlgebraicGeometry.existsUnique_extension_to_affine_of_isIntegrallyClosed_stalk
    {T Y : Scheme.{u}} [IsLocallyNoetherian T]
    (hT : ∀ x : T, IsDomain (T.presheaf.stalk x) ∧ IsIntegrallyClosed (T.presheaf.stalk x))
    [IsAffine Y] (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : (V : Scheme.{u}) ⟶ Y) :
    ∃! φ : T ⟶ Y, V.ι ≫ φ = v :=
  AlgebraicGeometry.HartogsAffine.hartogs hT V hV v
end
end ProofImplementation

end Src_DotTwoNeronPort084

section Src_DotTwoNeronPort104

namespace AlgebraicGeometry

universe u
open CategoryTheory

theorem isFiniteLocalAtTarget :
    IsZariskiLocalAtTarget (@IsFinite : CategoryTheory.MorphismProperty Scheme.{u}) := by
  have hAffine : HasAffineProperty
      (@IsFinite : CategoryTheory.MorphismProperty Scheme.{u}) (affineAnd RingHom.Finite) :=
    (HasAffineProperty.affineAnd_iff
      (@IsFinite : CategoryTheory.MorphismProperty Scheme.{u})
      RingHom.finite_respectsIso RingHom.finite_localizationPreserves.away
      RingHom.finite_ofLocalizationSpan).mpr
        (fun {X Y : Scheme.{u}} (f : X ⟶ Y) => isFinite_iff f)
  exact (HasAffineProperty.iff.mp hAffine).1

end AlgebraicGeometry

section

namespace AlgebraicGeometry.IsAffineOpen

universe u

open CategoryTheory AlgebraicGeometry

theorem isLocalization_primeCompl_of_isPreimmersion_of_forall_specializes
    {X : Scheme.{u}} [IsReduced X] {V : X.Opens} (hV : IsAffineOpen V)
    (x : X) (hxV : x ∈ V) (hmax : ∀ y : X, y ⤳ x → y = x)
    (F : Type u) [Field F] (φ : Spec (CommRingCat.of F) ⟶ X) [IsPreimmersion φ]
    (hφx : φ.base (IsLocalRing.closedPoint F) = x)
    [Algebra Γ(X, V) F]
    (hφ : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F)) ≫ hV.fromSpec = φ) :
    IsLocalization (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl F := by
  classical
  have hpt : hV.fromSpec.base
      ((Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F))).base
        (IsLocalRing.closedPoint F)) = x := by
    rw [← hφx, ← hφ]; rfl
  have h𝔭 : hV.primeIdealOf ⟨x, hxV⟩ =
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F))).base (IsLocalRing.closedPoint F) := by
    apply hV.fromSpec.isOpenEmbedding.injective
    rw [hpt]
    exact hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have hmem : ∀ s : Γ(X, V),
      s ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal ↔ algebraMap Γ(X, V) F s = 0 := by
    intro s
    rw [h𝔭]
    change algebraMap Γ(X, V) F s ∈ IsLocalRing.maximalIdeal F ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
  have : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F)) ≫ hV.fromSpec) := by
    rw [hφ]; infer_instance
  have hpre : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) F))) :=
    IsPreimmersion.of_comp _ hV.fromSpec
  have hsos : (algebraMap Γ(X, V) F).SurjectiveOnStalks :=
    ((IsPreimmersion.SpecMap_iff _).mp hpre).2
  set 𝔭 := hV.primeIdealOf ⟨x, hxV⟩ with h𝔭def
  have hkill : ∀ d ∈ 𝔭.asIdeal, ∃ c : 𝔭.asIdeal.primeCompl, (c : Γ(X, V)) * d = 0 := by
    intro d hd
    set L := Localization.AtPrime 𝔭.asIdeal with hL
    have huniq : ∀ Q : Ideal L, Q.IsPrime → Q = IsLocalRing.maximalIdeal L := by
      intro Q hQ
      let q : PrimeSpectrum Γ(X, V) := ⟨Q.comap (algebraMap Γ(X, V) L), Ideal.IsPrime.comap _⟩
      have hq𝔭 : q ≤ 𝔭 := by
        intro s hs
        by_contra hs'
        have hu : IsUnit (algebraMap Γ(X, V) L s) :=
          IsLocalization.map_units L (⟨s, hs'⟩ : 𝔭.asIdeal.primeCompl)
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hs hu)
      have hfx : hV.fromSpec.base 𝔭 = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
      have hspec : hV.fromSpec.base q ⤳ x := by
        rw [← hfx]
        exact ((PrimeSpectrum.le_iff_specializes q 𝔭).mp hq𝔭).map hV.fromSpec.base.hom.continuous
      have hqx : q = 𝔭 := by
        apply hV.fromSpec.isOpenEmbedding.injective
        rw [hmax _ hspec, hfx]
      apply le_antisymm (IsLocalRing.le_maximalIdeal hQ.ne_top)
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro s hs
      have hs' : s ∈ q.asIdeal := by rw [hqx]; exact hs
      exact hs'
    have hmax0 : IsLocalRing.maximalIdeal L = ⊥ := by
      rw [eq_bot_iff]
      intro m hm
      have : m ∈ nilradical L := by
        rw [nilradical_eq_sInf, Submodule.mem_sInf]
        intro J hJ
        rw [huniq J hJ]; exact hm
      rw [mem_nilradical] at this
      exact this.eq_zero
    have : algebraMap Γ(X, V) L d = 0 := by
      rw [← Ideal.mem_bot, ← hmax0, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hd
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff 𝔭.asIdeal.primeCompl L d).mp this
    exact ⟨c, hc⟩
  constructor; constructor
  · rintro ⟨s, hs⟩
    rw [isUnit_iff_ne_zero]
    exact fun h => hs ((hmem s).mpr h)
  · intro z
    obtain ⟨a, r, c, hc, hr, e⟩ :=
      (RingHom.surjectiveOnStalks_iff_forall_maximal'.mp hsos) ⊥ Ideal.bot_isMaximal z
    have hc0 : c ≠ 0 := fun h => hc (h ▸ Submodule.zero_mem _)
    have hr𝔭 : r ∉ 𝔭.asIdeal := fun h => hr (by rw [(hmem r).mp h]; exact Submodule.zero_mem _)
    refine ⟨(a, ⟨r, hr𝔭⟩), ?_⟩
    change z * algebraMap Γ(X, V) F r = algebraMap Γ(X, V) F a
    have e' : c * (algebraMap Γ(X, V) F r * z) = c * algebraMap Γ(X, V) F a := by
      rwa [mul_assoc] at e
    have e'' := mul_left_cancel₀ hc0 e'
    rw [mul_comm]; exact e''
  · intro a b hab
    have : a - b ∈ 𝔭.asIdeal := by rw [hmem, map_sub, hab, sub_self]
    obtain ⟨c, hc⟩ := hkill _ this
    refine ⟨c, ?_⟩
    rw [← sub_eq_zero, ← mul_sub, hc]

end AlgebraicGeometry.IsAffineOpen
end

section

namespace SchemeTheory.NOSProofs.AffineNeighborhoods.FiniteSets

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AffinePoints

open SchemeTheory.Descent.InvariantAffineNeighborhoods.InvariantNeighborhoods in
lemma not_mem_primeIdealOf_iff {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) {x : X} (hx : x ∈ V)
    (r : Γ(X, V)) : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔ x ∈ X.basicOpen r := by
  exact (mem_basicOpen_iff_notMem hV r hx).symm

end AffinePoints

end SchemeTheory.NOSProofs.AffineNeighborhoods.FiniteSets

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits
open SchemeTheory.NOSProofs.AffineNeighborhoods.FiniteSets.AffinePoints in
theorem exists_isAffineOpen_subset_of_finite_of_isAffine
    {X : Scheme.{u}} [IsAffine X] (V : X.Opens) (F : Set V.toScheme) (hF : F.Finite) :
    ∃ W : (V.toScheme).Opens, IsAffineOpen W ∧ F ⊆ (W : Set V.toScheme) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨⊥, isAffineOpen_bot _, Set.empty_subset _⟩
  have hT : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  have key : ∀ (x : X) (r : Γ(X, ⊤)),
      r ∉ (hT.primeIdealOf ⟨x, trivial⟩).asIdeal ↔ x ∈ X.basicOpen r :=
    fun x r => not_mem_primeIdealOf_iff hT trivial r
  have hg : ∀ v : V.toScheme, ∃ r : Γ(X, ⊤), X.basicOpen r ≤ V ∧ v.1 ∈ X.basicOpen r :=
    fun v => hT.exists_basicOpen_le ⟨v.1, v.2⟩ trivial
  choose g hgV hgv using hg
  let I : Ideal Γ(X, ⊤) := Ideal.span (Set.range g)
  have hIV : ∀ r ∈ I, X.basicOpen r ≤ V := by
    intro r hr x hx
    by_contra hxV
    have : I ≤ (hT.primeIdealOf ⟨x, trivial⟩).asIdeal := by
      apply Ideal.span_le.mpr
      rintro _ ⟨v, rfl⟩
      by_contra h
      exact hxV (hgV v ((key x (g v)).mp h))
    exact (key x r).mpr hx (this hr)
  have havoid : ¬ ((I : Set Γ(X, ⊤)) ⊆ ⋃ v ∈ (hF.toFinset : Set V.toScheme),
      ((hT.primeIdealOf ⟨v.1, trivial⟩).asIdeal : Set Γ(X, ⊤))) := by
    rw [Ideal.subset_union_prime v₀ v₀ (fun v _ _ _ => (hT.primeIdealOf ⟨v.1, trivial⟩).isPrime)]
    rintro ⟨v, -, hle⟩
    exact (key v.1 (g v)).mpr (hgv v) (hle (Ideal.subset_span ⟨v, rfl⟩))
  rw [Set.not_subset] at havoid
  obtain ⟨r, hrI, hr⟩ := havoid
  refine ⟨V.ι ⁻¹ᵁ X.basicOpen r, ?_, ?_⟩
  · rw [← V.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr (hIV r hrI)]
    exact hT.basicOpen r
  · intro v hv
    change v.1 ∈ X.basicOpen r
    exact (key v.1 r).mp (fun h =>
      hr (Set.mem_biUnion (Finset.mem_coe.mpr (hF.mem_toFinset.mpr hv)) h))

end AlgebraicGeometry
end

section

namespace SchemeTheory.NOSProofs.AffineNeighborhoods.FiniteFlatDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KernelRelation

variable {X Y : Scheme.{u}} (p : X ⟶ Y)

theorem rel_iff {T : Scheme.{u}} (x y : T ⟶ X) :
    (∃ φ : T ⟶ pullback p p, φ ≫ pullback.fst p p = x ∧ φ ≫ pullback.snd p p = y) ↔
      x ≫ p = y ≫ p := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    rw [Category.assoc, Category.assoc, pullback.condition]
  · intro h
    exact ⟨pullback.lift x y h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

theorem hequiv (T : Scheme.{u}) :
    Equivalence fun x y : T ⟶ X =>
      ∃ φ : T ⟶ pullback p p, φ ≫ pullback.fst p p = x ∧ φ ≫ pullback.snd p p = y := by
  constructor
  · intro x
    exact (rel_iff p x x).2 rfl
  · intro x y h
    exact (rel_iff p y x).2 ((rel_iff p x y).1 h).symm
  · intro x y z h h'
    exact (rel_iff p x z).2 (((rel_iff p x y).1 h).trans ((rel_iff p y z).1 h'))

end KernelRelation

end SchemeTheory.NOSProofs.AffineNeighborhoods.FiniteFlatDescent

namespace AlgebraicGeometry

universe u
open CategoryTheory CategoryTheory.Limits
open SchemeTheory.NOSProofs.AffineNeighborhoods.FiniteFlatDescent.KernelRelation in
theorem exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective
    {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p]
    [LocallyOfFinitePresentation p] [Surjective p]
    (S : Finset Y) (W : X.Opens) (hW : IsAffineOpen W) (hSW : ∀ x : X, p.base x ∈ S → x ∈ W) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ ∀ y ∈ S, y ∈ V := by
  classical
  have hfin : (p.base ⁻¹' (S : Set Y)).Finite := p.finite_preimage S.finite_toSet
  obtain ⟨W', hW'aff, hSW', -, hinv⟩ :=
    Scheme.exists_invariant_isAffineOpen_of_finite_of_finiteLocallyFree_equivalenceRelation
      (pullback.fst p p) (pullback.snd p p) (hequiv p) hfin hW (fun x hx r hr => by
        apply hSW
        have hc : p.base ((pullback.snd p p).base r) = p.base ((pullback.fst p p).base r) := by
          change (pullback.snd p p ≫ p).base r = (pullback.fst p p ≫ p).base r
          rw [pullback.condition]
        rw [hc]
        have hr' : (pullback.fst p p).base r = x := hr
        rw [hr']
        exact hx)
  obtain ⟨V, hV, hpV⟩ :=
    Scheme.exists_isAffineOpen_preimage_eq_of_invariant
      (pullback.fst p p) (pullback.snd p p)
      (fun _ _ h₁ h₂ => pullback.hom_ext h₁ h₂) (hequiv p) p pullback.condition
      (IsPullback.of_hasPullback p p)
      W' hW'aff hinv
  refine ⟨V, hV, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := p.surjective y
  have hx : x ∈ (W' : Set X) := hSW' (show x ∈ p.base ⁻¹' (S : Set Y) from hy)
  have hx' : x ∈ p ⁻¹ᵁ V := by rw [hpV]; exact hx
  exact hx'

end AlgebraicGeometry
end

section

namespace SchemeTheory.NOSProofs.AffineNeighborhoods.GenericFiniteness

universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry

theorem isFinite_ι_of_isClosed {X : Scheme.{u}} (W : X.Opens)
    (hW : IsClosed (W : Set X)) : IsFinite W.ι := by
  have : IsClosedImmersion W.ι :=
    IsClosedImmersion.of_isPreimmersion W.ι (by rw [Scheme.Opens.range_ι]; exact hW)
  infer_instance
theorem IsFinite.of_forall_isClosed_of_iSup_eq_top {X Y : Scheme.{u}}
    (f : X ⟶ Y) {n : ℕ} (U : Fin n → X.Opens)
    (hU : ⨆ i, U i = ⊤) (hcl : ∀ i, IsClosed ((U i : Set X))) (hfin : ∀ i, IsFinite ((U i).ι ≫ f)) :
    IsFinite f := by
  induction n generalizing X with
  | zero =>
    have : IsEmpty X := ⟨fun x => by
      have hx : x ∈ (⊤ : X.Opens) := trivial
      rw [← hU, TopologicalSpace.Opens.mem_iSup] at hx
      obtain ⟨i, -⟩ := hx
      exact Fin.elim0 i⟩
    infer_instance
  | succ n ih =>
    let V : X.Opens := U 0
    let W : X.Opens := ⟨(V : Set X)ᶜ, (hcl 0).isOpen_compl⟩
    have hWcl : IsClosed (W : Set X) := by
      change IsClosed (V : Set X)ᶜ
      exact (U 0).2.isClosed_compl
    have hVW : IsCompl V.ι.opensRange W.ι.opensRange := by
      rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
      refine IsCompl.of_eq ?_ ?_
      · apply TopologicalSpace.Opens.ext
        rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot]
        exact Set.inter_compl_self _
      · apply TopologicalSpace.Opens.ext
        rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
        exact Set.union_compl_self _
    obtain ⟨hc⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl V.ι W.ι hVW
    have hV : IsFinite (V.ι ≫ f) := hfin 0
    have hW : IsFinite (W.ι ≫ f) := by
      have : IsFinite W.ι := isFinite_ι_of_isClosed W hWcl
      refine ih (W.ι ≫ f) (fun i => W.ι ⁻¹ᵁ U i.succ) ?_ ?_ ?_
      · refine top_le_iff.mp fun w _ => ?_
        have hw : W.ι.base w ∈ (⊤ : X.Opens) := trivial
        rw [← hU, TopologicalSpace.Opens.mem_iSup] at hw
        obtain ⟨i, hi⟩ := hw
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exfalso
          have : W.ι.base w ∈ (W : Set X) := by rw [← Scheme.Opens.range_ι W]; exact ⟨w, rfl⟩
          exact this hi
        · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hi⟩
      · intro i
        exact (hcl i.succ).preimage W.ι.continuous
      · intro i
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
        have := hfin i.succ
        infer_instance
    let e := hc.coconePointUniqueUpToIso (coprodIsCoprod (V : Scheme.{u}) (W : Scheme.{u}))
    have hVι : V.ι ≫ e.hom = coprod.inl := by
      exact hc.comp_coconePointUniqueUpToIso_hom
        (coprodIsCoprod (V : Scheme.{u}) (W : Scheme.{u})) ⟨WalkingPair.left⟩
    have hWι : W.ι ≫ e.hom = coprod.inr := by
      exact hc.comp_coconePointUniqueUpToIso_hom
        (coprodIsCoprod (V : Scheme.{u}) (W : Scheme.{u})) ⟨WalkingPair.right⟩
    have hdesc : e.inv ≫ f = coprod.desc (V.ι ≫ f) (W.ι ≫ f) := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc, ← hVι]; erw [Category.assoc, e.hom_inv_id_assoc]
      · rw [coprod.inr_desc, ← hWι]; erw [Category.assoc, e.hom_inv_id_assoc]
    have h1 : IsFinite (coprod.desc (V.ι ≫ f) (W.ι ≫ f)) := inferInstance
    have h2 : IsFinite (e.hom : X ⟶ (V : Scheme.{u}) ⨿ (W : Scheme.{u})) := inferInstance
    have h3 : IsFinite ((e.hom : X ⟶ (V : Scheme.{u}) ⨿ (W : Scheme.{u})) ≫
        coprod.desc (V.ι ≫ f) (W.ι ≫ f)) :=
      MorphismProperty.comp_mem @IsFinite _ _ h2 h1
    rw [← hdesc, e.hom_inv_id_assoc] at h3
    exact h3
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
namespace AffineCharts
open AlgebraicGeometry

theorem exists_isFinite_restrict_chart {R : Type u} [CommRing R] {A : CommRingCat.{u}}
    (φ : CommRingCat.of R ⟶ A) (hft : φ.hom.FiniteType) (hqf : φ.hom.QuasiFinite)
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ ∀ s : R, IsFinite (Spec.map φ ∣_ PrimeSpectrum.basicOpen (r * s)) := by
  have hLocal : IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.isFiniteLocalAtTarget
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    hLocal.toRespects
  let D : R → (Spec (CommRingCat.of R)).Opens := fun t => PrimeSpectrum.basicOpen t
  algebraize [φ.hom]
  obtain ⟨r, hr, hfin⟩ :=
    Algebra.QuasiFinite.exists_not_mem_finite_awayMap_of_mem_minimalPrimes (A := A) p hp
  refine ⟨r, hr, fun s => ?_⟩
  have h1 : IsFinite (Spec.map φ ∣_ PrimeSpectrum.basicOpen r) := by
    refine (MorphismProperty.arrow_mk_iso_iff @IsFinite (SpecMapRestrictBasicOpenIso φ r)).mpr ?_
    exact (IsFinite.SpecMap_iff _).mpr hfin
  have hle : PrimeSpectrum.basicOpen (r * s) ≤ PrimeSpectrum.basicOpen r := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left
  have h2 := IsZariskiLocalAtTarget.restrict h1 ((D r).ι ⁻¹ᵁ D (r * s))
  have h3 := (MorphismProperty.arrow_mk_iso_iff @IsFinite
    (morphismRestrictRestrict (Spec.map φ) (D r) ((D r).ι ⁻¹ᵁ D (r * s)))).mp h2
  have heq : (D r).ι ''ᵁ ((D r).ι ⁻¹ᵁ D (r * s)) = D (r * s) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hle
  exact (MorphismProperty.arrow_mk_iso_iff @IsFinite (morphismRestrictEq (Spec.map φ) heq)).mp h3

theorem main {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [IsSeparated f] [QuasiCompact f]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ IsFinite (f ∣_ PrimeSpectrum.basicOpen r) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.affineCover.finiteSubcover
  have hA : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun i => by
    change IsAffine (X.affineCover.X _); infer_instance
  let c : ∀ i : 𝒰.I₀, Spec (Γ(𝒰.X i, ⊤)) ⟶ X := fun i => (𝒰.X i).isoSpec.inv ≫ 𝒰.f i
  have hc : ∀ i, IsOpenImmersion (c i) := fun i => inferInstance
  have hchart : ∀ i : 𝒰.I₀, ∃ r : R, r ∉ p ∧
      ∀ s : R, IsFinite ((c i ≫ f) ∣_ PrimeSpectrum.basicOpen (r * s)) := by
    intro i
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (c i ≫ f)
    have hft : φ.hom.FiniteType := by
      have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
      exact HasRingHomProperty.Spec_iff.mp this
    have hqf : φ.hom.QuasiFinite := by
      have : LocallyQuasiFinite (Spec.map φ) := by rw [hφ]; infer_instance
      exact HasRingHomProperty.Spec_iff.mp this
    obtain ⟨r, hr, h⟩ := exists_isFinite_restrict_chart φ hft hqf p hp
    exact ⟨r, hr, fun s => by have := h s; rwa [hφ] at this⟩
  choose rr hrr hfinr using hchart
  have hprime : p.IsPrime := hp.1.1
  refine ⟨∏ i, rr i, hprime.prod_mem_iff.not.mpr (by
    simpa only [Finset.mem_univ, true_and, not_exists] using hrr), ?_⟩
  set r := ∏ i, rr i with hr
  set V : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen r
  let h : ∀ i : 𝒰.I₀, ((c i) ⁻¹ᵁ (f ⁻¹ᵁ V)).toScheme ⟶ (f ⁻¹ᵁ V).toScheme :=
    fun i => (c i) ∣_ (f ⁻¹ᵁ V)
  have hfin : ∀ i, IsFinite (h i ≫ f ∣_ V) := by
    intro i
    rw [← morphismRestrict_comp]
    have : r = rr i * ∏ j ∈ Finset.univ.erase i, rr j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [show V = PrimeSpectrum.basicOpen (rr i * ∏ j ∈ Finset.univ.erase i, rr j) by rw [← this]]
    exact hfinr i _
  have hclosed : ∀ i, IsClosed (Set.range (h i)) := by
    intro i
    have : IsProper (h i) := IsProper.of_comp (h i) (f ∣_ V)
    exact (h i).isClosedMap.isClosed_range
  let U : 𝒰.I₀ → (f ⁻¹ᵁ V).toScheme.Opens := fun i => (h i).opensRange
  have hcov : ⨆ i, U i = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    set j := 𝒰.idx ((f ⁻¹ᵁ V).ι x) with hj
    obtain ⟨y, hy⟩ : ∃ y, 𝒰.f j y = (f ⁻¹ᵁ V).ι x := 𝒰.covers ((f ⁻¹ᵁ V).ι x)
    have hy' : c j ((𝒰.X j).isoSpec.hom y) = (f ⁻¹ᵁ V).ι x := by
      calc c j ((𝒰.X j).isoSpec.hom y) = ((𝒰.X j).isoSpec.hom ≫ c j) y :=
            (Scheme.Hom.comp_apply _ _ _).symm
        _ = (𝒰.f j) y := by simp only [c, Iso.hom_inv_id_assoc]
        _ = (f ⁻¹ᵁ V).ι x := hy
    have hyV : (𝒰.X j).isoSpec.hom y ∈ (c j) ⁻¹ᵁ (f ⁻¹ᵁ V) := by
      change c j _ ∈ f ⁻¹ᵁ V
      rw [hy']; exact x.2
    let w : ((c j) ⁻¹ᵁ (f ⁻¹ᵁ V)).toScheme := ⟨(𝒰.X j).isoSpec.hom y, hyV⟩
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨j, ⟨w, ?_⟩⟩
    apply (f ⁻¹ᵁ V).ι.injective
    change (h j ≫ (f ⁻¹ᵁ V).ι) w = (f ⁻¹ᵁ V).ι x
    change (((c j) ∣_ (f ⁻¹ᵁ V)) ≫ (f ⁻¹ᵁ V).ι) w = (f ⁻¹ᵁ V).ι x
    rw [morphismRestrict_ι]
    exact hy'
  have hUfin : ∀ i, IsFinite ((U i).ι ≫ f ∣_ V) := by
    intro i
    rw [← Scheme.Hom.isoOpensRange_inv_comp (h i), Category.assoc]
    infer_instance
  let e := (Fintype.equivFin 𝒰.I₀).symm
  refine IsFinite.of_forall_isClosed_of_iSup_eq_top (f ∣_ V) (U ∘ e) ?_ (fun k => hclosed (e k))
    (fun k => hUfin (e k))
  rw [← hcov]
  exact (Function.Surjective.iSup_comp e.surjective U)
end AffineCharts

end SchemeTheory.NOSProofs.AffineNeighborhoods.GenericFiniteness

namespace AlgebraicGeometry.LocallyQuasiFinite

universe u
open CategoryTheory
open SchemeTheory.NOSProofs.AffineNeighborhoods.GenericFiniteness.AffineCharts in
theorem exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [IsSeparated f] [QuasiCompact f]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ r : R, r ∉ p ∧ IsFinite (f ∣_ PrimeSpectrum.basicOpen r) :=
  main f p hp

end AlgebraicGeometry.LocallyQuasiFinite
end

section

namespace AlgebraicGeometry.LocallyQuasiFinite

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem exists_isFinite_morphismRestrict_of_irreducibleSpace
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [LocallyQuasiFinite f]
    [IsSeparated f] [QuasiCompact f] [IrreducibleSpace Y] :
    ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ IsFinite (f ∣_ U) := by
  classical
  have hLocal : IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.isFiniteLocalAtTarget
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    hLocal.toRespects
  let η : Y := genericPoint Y
  obtain ⟨V₀, hV₀, hηV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top η)
  let V : Y.Opens := V₀
  have hV : IsAffineOpen V := hV₀
  have hηV : η ∈ V := hηV
  let e := hV.isoSpec
  let g : (f ⁻¹ᵁ V).toScheme ⟶ Spec (CommRingCat.of Γ(Y, V)) := (f ∣_ V) ≫ e.hom
  let p : PrimeSpectrum Γ(Y, V) := e.hom.base ⟨η, hηV⟩
  have hpmin : p.asIdeal ∈ minimalPrimes Γ(Y, V) := by
    rw [minimalPrimes_eq_minimals]
    refine ⟨p.isPrime, fun q hq hqp => ?_⟩
    let y : V := e.inv.base ⟨q, hq⟩
    have h1 : (⟨η, hηV⟩ : V) ⤳ y := by
      rw [← Topology.IsInducing.subtypeVal.specializes_iff]
      exact genericPoint_specializes _
    have h2 : p ⤳ e.hom.base y := h1.map e.hom.continuous
    have h3 : e.hom.base y = ⟨q, hq⟩ := by
      change (e.inv ≫ e.hom).base ⟨q, hq⟩ = _
      rw [e.inv_hom_id]; rfl
    rw [h3, ← PrimeSpectrum.le_iff_specializes] at h2
    exact h2
  have : IsSeparated g := inferInstance
  obtain ⟨r, hrp, hfin⟩ :=
    exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes g p.asIdeal hpmin
  let W : V.toScheme.Opens := e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen r
  refine ⟨V.ι ''ᵁ W, ⟨η, ?_⟩, ?_⟩
  · refine ⟨⟨η, hηV⟩, ?_, rfl⟩
    change p ∈ PrimeSpectrum.basicOpen r
    exact hrp
  · have h1 : IsFinite ((f ∣_ V) ∣_ W) := by
      have hc : g ∣_ PrimeSpectrum.basicOpen r =
          ((f ∣_ V) ∣_ W) ≫ (e.hom ∣_ PrimeSpectrum.basicOpen r) :=
        morphismRestrict_comp _ _ _
      rw [hc] at hfin
      have restrictIso {Z T : Scheme.{u}} (e : Z ≅ T) (U : T.Opens) :
          IsIso (e.hom ∣_ U) := inferInstance
      have : IsIso (e.hom ∣_
          (PrimeSpectrum.basicOpen r : (Spec (CommRingCat.of Γ(Y, V))).Opens)) :=
        restrictIso e _
      exact (MorphismProperty.cancel_right_of_respectsIso @IsFinite ((f ∣_ V) ∣_ W)
        (e.hom ∣_ PrimeSpectrum.basicOpen r)).mp hfin
    exact ((MorphismProperty.arrow_mk_iso_iff @IsFinite (morphismRestrictRestrict f V W)).mp h1)

end AlgebraicGeometry.LocallyQuasiFinite
end

end Src_DotTwoNeronPort104

section Src_DotTwoPrimeSumLog

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain Ideal.IsDedekindDomain UniqueFactorizationMonoid
open scoped ENNReal NNReal
namespace DotTwoFrobeniusDensity
section
variable {K : Type*} [Field K] [NumberField K]

private lemma tsum_equiv {α β : Type*} (e : α ≃ β) (f : β → ℝ≥0∞) :
    ∑' a, f (e a) = ∑' b, f b := by
  refine le_antisymm (ENNReal.tsum_comp_le_tsum_of_injective e.injective f) ?_
  simpa using ENNReal.tsum_comp_le_tsum_of_injective e.symm.injective fun a => f (e a)

section normRpow

variable {s : ℝ}

lemma two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  rw [Nat.two_le_iff]
  exact ⟨fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h),
    fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)⟩

lemma one_le_cast_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (1 : ℝ≥0∞) ≤ (Ideal.absNorm I : ℝ≥0∞) := by
  exact_mod_cast one_le_absNorm hI

lemma normRpow_le_one {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hs : 0 ≤ s) : normRpow K s I ≤ 1 := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [normRpow]
  · exact ENNReal.rpow_le_one_of_one_le_of_neg (one_le_cast_absNorm hI) (neg_neg_iff_pos.mpr hs)

lemma normRpow_ne_top {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hs : 0 ≤ s) : normRpow K s I ≠ ∞ :=
  ((normRpow_le_one hI hs).trans_lt ENNReal.one_lt_top).ne

lemma normRpow_pos {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : 0 < normRpow K s I :=
  ENNReal.rpow_pos (zero_lt_one.trans_le (one_le_cast_absNorm hI)) (by simp)

lemma one_lt_cast_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ≥0∞) < (Ideal.absNorm v.asIdeal : ℝ≥0∞) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two (two_le_absNorm v)

lemma normRpow_lt_one (v : HeightOneSpectrum (𝓞 K)) (hs : 0 < s) :
    normRpow K s v.asIdeal < 1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg (one_lt_cast_absNorm v) (neg_neg_iff_pos.mpr hs)

lemma normRpow_top : normRpow K s (⊤ : Ideal (𝓞 K)) = 1 := by
  simp [normRpow]

lemma normRpow_mul {I J : Ideal (𝓞 K)} :
    normRpow K s (I * J) = normRpow K s I * normRpow K s J := by
  unfold normRpow
  rw [map_mul, Nat.cast_mul, ENNReal.mul_rpow_of_ne_top (by simp) (by simp)]

lemma normRpow_pow {I : Ideal (𝓞 K)} (e : ℕ) :
    normRpow K s (I ^ e) = normRpow K s I ^ e := by
  induction e with
  | zero => simpa using normRpow_top
  | succ n ih => rw [pow_succ, pow_succ, normRpow_mul, ih]

end normRpow

section Factors
lemma mem_primeFactors {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primeFactors K I ↔ v.asIdeal ∣ I := by
  simp [primeFactors, hI]

lemma isFactoredBy_primeFactors {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    IsFactoredBy (primeFactors K I) I :=
  ⟨hI, fun _ hv => (mem_primeFactors hI).mpr hv⟩

namespace IsFactoredBy
omit [NumberField K] in
lemma mono {T T' : Finset (HeightOneSpectrum (𝓞 K))} (hTT' : T ⊆ T')
    {I : Ideal (𝓞 K)} (hI : IsFactoredBy T I) : IsFactoredBy T' I :=
  ⟨hI.1, fun v hv => hTT' (hI.2 v hv)⟩

end IsFactoredBy
omit [NumberField K] in
lemma isFactoredBy_top (T : Finset (HeightOneSpectrum (𝓞 K))) :
    IsFactoredBy T (⊤ : Ideal (𝓞 K)) := by
  refine ⟨by simp, fun v hv => absurd ?_ v.isPrime.ne_top⟩
  exact top_le_iff.mp (Ideal.le_of_dvd hv)

lemma eq_top_of_isFactoredBy_empty {I : Ideal (𝓞 K)}
    (hI : IsFactoredBy (∅ : Finset (HeightOneSpectrum (𝓞 K))) I) : I = ⊤ := by
  by_contra hne
  obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hI.1
    fun h => hne (Ideal.isUnit_iff.mp h)
  obtain ⟨hP1, hP2⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI.1).mp hP
  exact absurd (hI.2 ⟨P, Ideal.isPrime_of_prime hP1, hP1.ne_zero⟩ hP2) (Finset.notMem_empty _)

end Factors

section EulerProduct

variable {s : ℝ}

noncomputable def consFactored (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T)
    (p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I}) :
    {I : Ideal (𝓞 K) // IsFactoredBy (T.cons v hv) I} := by
  refine ⟨v.asIdeal ^ p.1 * p.2.1, mul_ne_zero (pow_ne_zero _ v.ne_bot) p.2.2.1, fun w hw => ?_⟩
  rcases (Prime.dvd_mul w.prime).mp hw with hw | hw
  · have h1 : w.asIdeal ∣ v.asIdeal := w.prime.dvd_of_dvd_pow hw
    have h2 : w = v := HeightOneSpectrum.ext <|
      associated_iff_eq.mp ((Prime.dvd_prime_iff_associated w.prime v.prime).mp h1)
    simp [h2]
  · exact Finset.mem_cons_of_mem (p.2.2.2 w hw)

lemma consFactored_injective (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    Function.Injective (consFactored v hv) := by
  classical
  have hcount : ∀ (e : ℕ) (J : {I : Ideal (𝓞 K) // IsFactoredBy T I}),
      Multiset.count v.asIdeal (normalizedFactors (v.asIdeal ^ e * J.1)) = e := by
    intro e J
    rw [normalizedFactors_mul (pow_ne_zero _ v.ne_bot) J.2.1, normalizedFactors_pow,
      normalizedFactors_irreducible v.prime.irreducible, Multiset.count_add,
      Multiset.count_nsmul, normalize_eq, Multiset.count_singleton_self, mul_one,
      Multiset.count_eq_zero_of_notMem, add_zero]
    intro hmem
    exact hv (J.2.2 v ((UniqueFactorizationMonoid.mem_normalizedFactors_iff J.2.1).mp hmem).2)
  rintro ⟨e, J⟩ ⟨e', J'⟩ h
  have h' : v.asIdeal ^ e * J.1 = v.asIdeal ^ e' * J'.1 := congrArg Subtype.val h
  have he : e = e' := by rw [← hcount e J, ← hcount e' J', h']
  subst he
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ v.ne_bot) h'))

lemma consFactored_surjective (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    Function.Surjective (consFactored v hv) := by
  rintro ⟨I, hI0, hIfac⟩
  have hfin : FiniteMultiplicity v.asIdeal I := .of_prime_left v.prime hI0
  obtain ⟨J, hJ, hvJ⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    exact hI0 (by simpa using hJ)
  refine ⟨⟨multiplicity v.asIdeal I, J, hJ0, fun w hw => ?_⟩, Subtype.ext hJ.symm⟩
  have hwI : w.asIdeal ∣ I := hw.trans ((dvd_mul_left J _).trans (dvd_of_eq hJ.symm))
  rcases Finset.mem_cons.mp (hIfac w hwI) with rfl | hmem
  · exact absurd hw hvJ
  · exact hmem

noncomputable def consFactoredEquiv (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I} ≃
      {I : Ideal (𝓞 K) // IsFactoredBy (T.cons v hv) I} :=
  Equiv.ofBijective _ ⟨consFactored_injective v hv, consFactored_surjective v hv⟩

lemma factoredSum_empty (s : ℝ) :
    factoredSum K (∅ : Finset (HeightOneSpectrum (𝓞 K))) s = 1 := by
  have huniq : ∀ I : {I : Ideal (𝓞 K) // IsFactoredBy ∅ I},
      I = ⟨⊤, isFactoredBy_top ∅⟩ := fun I => Subtype.ext (eq_top_of_isFactoredBy_empty I.2)
  rw [factoredSum, tsum_eq_single (⟨⊤, isFactoredBy_top ∅⟩ : {I : Ideal (𝓞 K) // IsFactoredBy ∅ I})
    (fun b hb => absurd (huniq b) hb)]
  exact normRpow_top

lemma factoredSum_cons (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) (s : ℝ) :
    factoredSum K (T.cons v hv) s =
      (1 - normRpow K s v.asIdeal)⁻¹ * factoredSum K T s := by
  have h1 : factoredSum K (T.cons v hv) s =
      ∑' p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I},
        normRpow K s ((consFactoredEquiv v hv p).1) :=
    (tsum_equiv (consFactoredEquiv v hv) fun I => normRpow K s I.1).symm
  have h2 : ∀ p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I},
      normRpow K s ((consFactoredEquiv v hv p).1) =
        normRpow K s v.asIdeal ^ p.1 * normRpow K s p.2.1 := by
    intro p
    show normRpow K s (v.asIdeal ^ p.1 * p.2.1) = _
    rw [normRpow_mul, normRpow_pow]
  calc factoredSum K (T.cons v hv) s
      = ∑' p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I},
          normRpow K s v.asIdeal ^ p.1 * normRpow K s p.2.1 := by rw [h1]; exact tsum_congr h2
    _ = ∑' (e : ℕ) (J : {I : Ideal (𝓞 K) // IsFactoredBy T I}),
          normRpow K s v.asIdeal ^ e * normRpow K s J.1 :=
        ENNReal.tsum_prod
          (f := fun e (J : {I : Ideal (𝓞 K) // IsFactoredBy T I}) =>
            normRpow K s v.asIdeal ^ e * normRpow K s J.1)
    _ = ∑' e : ℕ, normRpow K s v.asIdeal ^ e * factoredSum K T s := by
          simp_rw [ENNReal.tsum_mul_left]; rfl
    _ = (∑' e : ℕ, normRpow K s v.asIdeal ^ e) * factoredSum K T s := ENNReal.tsum_mul_right
    _ = (1 - normRpow K s v.asIdeal)⁻¹ * factoredSum K T s := by rw [ENNReal.tsum_geometric]

lemma factoredSum_eq_prod (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    factoredSum K T s = ∏ v ∈ T, (1 - normRpow K s v.asIdeal)⁻¹ := by
  induction T using Finset.cons_induction_on with
  | empty => simpa using factoredSum_empty s
  | cons v T hv ih => rw [factoredSum_cons v hv, ih, Finset.prod_cons]

lemma factoredSum_le_idealSum (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    factoredSum K T s ≤ idealSum K s := by
  have hinj : Function.Injective
      (fun I : {I : Ideal (𝓞 K) // IsFactoredBy T I} =>
        (⟨I.1, I.2.1⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})) := by
    rintro ⟨I, hI⟩ ⟨J, hJ⟩ h
    simp only [Subtype.mk.injEq] at h ⊢
    exact h
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1

lemma idealSum_eq_iSup_factoredSum (s : ℝ) :
    idealSum K s = ⨆ T : Finset (HeightOneSpectrum (𝓞 K)), factoredSum K T s := by
  classical
  refine le_antisymm ?_ (iSup_le fun T => factoredSum_le_idealSum T s)
  rw [idealSum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  set T : Finset (HeightOneSpectrum (𝓞 K)) := F.biUnion fun I => primeFactors K I.1 with hT
  have hmem : ∀ I ∈ F, IsFactoredBy T I.1 := fun I hI =>
    (isFactoredBy_primeFactors I.2).mono (Finset.subset_biUnion_of_mem _ hI)
  have hinj : Function.Injective
      (fun I : F => (⟨I.1.1, hmem I.1 I.2⟩ : {I : Ideal (𝓞 K) // IsFactoredBy T I})) := by
    rintro ⟨⟨I, hI0⟩, hIF⟩ ⟨⟨J, hJ0⟩, hJF⟩ h
    simp only [Subtype.mk.injEq] at h ⊢
    exact h
  calc ∑ I ∈ F, normRpow K s I.1
      = ∑ I ∈ F.attach, normRpow K s I.1.1 := (Finset.sum_attach F _).symm
    _ = ∑' I : F, normRpow K s I.1.1 := by rw [tsum_fintype, Finset.univ_eq_attach]
    _ ≤ ∑' I : {I : Ideal (𝓞 K) // IsFactoredBy T I}, normRpow K s I.1 :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1
    _ = factoredSum K T s := rfl
    _ ≤ ⨆ T : Finset (HeightOneSpectrum (𝓞 K)), factoredSum K T s :=
        le_iSup (fun T => factoredSum K T s) T

end EulerProduct

section Comparisons

lemma primeSum_le_idealSum (s : ℝ) : primeSum K s ≤ idealSum K s := by
  have hinj : Function.Injective
      (fun v : HeightOneSpectrum (𝓞 K) => (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})) :=
    fun v w h => HeightOneSpectrum.ext (by simpa using congrArg Subtype.val h)
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1

lemma primeSqSum_le_idealSum_two {s : ℝ} (hs : 1 ≤ s) : primeSqSum K s ≤ idealSum K 2 := by
  refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (primeSum_le_idealSum (K := K) 2)
  have h1 : normRpow K s v.asIdeal ^ (2 : ℕ) = (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-s * 2) := by
    rw [normRpow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  rw [h1, normRpow]
  refine ENNReal.rpow_le_rpow_of_exponent_le (one_le_cast_absNorm v.ne_bot) ?_
  nlinarith

lemma one_le_idealSum (s : ℝ) : 1 ≤ idealSum K s := by
  have h : normRpow K s (⊤ : Ideal (𝓞 K)) ≤ idealSum K s :=
    ENNReal.le_tsum (f := fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => normRpow K s I.1) (⟨⊤, by simp⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})
  rwa [normRpow_top] at h

lemma one_le_factoredSum (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    1 ≤ factoredSum K T s := by
  have h : normRpow K s (⊤ : Ideal (𝓞 K)) ≤ factoredSum K T s :=
    ENNReal.le_tsum (f := fun I : {I : Ideal (𝓞 K) // IsFactoredBy T I} => normRpow K s I.1) (⟨⊤, isFactoredBy_top T⟩ : {I : Ideal (𝓞 K) // IsFactoredBy T I})
  rwa [normRpow_top] at h

lemma factoredSum_toReal_pos {T : Finset (HeightOneSpectrum (𝓞 K))} {s : ℝ}
    (hfin : idealSum K s ≠ ∞) : 0 < (factoredSum K T s).toReal := by
  refine ENNReal.toReal_pos_iff.mpr ⟨lt_of_lt_of_le zero_lt_one (one_le_factoredSum T s), ?_⟩
  exact lt_top_iff_ne_top.mpr fun h => hfin (eq_top_iff.mpr (h ▸ factoredSum_le_idealSum T s))

lemma primeSum_ne_top {s : ℝ} (hfin : idealSum K s ≠ ∞) : primeSum K s ≠ ∞ :=
  fun h => hfin (eq_top_iff.mpr (h ▸ primeSum_le_idealSum s))

lemma idealSum_toReal_pos {s : ℝ} (hfin : idealSum K s ≠ ∞) : 0 < (idealSum K s).toReal :=
  ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le zero_lt_one (one_le_idealSum s), lt_top_iff_ne_top.mpr hfin⟩

lemma one_le_idealSum_toReal {s : ℝ} (hfin : idealSum K s ≠ ∞) : 1 ≤ (idealSum K s).toReal := by
  have := (ENNReal.toReal_le_toReal (by simp) hfin).mpr (one_le_idealSum (K := K) s)
  simpa using this

end Comparisons

section LogIneq

lemma le_neg_log_one_sub {x : ℝ} (hx1 : x < 1) : x ≤ -Real.log (1 - x) := by
  have h := Real.log_le_sub_one_of_pos (x := 1 - x) (by linarith)
  linarith

lemma neg_log_one_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1 : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h2 : (1 + x + 2 * x ^ 2 : ℝ) ≤ Real.exp (x + 2 * x ^ 2) := by
    have := Real.add_one_le_exp (x + 2 * x ^ 2)
    linarith
  have h3 : Real.log (1 - x)⁻¹ ≤ x + 2 * x ^ 2 := by
    calc Real.log (1 - x)⁻¹ ≤ Real.log (Real.exp (x + 2 * x ^ 2)) :=
          Real.log_le_log (inv_pos.mpr (by linarith)) (h1.trans h2)
      _ = x + 2 * x ^ 2 := Real.log_exp _
  rwa [Real.log_inv] at h3

end LogIneq

section LogSandwich

variable {s : ℝ}

lemma normRpow_toReal_nonneg (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ (normRpow K s v.asIdeal).toReal := ENNReal.toReal_nonneg

lemma normRpow_toReal_le_half (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    (normRpow K s v.asIdeal).toReal ≤ 1 / 2 := by
  have h1 : normRpow K s v.asIdeal ≤ (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-1 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le (one_le_cast_absNorm v.ne_bot) (by linarith)
  have h2 : (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-1 : ℝ) ≤ (2 : ℝ≥0∞) ^ (-1 : ℝ) := by
    rw [ENNReal.rpow_neg_one, ENNReal.rpow_neg_one]
    exact ENNReal.inv_le_inv' (by exact_mod_cast two_le_absNorm v)
  have h3 : ((2 : ℝ≥0∞) ^ (-1 : ℝ)).toReal = 1 / 2 := by
    rw [ENNReal.rpow_neg_one]
    simp
  calc (normRpow K s v.asIdeal).toReal
      ≤ ((2 : ℝ≥0∞) ^ (-1 : ℝ)).toReal := by
        refine (ENNReal.toReal_le_toReal ?_ (by simp [ENNReal.rpow_neg_one])).mpr (h1.trans h2)
        exact normRpow_ne_top v.ne_bot (by linarith)
    _ = 1 / 2 := h3

lemma normRpow_toReal_lt_one (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    (normRpow K s v.asIdeal).toReal < 1 :=
  lt_of_le_of_lt (normRpow_toReal_le_half v hs) (by norm_num)

lemma toReal_eulerFactor (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    ((1 - normRpow K s v.asIdeal)⁻¹).toReal =
      (1 - (normRpow K s v.asIdeal).toReal)⁻¹ := by
  rw [ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (normRpow_lt_one v (by linarith)).le (by simp), ENNReal.toReal_one]

lemma one_sub_normRpow_toReal_pos (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    (0 : ℝ) < 1 - (normRpow K s v.asIdeal).toReal := by
  linarith [normRpow_toReal_lt_one v hs]

lemma log_factoredSum_toReal (T : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 ≤ s) :
    Real.log ((factoredSum K T s).toReal) =
      ∑ v ∈ T, -Real.log (1 - (normRpow K s v.asIdeal).toReal) := by
  rw [factoredSum_eq_prod, ENNReal.toReal_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [toReal_eulerFactor v hs, Real.log_inv]
  · intro v _
    rw [toReal_eulerFactor v hs]
    exact (inv_pos.mpr (by linarith [normRpow_toReal_lt_one v hs])).ne'

lemma sum_normRpow_toReal_le (T : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 ≤ s)
    (hfin : primeSum K s ≠ ∞) :
    ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ≤ (primeSum K s).toReal := by
  have hne : ∀ v ∈ T, normRpow K s v.asIdeal ≠ ∞ := fun v _ =>
    normRpow_ne_top v.ne_bot (by linarith)
  rw [← ENNReal.toReal_sum hne]
  exact (ENNReal.toReal_le_toReal
    (ENNReal.sum_lt_top.mpr fun v hv => (hne v hv).lt_top).ne hfin).mpr (ENNReal.sum_le_tsum T)

lemma sum_normRpow_sq_toReal_le (T : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 ≤ s)
    (hfin2 : idealSum K 2 ≠ ∞) :
    ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ^ 2 ≤ (idealSum K 2).toReal := by
  have hne : ∀ v : HeightOneSpectrum (𝓞 K), normRpow K s v.asIdeal ^ (2:ℕ) ≠ ∞ := fun v =>
    ENNReal.pow_ne_top (normRpow_ne_top v.ne_bot (by linarith))
  have hsq : primeSqSum K s ≠ ∞ :=
    fun h => hfin2 (eq_top_iff.mpr (h ▸ primeSqSum_le_idealSum_two hs))
  calc ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ^ 2
      = ∑ v ∈ T, (normRpow K s v.asIdeal ^ (2:ℕ)).toReal := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ENNReal.toReal_pow]
    _ = (∑ v ∈ T, normRpow K s v.asIdeal ^ (2:ℕ)).toReal :=
        (ENNReal.toReal_sum (fun v _ => hne v)).symm
    _ ≤ (primeSqSum K s).toReal :=
        (ENNReal.toReal_le_toReal
          (ENNReal.sum_lt_top.mpr fun v _ => (hne v).lt_top).ne hsq).mpr
          (ENNReal.sum_le_tsum T)
    _ ≤ (idealSum K 2).toReal :=
        (ENNReal.toReal_le_toReal hsq hfin2).mpr (primeSqSum_le_idealSum_two hs)

theorem primeSum_toReal_le_log_idealSum (hs : 1 ≤ s) (hfin : idealSum K s ≠ ∞) :
    (primeSum K s).toReal ≤ Real.log ((idealSum K s).toReal) := by

  rw [primeSum, ENNReal.tsum_toReal_eq
    (fun v => normRpow_ne_top v.ne_bot (by linarith))]
  refine Real.tsum_le_of_sum_le (fun v => ENNReal.toReal_nonneg) fun T => ?_
  calc ∑ v ∈ T, (normRpow K s v.asIdeal).toReal
      ≤ ∑ v ∈ T, -Real.log (1 - (normRpow K s v.asIdeal).toReal) :=
        Finset.sum_le_sum fun v _ => le_neg_log_one_sub (normRpow_toReal_lt_one v hs)
    _ = Real.log ((factoredSum K T s).toReal) := (log_factoredSum_toReal T hs).symm
    _ ≤ Real.log ((idealSum K s).toReal) := by
        refine Real.log_le_log (factoredSum_toReal_pos hfin)
          ((ENNReal.toReal_le_toReal ?_ hfin).mpr (factoredSum_le_idealSum T s))
        exact fun h => hfin (eq_top_iff.mpr (h ▸ factoredSum_le_idealSum T s))

theorem log_idealSum_le_primeSum_toReal (hs : 1 ≤ s) (hfin : idealSum K s ≠ ∞)
    (hfin2 : idealSum K 2 ≠ ∞) :
    Real.log ((idealSum K s).toReal) ≤
      (primeSum K s).toReal + 2 * (idealSum K 2).toReal := by
  set C : ℝ := (primeSum K s).toReal + 2 * (idealSum K 2).toReal with hC

  have key : ∀ T : Finset (HeightOneSpectrum (𝓞 K)), Real.log ((factoredSum K T s).toReal) ≤ C := by
    intro T
    calc Real.log ((factoredSum K T s).toReal)
        = ∑ v ∈ T, -Real.log (1 - (normRpow K s v.asIdeal).toReal) := log_factoredSum_toReal T hs
      _ ≤ ∑ v ∈ T, ((normRpow K s v.asIdeal).toReal + 2 * (normRpow K s v.asIdeal).toReal ^ 2) :=
          Finset.sum_le_sum fun v _ => neg_log_one_sub_le (normRpow_toReal_nonneg v)
            (normRpow_toReal_le_half v hs)
      _ = (∑ v ∈ T, (normRpow K s v.asIdeal).toReal) +
            2 * ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ C := by
          rw [hC]
          have h1 := sum_normRpow_toReal_le T hs (primeSum_ne_top hfin)
          have h2 := sum_normRpow_sq_toReal_le T hs hfin2
          linarith

  have hCnonneg : 0 ≤ C := by
    have : (0:ℝ) ≤ (primeSum K s).toReal := ENNReal.toReal_nonneg
    have : (0:ℝ) ≤ (idealSum K 2).toReal := ENNReal.toReal_nonneg
    linarith
  rw [Real.log_le_iff_le_exp (idealSum_toReal_pos hfin)]
  rw [← ENNReal.toReal_ofReal (Real.exp_nonneg C)]
  refine (ENNReal.toReal_le_toReal hfin (by simp)).mpr ?_
  rw [idealSum_eq_iSup_factoredSum]
  refine iSup_le fun T => ?_
  have hTfin : factoredSum K T s ≠ ∞ :=
    fun h => hfin (eq_top_iff.mpr (h ▸ factoredSum_le_idealSum T s))
  rw [← ENNReal.ofReal_toReal hTfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_log (x := (factoredSum K T s).toReal) (factoredSum_toReal_pos hfin)]
  exact Real.exp_le_exp.mpr (key T)

end LogSandwich

variable (K)

private lemma log_idealSum_add_log_isBigO :
    (fun s : ℝ => Real.log ((idealSum K s).toReal) + Real.log (s - 1)) =O[𝓝[>] 1]
      (fun _ => (1:ℝ)) := by
  have h1 : Tendsto (fun s : ℝ => Real.log ((s - 1) * (idealSum K s).toReal)) (𝓝[>] 1)
      (𝓝 (Real.log (dedekindZeta_residue K))) :=
    (tendsto_sub_one_mul_idealSum_test K).log (dedekindZeta_residue_ne_zero K)
  refine (h1.isBigO_one ℝ).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [Real.log_mul (by linarith) (idealSum_toReal_pos (idealSum_ne_top K hs)).ne']
  ring

private lemma primeSum_sub_log_idealSum_isBigO :
    (fun s : ℝ => (primeSum K s).toReal - Real.log ((idealSum K s).toReal)) =O[𝓝[>] 1]
      (fun _ => (1:ℝ)) := by
  rw [isBigO_one_iff]
  refine isBoundedUnder_of_eventually_le (a := 2 * (idealSum K 2).toReal) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  have hfin := idealSum_ne_top K hs
  have hfin2 := idealSum_ne_top K (by norm_num : (1:ℝ) < 2)
  have hub := primeSum_toReal_le_log_idealSum hs.le hfin
  have hlb := log_idealSum_le_primeSum_toReal hs.le hfin hfin2
  have hC2 : (0:ℝ) ≤ 2 * (idealSum K 2).toReal := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith
end
theorem primeSum_toReal_add_log_isBigO (K : Type*) [Field K] [NumberField K] :
    (fun s : ℝ => (primeSum K s).toReal + Real.log (s - 1))
      =O[nhdsWithin 1 (Set.Ioi 1)] (fun _ => (1:ℝ)) := by
  have h := (primeSum_sub_log_idealSum_isBigO K).add (log_idealSum_add_log_isBigO K)
  refine h.congr' (Eventually.of_forall fun s => by ring) EventuallyEq.rfl
end DotTwoFrobeniusDensity

end Src_DotTwoPrimeSumLog

section Src_DotTwoTamePort074

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LubinTate
namespace Valuations

theorem uniformizerPowerIdeal_primeElement_eq_exponentialMaxIdeal_pow_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n =
      (exponentialMaxIdeal v) ^ n := by
  rw [uniformizerPowerIdeal]
  exact (exponentialMaxIdeal_pow_eq_span_primeElement_pow_of_normalized
    hv hπ n).symm

theorem uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n =
      (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n := by
  rw [← exponentialMaxIdeal_eq_maximalIdeal v]
  exact uniformizerPowerIdeal_primeElement_eq_exponentialMaxIdeal_pow_of_normalized
    hv hπ n

noncomputable def residue_addEquiv_maximalIdeal_pow_quotient
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (exponentialValuationSubring v ⧸
      IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ≃+
      Ideal.map
        (Ideal.Quotient.mk
          ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ (n + 1)))
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n) := by
  haveI : IsDiscreteValuationRing (exponentialValuationSubring v) :=
    normalizedExponentialValuationSubring_isDiscreteValuationRing hv hπ
  exact
    (Ideal.quotEquivPowQuotPowSucc
      (IsPrincipalIdealRing.principal
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)))
      (IsDiscreteValuationRing.not_a_field (exponentialValuationSubring v))
      n).toAddEquiv.trans
      (Ideal.powQuotPowSuccLinearEquivMapMkPowSuccPow
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) n).toAddEquiv

noncomputable def residue_addEquiv_uniformizerPowerIdeal_quotient
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (exponentialValuationSubring v ⧸
      uniformizerPowerIdeal (primeElementInValuationSubring v hπ) 1) ≃+
      Ideal.map
        (Ideal.Quotient.mk
          (uniformizerPowerIdeal (primeElementInValuationSubring v hπ) (n + 1)))
        (uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n) := by
  rw [uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ 1,
    pow_one,
    uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ n,
    uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ (n + 1)]
  exact residue_addEquiv_maximalIdeal_pow_quotient hv hπ n

def uniformizerGradedPiece {O : Type*} [CommRing O] (π : O) (n : ℕ) : Type _ :=
  (uniformizerPowerIdeal π n) ⧸
    (Submodule.comap (uniformizerPowerIdeal π n).subtype
      (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
        Submodule O (uniformizerPowerIdeal π n))

instance uniformizerGradedPieceAddCommGroup
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    AddCommGroup (uniformizerGradedPiece π n) := by
  change AddCommGroup
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  infer_instance

instance uniformizerGradedPieceModule
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    Module O (uniformizerGradedPiece π n) := by
  change Module O
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  infer_instance

def uniformizerGradedPieceConcreteLinearEquiv
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    uniformizerGradedPiece π n ≃ₗ[O]
      ((uniformizerPowerIdeal π n) ⧸
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n))) := by
  change
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n))) ≃ₗ[O]
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  exact LinearEquiv.refl O _

def uniformizerGradedPieceMk
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    uniformizerPowerIdeal π n →ₗ[O] uniformizerGradedPiece π n := by
  change uniformizerPowerIdeal π n →ₗ[O]
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  exact Submodule.mkQ _

@[simp] theorem uniformizerGradedPieceConcreteLinearEquiv_mk
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (a : uniformizerPowerIdeal π n) :
    uniformizerGradedPieceConcreteLinearEquiv π n
        (uniformizerGradedPieceMk π n a) =
      Submodule.Quotient.mk a :=
  rfl

theorem uniformizerGradedPieceMk_surjective
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    Function.Surjective (uniformizerGradedPieceMk π n) :=
  Submodule.mkQ_surjective _

protected theorem uniformizerGradedPiece.inductionOn
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    {motive : uniformizerGradedPiece π n → Prop}
    (q : uniformizerGradedPiece π n)
    (h : ∀ a : uniformizerPowerIdeal π n,
      motive (uniformizerGradedPieceMk π n a)) :
    motive q := by
  change motive
    (show
      (uniformizerPowerIdeal π n) ⧸
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n)) from q)
  refine Quotient.inductionOn q ?_
  intro a
  exact h a

def uniformizerGradedPieceLinearLift
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (π : O) (n : ℕ)
    (f : uniformizerPowerIdeal π n →ₗ[O] M)
    (h :
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)) ≤ f.ker) :
    uniformizerGradedPiece π n →ₗ[O] M := by
  change
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n))) →ₗ[O] M
  exact
    (Submodule.comap (uniformizerPowerIdeal π n).subtype
      (uniformizerPowerIdeal π (n + 1) : Submodule O O)).liftQ f h

@[simp] theorem uniformizerGradedPieceLinearLift_mk
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (π : O) (n : ℕ)
    (f : uniformizerPowerIdeal π n →ₗ[O] M)
    (h :
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)) ≤ f.ker)
    (a : uniformizerPowerIdeal π n) :
    uniformizerGradedPieceLinearLift π n f h
        (uniformizerGradedPieceMk π n a) = f a :=
  rfl

theorem uniformizerGradedPieceMk_eq_zero_iff
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (a : uniformizerPowerIdeal π n) :
    uniformizerGradedPieceMk π n a = 0 ↔
      a ∈
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n)) := by
  change
    (Submodule.Quotient.mk a :
      (uniformizerPowerIdeal π n) ⧸
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n))) = 0 ↔ _
  exact
    Submodule.Quotient.mk_eq_zero
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O))

def HigherUnit {O : Type*} [CommRing O] (π : O) (n : ℕ) (u : Oˣ) : Prop :=
  ∃ a : O, (u : O) = 1 + π ^ n * a

theorem higherUnit_iff_sub_one_mem_powerIdeal {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (u : Oˣ) :
    HigherUnit π n u ↔ (u : O) - 1 ∈ uniformizerPowerIdeal π n := by
  constructor
  · rintro ⟨a, ha⟩
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton']
    refine ⟨a, ?_⟩
    rw [ha]
    ring
  · intro hu
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton'] at hu
    rcases hu with ⟨a, ha⟩
    use a
    calc
      (u : O) = 1 + ((u : O) - 1) := by ring
      _ = 1 + a * π ^ n := by rw [← ha]
      _ = 1 + π ^ n * a := by ring

def higherUnitSubgroup {O : Type*} [CommRing O] (π : O) (n : ℕ) : Subgroup Oˣ where
  carrier := {u | HigherUnit π n u}
  one_mem' := by
    refine ⟨0, ?_⟩
    change (1 : O) = 1 + π ^ n * 0
    rw [mul_zero, add_zero]
  mul_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    use a + b + π ^ n * a * b
    calc
      ((u * v : Oˣ) : O) = (u : O) * (v : O) := rfl
      _ = (1 + π ^ n * a) * (1 + π ^ n * b) := by rw [ha, hb]
      _ = 1 + π ^ n * (a + b + π ^ n * a * b) := by ring
  inv_mem' := by
    rintro u ⟨a, ha⟩
    use -((u⁻¹ : Oˣ) : O) * a
    have hmul : ((u⁻¹ : Oˣ) : O) * (u : O) = 1 := Units.inv_mul u
    calc
      ((u⁻¹ : Oˣ) : O) =
          ((u⁻¹ : Oˣ) : O) * (u : O) -
            ((u⁻¹ : Oˣ) : O) * ((u : O) - 1) := by
        ring
      _ = 1 - ((u⁻¹ : Oˣ) : O) * ((u : O) - 1) := by
        rw [hmul]
      _ = 1 + π ^ n * (-((u⁻¹ : Oˣ) : O) * a) := by
        rw [ha]
        ring

@[simp]
theorem mem_higherUnitSubgroup {O : Type*} [CommRing O]
    {π : O} {n : ℕ} {u : Oˣ} :
    u ∈ higherUnitSubgroup π n ↔ HigherUnit π n u :=
  Iff.rfl

theorem mem_higherUnitSubgroup_iff_sub_one_mem_powerIdeal
    {O : Type*} [CommRing O] {π : O} {n : ℕ} {u : Oˣ} :
    u ∈ higherUnitSubgroup π n ↔ (u : O) - 1 ∈ uniformizerPowerIdeal π n := by
  exact Iff.trans mem_higherUnitSubgroup
    (higherUnit_iff_sub_one_mem_powerIdeal π n u)

theorem mem_higherUnitSubgroup_primeElement_iff_sub_one_mem_maximalIdeal_pow
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) {n : ℕ}
    {u : (exponentialValuationSubring v)ˣ} :
    u ∈ higherUnitSubgroup (primeElementInValuationSubring v hπ) n ↔
      (u : exponentialValuationSubring v) - 1 ∈
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n := by
  rw [mem_higherUnitSubgroup_iff_sub_one_mem_powerIdeal,
    uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ n]

theorem higherUnit_coeff_unique {O : Type*} [CommRing O] [IsDomain O]
    {π : O} {n : ℕ} (hπ0 : π ≠ 0) {u : Oˣ} {a b : O}
    (ha : (u : O) = 1 + π ^ n * a)
    (hb : (u : O) = 1 + π ^ n * b) :
    a = b := by
  have hpow : π ^ n ≠ 0 := pow_ne_zero n hπ0
  have hmul : π ^ n * a = π ^ n * b := by
    have h : 1 + π ^ n * a = 1 + π ^ n * b := by
      rw [← ha, ← hb]
    exact add_left_cancel h
  exact mul_left_cancel₀ hpow hmul

noncomputable def chosenHigherUnitCoeff {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (u : higherUnitSubgroup π n) : O :=
  Classical.choose (show HigherUnit π n (u : Oˣ) from u.property)

theorem chosenHigherUnitCoeff_spec {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (u : higherUnitSubgroup π n) :
    ((u : Oˣ) : O) = 1 + π ^ n * chosenHigherUnitCoeff π n u :=
  Classical.choose_spec (show HigherUnit π n (u : Oˣ) from u.property)

theorem chosenHigherUnitCoeff_eq_of_repr {O : Type*} [CommRing O] [IsDomain O]
    {π : O} {n : ℕ} (hπ0 : π ≠ 0) {u : higherUnitSubgroup π n} {a : O}
    (ha : ((u : Oˣ) : O) = 1 + π ^ n * a) :
    chosenHigherUnitCoeff π n u = a :=
  higherUnit_coeff_unique hπ0 (chosenHigherUnitCoeff_spec π n u) ha

theorem higherUnitSubgroup_succ_le {O : Type*} [CommRing O]
    (π : O) (n : ℕ) :
    higherUnitSubgroup π (n + 1) ≤ higherUnitSubgroup π n := by
  rintro u ⟨a, ha⟩
  use π * a
  calc
    (u : O) = 1 + π ^ (n + 1) * a := ha
    _ = 1 + π ^ n * (π * a) := by
      rw [pow_succ']
      ring

theorem higherUnitSubgroup_zero_eq_top {O : Type*} [CommRing O]
    (π : O) :
    higherUnitSubgroup π 0 = ⊤ := by
  ext u
  constructor
  · intro _
    trivial
  · intro _
    use (u : O) - 1
    calc
      (u : O) = 1 + ((u : O) - 1) := by ring
      _ = 1 + π ^ 0 * ((u : O) - 1) := by ring

theorem higherUnitSubgroup_le_of_le {O : Type*} [CommRing O]
    (π : O) {m n : ℕ} (hmn : m ≤ n) :
    higherUnitSubgroup π n ≤ higherUnitSubgroup π m := by
  rintro u ⟨a, ha⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  use π ^ k * a
  calc
    (u : O) = 1 + π ^ (m + k) * a := ha
    _ = 1 + π ^ m * (π ^ k * a) := by
      rw [pow_add]
      ring

theorem isUnit_one_add_of_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    {x : O} (hx : x ∈ IsLocalRing.maximalIdeal O) :
    IsUnit (1 + x) := by
  have hx_nonunit : x ∈ nonunits O := (IsLocalRing.mem_maximalIdeal x).mp hx
  have hneg_nonunit : -x ∈ nonunits O := by
    rw [mem_nonunits_iff] at hx_nonunit ⊢
    exact mt (fun h => (IsUnit.neg_iff x).mp h) hx_nonunit
  have hunit : IsUnit (1 - (-x)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-x) hneg_nonunit
  simpa using hunit

def unitReduction {O : Type*} [CommRing O] (I : Ideal O) : Oˣ →* (O ⧸ I)ˣ :=
  Units.map (Ideal.Quotient.mk I).toMonoidHom

@[simp]
theorem unitReduction_apply {O : Type*} [CommRing O] (I : Ideal O) (u : Oˣ) :
    (unitReduction I u : O ⧸ I) = Ideal.Quotient.mk I (u : O) :=
  rfl

theorem unitReduction_ker_powerIdeal {O : Type*} [CommRing O]
    (π : O) (n : ℕ) :
    (unitReduction (uniformizerPowerIdeal π n)).ker = higherUnitSubgroup π n := by
  ext u
  constructor
  · intro hu
    have hval :
        Ideal.Quotient.mk (uniformizerPowerIdeal π n) (u : O) = 1 := by
      simpa [unitReduction] using congrArg Units.val hu
    have hmem : (u : O) - 1 ∈ uniformizerPowerIdeal π n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp [map_sub, hval]
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨a, ha⟩
    use a
    calc
      (u : O) = 1 + ((u : O) - 1) := by ring
      _ = 1 + π ^ n * a := by rw [ha]
  · rintro ⟨a, ha⟩
    rw [MonoidHom.mem_ker]
    ext
    change Ideal.Quotient.mk (uniformizerPowerIdeal π n) (u : O) = 1
    rw [ha]
    rw [← (Ideal.Quotient.mk (uniformizerPowerIdeal π n)).map_one]
    apply Ideal.Quotient.eq.mpr
    have hπ : π ^ n ∈ uniformizerPowerIdeal π n :=
      Ideal.subset_span (Set.mem_singleton (π ^ n))
    simpa using (uniformizerPowerIdeal π n).mul_mem_right a hπ

theorem unitReduction_ker_maximalIdeal_pow_primeElement_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (unitReduction
      ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)).ker =
      higherUnitSubgroup (primeElementInValuationSubring v hπ) n := by
  rw [← uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ n]
  exact unitReduction_ker_powerIdeal (primeElementInValuationSubring v hπ) n

theorem unitReduction_surjective_of_isLocalHom {O : Type*} [CommRing O]
    (I : Ideal O) [IsLocalHom (Ideal.Quotient.mk I)] :
    Function.Surjective (unitReduction I) := by
  exact IsLocalRing.surjective_units_map_of_local_ringHom
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective inferInstance

theorem unitReduction_isLocalHom_maximalIdeal_pow_of_pos
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLocalHom
      (Ideal.Quotient.mk
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)) := by
  have hn0 : n ≠ 0 := by
    omega
  have hpow_le :
      (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n ≤
        IsLocalRing.maximalIdeal (exponentialValuationSubring v) :=
    Ideal.pow_le_self hn0
  apply isLocalHom_of_le_jacobson
  rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]

noncomputable def unitsModPowerIdealEquivOfSurjective {O : Type*} [CommRing O]
    (π : O) (n : ℕ)
    (hsurj : Function.Surjective (unitReduction (uniformizerPowerIdeal π n))) :
    Oˣ ⧸ higherUnitSubgroup π n ≃* (O ⧸ uniformizerPowerIdeal π n)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq
      (unitReduction_ker_powerIdeal π n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (unitReduction (uniformizerPowerIdeal π n)) hsurj)

noncomputable def unitsModPowerIdealEquivOfIsLocalHom {O : Type*} [CommRing O]
    (π : O) (n : ℕ) [IsLocalHom (Ideal.Quotient.mk (uniformizerPowerIdeal π n))] :
    Oˣ ⧸ higherUnitSubgroup π n ≃* (O ⧸ uniformizerPowerIdeal π n)ˣ :=
  unitsModPowerIdealEquivOfSurjective π n
    (unitReduction_surjective_of_isLocalHom (uniformizerPowerIdeal π n))

noncomputable def unitsModMaximalIdealPowEquivOfSurjectiveNormalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ)
    (hsurj : Function.Surjective
      (unitReduction
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n))) :
    ((exponentialValuationSubring v)ˣ ⧸
        higherUnitSubgroup (primeElementInValuationSubring v hπ) n) ≃*
      (exponentialValuationSubring v ⧸
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq
      (unitReduction_ker_maximalIdeal_pow_primeElement_of_normalized
        hv hπ n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (unitReduction
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n))
      hsurj)

noncomputable def unitsModMaximalIdealPowEquivOfNormalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) {n : ℕ} (hn : 1 ≤ n) :
    ((exponentialValuationSubring v)ˣ ⧸
        higherUnitSubgroup (primeElementInValuationSubring v hπ) n) ≃*
      (exponentialValuationSubring v ⧸
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)ˣ := by
  letI : IsLocalHom
      (Ideal.Quotient.mk
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)) :=
    unitReduction_isLocalHom_maximalIdeal_pow_of_pos v hn
  exact unitsModMaximalIdealPowEquivOfSurjectiveNormalized hv hπ n
    (unitReduction_surjective_of_isLocalHom
      ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n))

theorem uniformizerPowerIdeal_le_span_singleton {O : Type*} [CommRing O]
    {π : O} {n : ℕ} (hn : 1 ≤ n) :
    uniformizerPowerIdeal π n ≤ Ideal.span ({π} : Set O) := by
  cases n with
  | zero => cases hn
  | succ n =>
      rw [uniformizerPowerIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨π ^ n, by simp [pow_succ, mul_comm]⟩

theorem uniformizerPowerIdeal_le_jacobson_bot {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    uniformizerPowerIdeal π n ≤ Ideal.jacobson (⊥ : Ideal O) := by
  have hmax : (Ideal.span ({π} : Set O)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hπ
  have hspan : Ideal.span ({π} : Set O) = IsLocalRing.maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal hmax
  exact (uniformizerPowerIdeal_le_span_singleton (π := π) hn).trans
    (by rw [hspan]; exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal O))

theorem unitReduction_isLocalHom_of_dvr {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    IsLocalHom (Ideal.Quotient.mk (uniformizerPowerIdeal π n)) :=
  isLocalHom_of_le_jacobson
    (by simpa only [Ideal.jacobson_bot] using uniformizerPowerIdeal_le_jacobson_bot hπ hn)

noncomputable def higherUnitCoeffModHom {O : Type*}
    [CommRing O] [IsDomain O] {π : O} (hπ0 : π ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    higherUnitSubgroup π n →*
      Multiplicative (O ⧸ Ideal.span ({π} : Set O)) where
  toFun u :=
    Multiplicative.ofAdd
      (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u))
  map_one' := by
    apply Multiplicative.ofAdd.injective
    change Ideal.Quotient.mk (Ideal.span ({π} : Set O))
        (chosenHigherUnitCoeff π n (1 : higherUnitSubgroup π n)) = 0
    have hcoeff :
        chosenHigherUnitCoeff π n (1 : higherUnitSubgroup π n) = 0 := by
      apply chosenHigherUnitCoeff_eq_of_repr hπ0
      change (1 : O) = 1 + π ^ n * 0
      rw [mul_zero, add_zero]
    rw [hcoeff, map_zero]
  map_mul' u v := by
    apply Multiplicative.ofAdd.injective
    let I : Ideal O := Ideal.span ({π} : Set O)
    let cu : O := chosenHigherUnitCoeff π n u
    let cv : O := chosenHigherUnitCoeff π n v
    let cuv : O := chosenHigherUnitCoeff π n (u * v)
    have hu : ((u : Oˣ) : O) = 1 + π ^ n * cu :=
      chosenHigherUnitCoeff_spec π n u
    have hv : ((v : Oˣ) : O) = 1 + π ^ n * cv :=
      chosenHigherUnitCoeff_spec π n v
    have hrepr : (((u * v : higherUnitSubgroup π n) : Oˣ) : O) =
        1 + π ^ n * (cu + cv + π ^ n * cu * cv) := by
      calc
        (((u * v : higherUnitSubgroup π n) : Oˣ) : O) =
            ((u : Oˣ) : O) * ((v : Oˣ) : O) := rfl
        _ = (1 + π ^ n * cu) * (1 + π ^ n * cv) := by rw [hu, hv]
        _ = 1 + π ^ n * (cu + cv + π ^ n * cu * cv) := by ring
    have hcuv : cuv = cu + cv + π ^ n * cu * cv :=
      chosenHigherUnitCoeff_eq_of_repr hπ0 hrepr
    change Ideal.Quotient.mk I cuv =
      Ideal.Quotient.mk I cu + Ideal.Quotient.mk I cv
    rw [hcuv]
    change Ideal.Quotient.mk I (cu + cv + π ^ n * cu * cv) =
      Ideal.Quotient.mk I (cu + cv)
    apply Ideal.Quotient.eq.mpr
    have hpow_mem : π ^ n * cu * cv ∈ I := by
      have hbase : π ^ n ∈ uniformizerPowerIdeal π n :=
        Ideal.subset_span (Set.mem_singleton (π ^ n))
      have hmem' : π ^ n * (cu * cv) ∈ I :=
        uniformizerPowerIdeal_le_span_singleton (π := π) hn
          ((uniformizerPowerIdeal π n).mul_mem_right (cu * cv) hbase)
      simpa [mul_assoc] using hmem'
    have hdiff : (cu + cv + π ^ n * cu * cv) - (cu + cv) = π ^ n * cu * cv := by
      ring
    simpa [I, hdiff]
      using hpow_mem

theorem higherUnitCoeffModHom_ker {O : Type*}
    [CommRing O] [IsDomain O] {π : O} (hπ0 : π ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    (higherUnitCoeffModHom (O := O) hπ0 n hn).ker =
      Subgroup.comap (higherUnitSubgroup π n).subtype
        (higherUnitSubgroup π (n + 1)) := by
  ext u
  constructor
  · intro hu
    have hzero :
        Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u) = 0 := by
      simpa [higherUnitCoeffModHom] using congrArg Multiplicative.toAdd hu
    have hmem : chosenHigherUnitCoeff π n u ∈ Ideal.span ({π} : Set O) := by
      exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨b, hb⟩
    change (u : Oˣ) ∈ higherUnitSubgroup π (n + 1)
    use b
    calc
      ((u : Oˣ) : O) = 1 + π ^ n * chosenHigherUnitCoeff π n u :=
        chosenHigherUnitCoeff_spec π n u
      _ = 1 + π ^ (n + 1) * b := by
        rw [hb]
        rw [pow_succ']
        ring
  · intro hu
    rw [MonoidHom.mem_ker]
    apply Multiplicative.ofAdd.injective
    change Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    change (u : Oˣ) ∈ higherUnitSubgroup π (n + 1) at hu
    rcases hu with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    apply chosenHigherUnitCoeff_eq_of_repr hπ0
    calc
      ((u : Oˣ) : O) = 1 + π ^ (n + 1) * b := hb
      _ = 1 + π ^ n * (π * b) := by
        rw [pow_succ']
        ring

theorem higherUnitCoeffModHom_surjective {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (higherUnitCoeffModHom (O := O) hπ.ne_zero n hn) := by
  intro y
  refine Multiplicative.rec ?_ y
  intro yadd
  refine Quotient.inductionOn yadd ?_
  intro a
  have hx_mem : π ^ n * a ∈ IsLocalRing.maximalIdeal O := by
    rw [hπ.maximalIdeal_eq]
    have hbase : π ^ n ∈ uniformizerPowerIdeal π n :=
      Ideal.subset_span (Set.mem_singleton (π ^ n))
    exact uniformizerPowerIdeal_le_span_singleton (π := π) hn
      ((uniformizerPowerIdeal π n).mul_mem_right a hbase)
  have hunit : IsUnit (1 + π ^ n * a) :=
    isUnit_one_add_of_mem_maximalIdeal hx_mem
  let u0 : Oˣ := hunit.unit
  have hu0 : (u0 : O) = 1 + π ^ n * a := hunit.unit_spec
  let u : higherUnitSubgroup π n :=
    ⟨u0, ⟨a, hu0⟩⟩
  refine ⟨u, ?_⟩
  apply Multiplicative.ofAdd.injective
  change Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u) =
    Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a
  rw [chosenHigherUnitCoeff_eq_of_repr hπ.ne_zero]
  exact hu0

noncomputable def higherUnitOneAdd {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    higherUnitSubgroup π n :=
  let hmem : π ^ n * a ∈ IsLocalRing.maximalIdeal O := by
    rw [hπ.maximalIdeal_eq]
    have hbase : π ^ n ∈ uniformizerPowerIdeal π n :=
      Ideal.subset_span (Set.mem_singleton (π ^ n))
    exact uniformizerPowerIdeal_le_span_singleton (π := π) hn
      ((uniformizerPowerIdeal π n).mul_mem_right a hbase)
  let hunit : IsUnit (1 + π ^ n * a) :=
    isUnit_one_add_of_mem_maximalIdeal hmem
  ⟨hunit.unit, ⟨a, hunit.unit_spec⟩⟩

theorem higherUnitOneAdd_val {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    (((higherUnitOneAdd hπ n hn a : higherUnitSubgroup π n) : Oˣ) : O) =
      1 + π ^ n * a := by
  simp [higherUnitOneAdd]

theorem chosenHigherUnitCoeff_oneAdd {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    chosenHigherUnitCoeff π n (higherUnitOneAdd hπ n hn a) = a :=
  chosenHigherUnitCoeff_eq_of_repr hπ.ne_zero
    (higherUnitOneAdd_val hπ n hn a)

theorem higherUnitCoeffModHom_oneAdd {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    higherUnitCoeffModHom (O := O) hπ.ne_zero n hn
      (higherUnitOneAdd hπ n hn a) =
        Multiplicative.ofAdd
          (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a) := by
  change
    Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O))
          (chosenHigherUnitCoeff π n (higherUnitOneAdd hπ n hn a))) =
      Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a)
  rw [chosenHigherUnitCoeff_oneAdd]

theorem higherUnitCoeffModHom_apply_of_repr {O : Type*}
    [CommRing O] [IsDomain O] {π : O} (hπ0 : π ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {u : higherUnitSubgroup π n} {a : O}
    (ha : ((u : Oˣ) : O) = 1 + π ^ n * a) :
    higherUnitCoeffModHom (O := O) hπ0 n hn u =
      Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a) := by
  change
    Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O))
          (chosenHigherUnitCoeff π n u)) =
      Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a)
  rw [chosenHigherUnitCoeff_eq_of_repr hπ0 ha]

noncomputable def higherUnitGradedPieceMulEquivResidue {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) :
    ((higherUnitSubgroup π n) ⧸
      Subgroup.comap (higherUnitSubgroup π n).subtype
        (higherUnitSubgroup π (n + 1))) ≃*
      Multiplicative (O ⧸ Ideal.span ({π} : Set O)) :=
  (QuotientGroup.quotientMulEquivOfEq
      (higherUnitCoeffModHom_ker (O := O) hπ.ne_zero n hn).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (higherUnitCoeffModHom (O := O) hπ.ne_zero n hn)
      (higherUnitCoeffModHom_surjective hπ n hn))

theorem units_reduction_kernel
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    (unitReduction (uniformizerPowerIdeal π n)).ker = higherUnitSubgroup π n :=
  unitReduction_ker_powerIdeal π n

theorem units_reduction_surjective
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (unitReduction (uniformizerPowerIdeal π n)) := by
  let : IsLocalHom (Ideal.Quotient.mk (uniformizerPowerIdeal π n)) :=
    unitReduction_isLocalHom_of_dvr hπ hn
  exact unitReduction_surjective_of_isLocalHom (uniformizerPowerIdeal π n)

noncomputable def units_quotient_equiv
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Oˣ ⧸ higherUnitSubgroup π n ≃* (O ⧸ uniformizerPowerIdeal π n)ˣ := by
  exact unitsModPowerIdealEquivOfSurjective π n
    (units_reduction_surjective hπ hn)

@[simp]
theorem units_quotient_equiv_mk
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    units_quotient_equiv hπ hn (QuotientGroup.mk u) =
      unitReduction (uniformizerPowerIdeal π n) u := by
  change QuotientGroup.kerLift (unitReduction (uniformizerPowerIdeal π n))
      ((QuotientGroup.quotientMulEquivOfEq
        (unitReduction_ker_powerIdeal π n).symm) (QuotientGroup.mk u)) =
    unitReduction (uniformizerPowerIdeal π n) u
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk (unitReduction (uniformizerPowerIdeal π n)) u

theorem higher_unit_coeff_kernel
    {O : Type*} [CommRing O] [IsDomain O]
    {π : O} (hπ0 : π ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (higherUnitCoeffModHom (O := O) hπ0 n hn).ker =
      Subgroup.comap (higherUnitSubgroup π n).subtype
        (higherUnitSubgroup π (n + 1)) :=
  higherUnitCoeffModHom_ker (O := O) hπ0 n hn

theorem higher_unit_coeff_surjective
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (higherUnitCoeffModHom (O := O) hπ.ne_zero n hn) :=
  higherUnitCoeffModHom_surjective hπ n hn

noncomputable def higher_unit_graded_equiv
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Additive
      ((higherUnitSubgroup π n) ⧸
        Subgroup.comap (higherUnitSubgroup π n).subtype
          (higherUnitSubgroup π (n + 1))) ≃+
      (O ⧸ Ideal.span ({π} : Set O)) :=
  MulEquiv.toAdditiveLeft
    (higherUnitGradedPieceMulEquivResidue hπ n hn)

end Valuations
end LubinTate

end

end Src_DotTwoTamePort074
