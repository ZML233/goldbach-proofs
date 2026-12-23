import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Locus
import Conjectures.Erdos.MerelMaximalWeil.M005
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M024
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M043
import Conjectures.Erdos.MerelMaximalWeil.M047
import Conjectures.Erdos.MerelMaximalWeil.M049

section Src_DotTwoChevalleyPort042

section ProofImplementation

open AlgebraicCurve

namespace AlgebraicCurves.Models.Proofs.Exists_isFinite_hom_proj_of_isProper

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurve
namespace FiniteMapToP1

local instance localGradedAlgebra {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra

section target
variable (K : Type u) [Field K]

private abbrev A : Type u := MvPolynomial (Fin 2) K

private abbrev 𝒜 : ℕ → Submodule K (A K) := MvPolynomial.homogeneousSubmodule (Fin 2) K

private abbrev P1 : Scheme.{u} := Proj (𝒜 K)

private lemma X_mem (i : Fin 2) : (MvPolynomial.X i : A K) ∈ 𝒜 K 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)

private scoped instance finiteType_gradeZero : Algebra.FiniteType (𝒜 K 0) (A K) := by
  classical
  refine ⟨⟨{MvPolynomial.X 0, MvPolynomial.X 1}, ?_⟩⟩
  rw [eq_top_iff]
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hC : (MvPolynomial.C r : A K) ∈ 𝒜 K 0 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_C _ r)
    have : (MvPolynomial.C r : A K) = algebraMap (𝒜 K 0) (A K) ⟨_, hC⟩ := rfl
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
    fin_cases i
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private def ev0 : 𝒜 K 0 →+* K := MvPolynomial.constantCoeff.comp (algebraMap (𝒜 K 0) (A K))

private lemma ev0_algebraMap (r : K) : ev0 K (algebraMap K (𝒜 K 0) r) = r := by
  simp [ev0, MvPolynomial.algebraMap_eq]

private lemma ev0_surjective : Function.Surjective (ev0 K) := fun r => ⟨_, ev0_algebraMap K r⟩

private def sK : Spec (.of K) ⟶ Spec (.of (𝒜 K 0)) := Spec.map (CommRingCat.ofHom (ev0 K))

private scoped instance : IsClosedImmersion (sK K) := .spec_of_surjective _ (ev0_surjective K)

end target

section curve
variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  [IsIntegral C] [SmoothOfRelativeDimension 1 c]

private def κ : K →+* C.functionField := (Spec.preimage (C.fromSpecStalk (genericPoint C) ≫ c)).hom
omit [SmoothOfRelativeDimension 1 c] in
private lemma Spec_map_κ : Spec.map (CommRingCat.ofHom (κ c)) = C.fromSpecStalk (genericPoint C) ≫
  c := by
  simp [κ]

private def g (f : C.functionField) : A K →+* C.functionField := MvPolynomial.eval₂Hom (κ c) ![1, f]
omit [SmoothOfRelativeDimension 1 c] in
private lemma isUnit_g_X0 (f : C.functionField) : IsUnit (g c f (MvPolynomial.X 0)) := by
  simp [g]

private def ψ (f : C.functionField) : HomogeneousLocalization.Away (𝒜 K) (MvPolynomial.X 0 : A K)
  →+*
    C.functionField :=
  (IsLocalization.Away.lift (MvPolynomial.X 0 : A K) (isUnit_g_X0 c f)
      (S := Localization.Away (MvPolynomial.X 0 : A K))).comp
    (algebraMap _ (Localization.Away (MvPolynomial.X 0 : A K)))

private def p (f : C.functionField) : Spec C.functionField ⟶ P1 K :=
  Spec.map (CommRingCat.ofHom (ψ c f)) ≫ Proj.awayι (𝒜 K) (MvPolynomial.X 0) (X_mem K 0) Nat.one_pos
omit [SmoothOfRelativeDimension 1 c] in
private lemma p_toSpecZero (f : C.functionField) :
    p c f ≫ Proj.toSpecZero (𝒜 K) = C.fromSpecStalk (genericPoint C) ≫ c ≫ sK K := by
  have key : (ψ c f).comp (HomogeneousLocalization.fromZeroRingHom (𝒜 K) _) =
      (κ c).comp (ev0 K) := by
    ext a
    have hh : MvPolynomial.IsHomogeneous (a : A K) 0 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mp a.2
    have htd : (a : A K).totalDegree = 0 := by
      by_cases h0 : (a : A K) = 0
      · rw [h0, MvPolynomial.totalDegree_zero]
      · exact hh.totalDegree h0
    have ha : (a : A K) = MvPolynomial.C ((a : A K).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hval : (HomogeneousLocalization.fromZeroRingHom (𝒜 K) (Submonoid.powers (MvPolynomial.X 0))
        a).val = algebraMap (A K) (Localization.Away (MvPolynomial.X 0 : A K)) (a : A K) := by
      simp only [HomogeneousLocalization.fromZeroRingHom]
      exact Localization.mk_one_eq_algebraMap _
    simp only [RingHom.comp_apply]
    change (IsLocalization.Away.lift (MvPolynomial.X 0 : A K) (isUnit_g_X0 c f))
        ((HomogeneousLocalization.fromZeroRingHom (𝒜 K) _ a).val) = κ c (ev0 K a)
    rw [hval, IsLocalization.Away.lift_eq]
    change g c f (a : A K) = κ c (MvPolynomial.constantCoeff (a : A K))
    rw [ha]
    simp [g]
  have hR : C.fromSpecStalk (genericPoint C) ≫ c ≫ sK K =
      Spec.map (CommRingCat.ofHom ((κ c).comp (ev0 K))) := by
    rw [← Category.assoc, ← Spec_map_κ c, sK, ← Spec.map_comp, CommRingCat.ofHom_comp]
  rw [hR, p, Category.assoc, Proj.awayι_toSpecZero]
  erw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact key

private def R (f : C.functionField) : C ⤏ P1 K :=
  Scheme.RationalMap.ofFunctionField (c ≫ sK K) (Proj.toSpecZero (𝒜 K)) (p c f)
    (by simpa only [Category.assoc] using p_toSpecZero c f)
include c in
private lemma valuationRing_stalk (x : C) (hx : IsClosed ({x} : Set C)) :
    ValuationRing (C.presheaf.stalk x) := by
  let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
  obtain ⟨v, hv⟩ := AlgebraicCurve.exists_place_range_stalk_eq c x hx
  refine (ValuationRing.iff_isInteger_or_isInteger (R := C.presheaf.stalk x)
    (K := C.functionField)).mpr fun y => ?_
  have key : ∀ z : C.functionField, z ∈ v.toValuationSubring →
      IsLocalization.IsInteger (C.presheaf.stalk x) z := by
    intro z hz
    have hz' : z ∈ (algebraMap (C.presheaf.stalk x) C.functionField).range := by
      rw [hv]; exact hz
    obtain ⟨r, hr⟩ := hz'
    exact RingHom.mem_rangeS.mpr ⟨r, hr⟩
  rcases v.toValuationSubring.mem_or_inv_mem y with h | h
  · exact Or.inl (key y h)
  · exact Or.inr (key _ h)

private lemma mem_domain (f : C.functionField) (x : C) (hx : IsClosed ({x} : Set C)) :
    x ∈ (R c f).domain := by
  have := valuationRing_stalk c x hx
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField)) ≫
      C.fromSpecStalk x = C.fromSpecStalk (genericPoint C) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
  have hsq := Proj.valuativeCriterion_existence (𝒜 K)
    { R := C.presheaf.stalk x
      commRing := inferInstance
      domain := inferInstance
      valuationRing := inferInstance
      K := C.functionField
      field := inferInstance
      algebra := inferInstance
      isFractionRing := inferInstance
      i₁ := p c f
      i₂ := C.fromSpecStalk x ≫ c ≫ sK K
      commSq := ⟨by rw [p_toSpecZero, ← hspec]; simp only [Category.assoc]⟩ }
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := hsq.exists_lift
  have hl₁' : Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField)) ≫ l =
      p c f := hl₁
  have hl₂' : l ≫ Proj.toSpecZero (𝒜 K) = C.fromSpecStalk x ≫ c ≫ sK K := hl₂
  let gx := Scheme.PartialMap.ofFromSpecStalk (x := x) (c ≫ sK K) (Proj.toSpecZero (𝒜 K))
    (l : Spec (C.presheaf.stalk x) ⟶ P1 K) (by simpa only [Category.assoc] using hl₂')
  have hmem : x ∈ gx.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  have hgx : gx.toRationalMap = R c f := by
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [R, Scheme.RationalMap.fromFunctionField_ofFunctionField,
      Scheme.RationalMap.fromFunctionField_toRationalMap]
    have h1 : gx.fromSpecStalkOfMem hmem = l :=
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
    have h2 : gx.domain.fromSpecStalkOfMem (genericPoint C)
        ((genericPoint_specializes _).mem_open gx.domain.2 gx.dense_domain.nonempty.choose_spec) =
        Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x) C.functionField)) ≫
          gx.domain.fromSpecStalkOfMem x hmem := by
      rw [← cancel_mono gx.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι, hspec]
    change gx.domain.fromSpecStalkOfMem (genericPoint C) _ ≫ gx.hom = p c f
    rw [h2, Category.assoc]
    change Spec.map _ ≫ gx.fromSpecStalkOfMem hmem = p c f
    rw [h1, hl₁']
  rw [← hgx]
  exact gx.le_domain_toRationalMap hmem

private lemma domain_eq_top (f : C.functionField) : (R c f).domain = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  by_cases hx : IsClosed ({x} : Set C)
  · exact mem_domain c f x hx
  · have hgen : x = genericPoint C := by
      by_contra h
      exact hx (AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c x h)
    subst hgen
    obtain ⟨y, hy⟩ := (R c f).dense_domain.nonempty
    exact ((genericPoint_spec C).mem_open_set_iff (R c f).domain.isOpen).mpr ⟨y, trivial, hy⟩

private def φ (f : C.functionField) : C ⟶ P1 K :=
  (C.topIso).inv ≫ (C.isoOfEq (domain_eq_top c f)).inv ≫ (R c f).toPartialMap.hom

private lemma ι_φ (f : C.functionField) :
    (R c f).toPartialMap.domain.ι ≫ φ c f = (R c f).toPartialMap.hom := by
  have h2 : ((R c f).toPartialMap.domain.ι ≫ C.topIso.inv) ≫ (C.isoOfEq (domain_eq_top c f)).inv =
      𝟙 _ := by
    erw [← cancel_mono (R c f).domain.ι]
    simp only [Category.assoc, Scheme.isoOfEq_inv_ι, Scheme.toIso_inv_ι, Category.comp_id]
    exact (Category.id_comp (R c f).domain.ι).symm
  erw [φ, ← Category.assoc, ← Category.assoc, h2]
  exact Category.id_comp _

private lemma fromSpecStalk_φ (f : C.functionField) :
    C.fromSpecStalk (genericPoint C) ≫ φ c f = p c f := by
  have hη : genericPoint C ∈ (R c f).toPartialMap.domain := by
    rw [show (R c f).toPartialMap.domain = ⊤ from domain_eq_top c f]; trivial
  rw [← Scheme.Opens.fromSpecStalkOfMem_ι _ _ hη, Category.assoc, ι_φ]
  have : (R c f).toPartialMap.fromFunctionField = p c f := by
    rw [← Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.RationalMap.toRationalMap_toPartialMap, R,
      Scheme.RationalMap.fromFunctionField_ofFunctionField]
  exact this

private lemma φ_toSpecZero (f : C.functionField) : φ c f ≫ Proj.toSpecZero (𝒜 K) = c ≫ sK K := by
  have : IsDominant (C.fromSpecStalk (genericPoint C)) := ⟨by
    rw [DenseRange, Scheme.range_fromSpecStalk]
    refine Dense.mono (Set.singleton_subset_iff.mpr (specializes_refl (genericPoint C))) ?_
    exact dense_iff_closure_eq.mpr (genericPoint_spec C)⟩
  apply ext_of_isDominant (C.fromSpecStalk (genericPoint C))
  rw [← Category.assoc, fromSpecStalk_φ, p_toSpecZero]

private scoped instance isProper_φ [IsProper c] (f : C.functionField) : IsProper (φ c f) := by
  have : IsProper (φ c f ≫ Proj.toSpecZero (𝒜 K)) := by rw [φ_toSpecZero]; infer_instance
  exact IsProper.of_comp (φ c f) (Proj.toSpecZero (𝒜 K))

include c in
private lemma exists_pole [IsProper c] : ∃ (f : C.functionField) (x : C), IsClosed ({x} : Set C) ∧
    f ∉ (algebraMap (C.presheaf.stalk x) C.functionField).range := by
  let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace c
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := C))
    isClosed_univ.isLocallyClosed
  rw [mem_closedPoints_iff] at hx
  obtain ⟨v, hv⟩ := AlgebraicCurve.exists_place_range_stalk_eq c x hx
  obtain ⟨f, hf⟩ : ∃ f : C.functionField, f ∉ v.toValuationSubring := by
    by_contra! h
    exact v.ne_top' (eq_top_iff.mpr fun f _ => h f)
  refine ⟨f, x, hx, fun h => hf ?_⟩
  rw [hv] at h
  exact h

private def tX : HomogeneousLocalization.Away (𝒜 K) (MvPolynomial.X 0 : A K) :=
  HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, X_mem K 1⟩, ⟨MvPolynomial.X 0, X_mem K 0⟩,
    ⟨1, pow_one _⟩⟩
omit [SmoothOfRelativeDimension 1 c] in
private lemma ψ_tX (f : C.functionField) : ψ c f tX = f := by
  change IsLocalization.Away.lift (MvPolynomial.X 0 : A K) (isUnit_g_X0 c f)
    (HomogeneousLocalization.val tX) = f
  rw [tX, HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  simp [g]

private lemma φ_genericPoint_mem (f : C.functionField) :
    φ c f (genericPoint C) ∈ Proj.basicOpen (𝒜 K) (MvPolynomial.X 0 : A K) := by
  rw [← Proj.opensRange_awayι (𝒜 K) (MvPolynomial.X 0) (X_mem K 0) Nat.one_pos]
  have : φ c f (genericPoint C) = p c f (IsLocalRing.closedPoint C.functionField) := by
    have he := congrArg (fun (g : Spec C.functionField ⟶ P1 K) =>
      g (IsLocalRing.closedPoint C.functionField)) (fromSpecStalk_φ c f)
    change φ c f (C.fromSpecStalk (genericPoint C) (IsLocalRing.closedPoint C.functionField)) = _
      at he
    rw [Scheme.fromSpecStalk_closedPoint] at he
    exact he
  rw [this]
  exact ⟨Spec.map (CommRingCat.ofHom (ψ c f)) (IsLocalRing.closedPoint C.functionField), rfl⟩

private lemma φ_pole_not_mem (f : C.functionField) (x₀ : C)
    (hf : f ∉ (algebraMap (C.presheaf.stalk x₀) C.functionField).range) :
    φ c f x₀ ∉ Proj.basicOpen (𝒜 K) (MvPolynomial.X 0 : A K) := by
  intro hmem
  set ι₀ := Proj.awayι (𝒜 K) (MvPolynomial.X 0) (X_mem K 0) Nat.one_pos with hι₀
  set lx := C.fromSpecStalk x₀ ≫ φ c f with hlx
  have hrange : Set.range lx ⊆ Set.range ι₀ := by
    rintro _ ⟨z, rfl⟩
    have hz : lx z ⤳ lx (IsLocalRing.closedPoint _) :=
      (IsLocalRing.specializes_closedPoint z).map lx.continuous
    have hcl : lx (IsLocalRing.closedPoint _) = φ c f x₀ := by
      change φ c f (C.fromSpecStalk x₀ (IsLocalRing.closedPoint (C.presheaf.stalk x₀))) = φ c f x₀
      rw [Scheme.fromSpecStalk_closedPoint]
    have hopen : IsOpen (Set.range ι₀) := ι₀.isOpenEmbedding.isOpen_range
    have hmem' : lx (IsLocalRing.closedPoint _) ∈ Set.range ι₀ := by
      rw [hcl, ← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]; exact hmem
    exact hz.mem_open hopen hmem'
  set L := IsOpenImmersion.lift ι₀ lx hrange with hL
  have hLfac : L ≫ ι₀ = lx := IsOpenImmersion.lift_fac _ _ _
  set χ := Spec.preimage L with hχdef
  have hχ : Spec.map χ = L := Spec.map_preimage L
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x₀) C.functionField)) ≫
      C.fromSpecStalk x₀ = C.fromSpecStalk (genericPoint C) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x₀)
  have hgen : Spec.map (χ ≫ C.presheaf.stalkSpecializes (genericPoint_specializes x₀)) ≫ ι₀ =
      Spec.map (CommRingCat.ofHom (ψ c f)) ≫ ι₀ := by
    rw [Spec.map_comp, Category.assoc, hχ, hLfac, hlx,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc, fromSpecStalk_φ, p, hι₀]
    rfl
  have hring : χ ≫ C.presheaf.stalkSpecializes (genericPoint_specializes x₀) =
      CommRingCat.ofHom (ψ c f) :=
    Spec.map_injective ((cancel_mono ι₀).mp hgen)
  apply hf
  refine ⟨χ.hom tX, ?_⟩
  change (C.presheaf.stalkSpecializes (genericPoint_specializes x₀)).hom (χ.hom tX) = f
  have := congrArg (fun m => CommRingCat.Hom.hom m tX) hring
  simpa [ψ_tX] using this

private lemma finite_fibre [IsProper c] (f : C.functionField) (x₀ : C) (hx₀ : IsClosed ({x₀} : Set
  C))
    (hf : f ∉ (algebraMap (C.presheaf.stalk x₀) C.functionField).range) (y : P1 K) :
    ((φ c f) ⁻¹' {y}).Finite := by
  by_cases hy : IsClosed ({y} : Set (P1 K))
  · have hcl : IsClosed ((φ c f) ⁻¹' {y}) := hy.preimage (φ c f).continuous
    have hne : ((φ c f) ⁻¹' {y})ᶜ.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      have h1 : φ c f (genericPoint C) = y := by
        have : genericPoint C ∈ (φ c f) ⁻¹' {y} := h ▸ Set.mem_univ _
        exact this
      have h2 : φ c f x₀ = y := by
        have : x₀ ∈ (φ c f) ⁻¹' {y} := h ▸ Set.mem_univ _
        exact this
      exact φ_pole_not_mem c f x₀ hf (h2 ▸ h1 ▸ φ_genericPoint_mem c f)
    have := AlgebraicCurve.finite_compl_of_isOpen c ⟨((φ c f) ⁻¹' {y})ᶜ, hcl.isOpen_compl⟩ hne
    simpa using this
  · have hx₀' := hx₀
    apply Set.Finite.subset (Set.finite_singleton (genericPoint C))
    intro z hz
    by_contra hzg
    have hzc : IsClosed ({z} : Set C) := AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c z
      hzg
    apply hy
    have : ({y} : Set (P1 K)) = (φ c f) '' {z} := by
      rw [Set.image_singleton]; exact congrArg _ hz.symm
    rw [this]
    exact (φ c f).isClosedMap _ hzc

end curve

end AlgebraicCurve.FiniteMapToP1

end
end AlgebraicCurves.Models.Proofs.Exists_isFinite_hom_proj_of_isProper

universe u

open CategoryTheory AlgebraicGeometry

open AlgebraicCurves.Models.Proofs.Exists_isFinite_hom_proj_of_isProper.AlgebraicCurve.FiniteMapToP1 in
theorem AlgebraicCurve.exists_isFinite_hom_proj_of_isProper {K : Type u} [Field K] {C :
  Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c] :
    let := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := K)
    ∃ φ : C ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K), IsFinite φ := by
  intro sharedOwner1
  obtain ⟨f, x₀, hx₀, hf⟩ := exists_pole c
  have : LocallyQuasiFinite (φ c f) := .of_finite_preimage_singleton _ (finite_fibre c f x₀ hx₀ hf)
  exact ⟨φ c f, IsFinite.of_isProper_of_locallyQuasiFinite _⟩
end ProofImplementation

end Src_DotTwoChevalleyPort042

section Src_DotTwoNeronPort109

section

namespace SchemeTheory
namespace EtaleNeighborhoods

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace FiniteEtale
open AlgebraicGeometry

theorem locallyQuasiFinite_of_formallyUnramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] : LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h₁ : RingHom.FormallyUnramified (f.appLE U V e).hom :=
    HasRingHomProperty.appLE (P := @FormallyUnramified) f inferInstance U V e
  have h₂ : RingHom.FiniteType (f.appLE U V e).hom :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance U V e
  algebraize [(f.appLE U V e).hom]
  rw [RingHom.QuasiFinite]
  have : Algebra.EssFiniteType Γ(Y, U) Γ(X, V) :=
    Algebra.EssFiniteType.of_finiteType _ _
  infer_instance

theorem isFinite_of_etale {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Etale f] [QuasiCompact f] : IsFinite f := by
  have hlqf : LocallyQuasiFinite f := locallyQuasiFinite_of_formallyUnramified f
  have hArt : IsLocallyArtinian (Spec (CommRingCat.of k)) :=
    Scheme.isLocallyArtinianScheme_Spec.mpr (inferInstanceAs (IsArtinianRing k))
  exact IsFinite.of_locallyQuasiFinite f

end FiniteEtale

end EtaleNeighborhoods
end SchemeTheory
namespace AlgebraicGeometry
universe u
open CategoryTheory CategoryTheory.Limits
open SchemeTheory.EtaleNeighborhoods.FiniteEtale in
theorem IsFinite.of_smoothOfRelativeDimension_zero_of_field
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension 0 f] [QuasiCompact f] : IsFinite f := by
  have hEt : Etale f := (Etale.iff_smoothOfRelativeDimension_zero (f := f)).mpr inferInstance
  exact isFinite_of_etale f

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace EtaleNeighborhoods

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace SeparablePoints

open Algebra

lemma exists_algHom_of_perfectField (K : Type u) [Field K] [PerfectField K]
    (S : Type u) [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    (p : Ideal S) (hp : p ≠ ⊤) :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (_ : Algebra.IsSeparable K K') (_ : S →ₐ[K] K'), True := by
  obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal p hp
  let : Field (S ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType K (S ⧸ M) := inferInstance
  have : Module.Finite K (S ⧸ M) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ M)
  have : Algebra.IsAlgebraic K (S ⧸ M) := Algebra.IsAlgebraic.of_finite K (S ⧸ M)
  have : Algebra.IsSeparable K (S ⧸ M) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact ⟨S ⧸ M, inferInstance, inferInstance, inferInstance, inferInstance,
    Ideal.Quotient.mkₐ K M, trivial⟩

lemma exists_eval_ne_zero {K : Type u} [Field K] [Infinite K] {n : ℕ}
    {h : MvPolynomial (Fin n) K} (hh : h ≠ 0) :
    ∃ a : Fin n → K, MvPolynomial.eval a h ≠ 0 := by
  by_contra! H
  exact hh (MvPolynomial.funext fun a => by simpa only [map_zero] using H a)

lemma exists_isMaximal_isSeparable_of_etale (K : Type u) [Field K] [Infinite K] (n : ℕ)
    (Sf : Type u) [CommRing Sf] [Algebra K Sf]
    [Algebra (MvPolynomial (Fin n) K) Sf] [IsScalarTower K (MvPolynomial (Fin n) K) Sf]
    [Algebra.Etale (MvPolynomial (Fin n) K) Sf] (Q₀ : Ideal Sf) [Q₀.IsPrime] :
    ∃ (M : Ideal Sf) (_ : M.IsMaximal),
      FiniteDimensional K (Sf ⧸ M) ∧ Algebra.IsSeparable K (Sf ⧸ M) := by
  classical
  have : Module.Flat (MvPolynomial (Fin n) K) Sf := inferInstance
  have : Algebra.HasGoingDown (MvPolynomial (Fin n) K) Sf := Algebra.HasGoingDown.of_flat
  have hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin n) K) Sf)) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  have hU : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin n) K) Sf))) :=
    hopen.isOpen_range
  let q₀ : PrimeSpectrum (MvPolynomial (Fin n) K) := PrimeSpectrum.comap (algebraMap (MvPolynomial
    (Fin n) K) Sf) ⟨Q₀, ‹_›⟩
  have hq₀ : q₀ ∈ Set.range (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin n) K) Sf)) := ⟨_,
    rfl⟩
  obtain ⟨_, ⟨h, rfl⟩, hq₀h, hhU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq₀ hU
  have hh0 : h ≠ 0 := by
    intro H
    rw [H] at hq₀h
    change (0 : MvPolynomial (Fin n) K) ∉ q₀.asIdeal at hq₀h
    exact hq₀h (Ideal.zero_mem _)
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hh0
  let ev : (MvPolynomial (Fin n) K) →ₐ[K] K := MvPolynomial.aeval a
  have hev : Function.Surjective ev := fun x =>
    ⟨MvPolynomial.C x, by
      simp only [ev, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]⟩
  let m : Ideal (MvPolynomial (Fin n) K) := RingHom.ker ev
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev
  have hhm : h ∉ m := by
    change ev h ≠ 0
    exact ha
  have hmD : (⟨m, hm.isPrime⟩ : PrimeSpectrum (MvPolynomial (Fin n) K)) ∈ PrimeSpectrum.basicOpen
    h := hhm
  obtain ⟨Q, hQ⟩ := hhU hmD
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q.asIdeal Q.isPrime.ne_top
  have hmM : m ≤ M.comap (algebraMap (MvPolynomial (Fin n) K) Sf) := by
    have : Q.asIdeal.comap (algebraMap (MvPolynomial (Fin n) K) Sf) = m := by
      exact congrArg PrimeSpectrum.asIdeal hQ
    rw [← this]
    exact Ideal.comap_mono hQM
  let : Field (Sf ⧸ M) := Ideal.Quotient.field M
  refine ⟨M, hM, ?_, ?_⟩
  · have : Algebra.FiniteType K (MvPolynomial (Fin n) K) := inferInstance
    have : Algebra.FiniteType (MvPolynomial (Fin n) K) Sf := inferInstance
    have : Algebra.FiniteType K Sf := Algebra.FiniteType.trans (S := (MvPolynomial (Fin n) K))
      inferInstance inferInstance
    have : Algebra.FiniteType K (Sf ⧸ M) := inferInstance
    exact finite_of_finite_type_of_isJacobsonRing K (Sf ⧸ M)
  · let κ := (MvPolynomial (Fin n) K) ⧸ m
    let : Field κ := Ideal.Quotient.field m
    let : Algebra κ (Sf ⧸ M) := (Ideal.quotientMap M (algebraMap (MvPolynomial (Fin n) K) Sf)
      hmM).toAlgebra
    have : IsScalarTower (MvPolynomial (Fin n) K) κ (Sf ⧸ M) := IsScalarTower.of_algebraMap_eq fun
      x => by
      change Ideal.Quotient.mk M (algebraMap (MvPolynomial (Fin n) K) Sf x) =
        Ideal.quotientMap M (algebraMap (MvPolynomial (Fin n) K) Sf) hmM (Ideal.Quotient.mk m x)
      rw [Ideal.quotientMap_mk]
    have : IsScalarTower K κ (Sf ⧸ M) := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap Sf (Sf ⧸ M) (algebraMap K Sf x) =
        Ideal.quotientMap M (algebraMap (MvPolynomial (Fin n) K) Sf) hmM (Ideal.Quotient.mk m
          (algebraMap K (MvPolynomial (Fin n) K) x))
      rw [Ideal.quotientMap_mk, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) Sf]
      rfl
    have : Algebra.FormallyUnramified (MvPolynomial (Fin n) K) (Sf ⧸ M) :=
      Algebra.FormallyUnramified.comp (MvPolynomial (Fin n) K) Sf (Sf ⧸ M)
    have : Algebra.FormallyUnramified κ (Sf ⧸ M) :=
      Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial (Fin n) K) κ (Sf ⧸ M)
    have : Algebra.FiniteType (MvPolynomial (Fin n) K) (Sf ⧸ M) := inferInstance
    have : Algebra.FiniteType κ (Sf ⧸ M) :=
      Algebra.FiniteType.of_restrictScalars_finiteType (MvPolynomial (Fin n) K) κ (Sf ⧸ M)
    have : Algebra.EssFiniteType κ (Sf ⧸ M) := inferInstance
    have : Algebra.IsSeparable κ (Sf ⧸ M) :=
      (Algebra.FormallyUnramified.iff_isSeparable κ (Sf ⧸ M)).mp inferInstance
    let e : κ ≃ₐ[K] K := Ideal.quotientKerAlgEquivOfSurjective hev
    have : Algebra.IsSeparable K κ :=
      Algebra.IsSeparable.of_algHom K K e.toAlgHom
    exact Algebra.IsSeparable.trans K κ (Sf ⧸ M)

lemma exists_algHom_of_smooth (K : Type u) [Field K]
    (S : Type u) [CommRing S] [Algebra K S] [Algebra.Smooth K S]
    (p : Ideal S) [p.IsPrime] :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (_ : Algebra.IsSeparable K K') (_ : S →ₐ[K] K'), True := by
  classical
  cases finite_or_infinite K with
  | inl hfin =>
    have : PerfectField K := inferInstance
    exact exists_algHom_of_perfectField K S p (Ideal.IsPrime.ne_top ‹_›)
  | inr hinf =>
    obtain ⟨f, hfp, n, _inst, htower, hstd⟩ :=
      Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (S := S) (p := p)
    have : IsScalarTower K (MvPolynomial (Fin n) K) (Localization.Away f) := htower
    have : Algebra.IsStandardEtale (MvPolynomial (Fin n) K) (Localization.Away f) := hstd
    have hp' : (Ideal.map (algebraMap S (Localization.Away f)) p).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ _ ‹_›
        ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hfp)
    obtain ⟨M, hM, hfinM, hsepM⟩ := exists_isMaximal_isSeparable_of_etale K n
      (Localization.Away f) (Ideal.map (algebraMap S (Localization.Away f)) p)
    let : Field (Localization.Away f ⧸ M) := Ideal.Quotient.field M
    exact ⟨Localization.Away f ⧸ M, inferInstance, inferInstance, hfinM, hsepM,
      (Ideal.Quotient.mkₐ K M).comp (IsScalarTower.toAlgHom K S (Localization.Away f)), trivial⟩

end SeparablePoints

end EtaleNeighborhoods
end SchemeTheory
namespace AlgebraicGeometry
universe u
open CategoryTheory CategoryTheory.Limits
open SchemeTheory.EtaleNeighborhoods
theorem exists_isSeparable_specMap_comp_eq_of_smooth_of_nonempty
    (K : Type u) [Field K] {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of K)) [Smooth g]
    [Nonempty V] :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : FiniteDimensional K K')
      (_ : Algebra.IsSeparable K K') (P : Spec (CommRingCat.of K') ⟶ V),
      P ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K K')) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨_, ⟨U, hU, rfl⟩, hvU, -⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v) isOpen_univ
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (hU.fromSpec ≫ g)
  have smoothComp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) [Smooth a] [Smooth b] :
      Smooth (a ≫ b) := inferInstance
  have openSmooth {X Y : Scheme.{u}} (a : X ⟶ Y) [IsOpenImmersion a] :
      Smooth a := inferInstance
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : Smooth hU.fromSpec := openSmooth hU.fromSpec
  have hcomp : Smooth (hU.fromSpec ≫ g) := smoothComp hU.fromSpec g
  have hsm : Smooth (Spec.map ψ) := hψ.symm ▸ hcomp
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm
  algebraize [ψ.hom]
  obtain ⟨x, -⟩ : ∃ x : Spec Γ(V, U), hU.fromSpec.base x = v := by
    have : v ∈ Set.range hU.fromSpec.base := by rw [hU.range_fromSpec]; exact hvU
    exact this
  have : x.asIdeal.IsPrime := x.isPrime
  obtain ⟨K', _, _, _, _, χ, -⟩ :=
    SeparablePoints.exists_algHom_of_smooth K Γ(V, U) x.asIdeal
  refine ⟨K', inferInstance, inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hU.fromSpec, ?_⟩
  rw [Category.assoc, ← hψ, ← Spec.map_comp]
  congr 1
  ext1
  change χ.toRingHom.comp ψ.hom = algebraMap K K'
  exact χ.comp_algebraMap

end AlgebraicGeometry
end

section

namespace SchemeTheory
namespace EtaleNeighborhoods

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace UnramifiedCharts

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

lemma appLE_comp_algebraMap_basicOpen {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (r : Γ(X, V)) :
    (algebraMap Γ(X, V) Γ(X, X.basicOpen r)).comp (f.appLE U V e).hom =
      (f.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans e)).hom := by
  rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp, Scheme.Hom.appLE_map]

lemma mem_basicOpen_of_not_mem {V : X.Opens} (hV : IsAffineOpen V) {x : X} (hx : x ∈ V)
    (r : Γ(X, V)) (hr : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ X.basicOpen r := by
  let xV : (V : Scheme.{u}) := ⟨x, hx⟩
  let z : Spec Γ(X, V) := hV.isoSpec.hom xV
  have hz : z ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen r := by
    rw [hV.fromSpec_preimage_basicOpen]
    exact hr
  have hzX : hV.fromSpec z = x :=
    congrArg (fun a : (V : Scheme.{u}) ⟶ X => a xV) hV.isoSpec_hom_fromSpec
  have hz' : hV.fromSpec z ∈ X.basicOpen r := hz
  exact hzX ▸ hz'

lemma isUnramifiedAt_of_formallyUnramified_stalkMap {x : X} (U : Y.Opens)
    (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (H : (f.stalkMap x).hom.FormallyUnramified) :
    let _ : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    Algebra.IsUnramifiedAt Γ(Y, U) (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  intro algUV
  let p := (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : q.LiesOver p :=
    ⟨(congrArg (fun zq => zq.1) (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx)).symm⟩
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  have h1 : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q) := by
    rw [← RingHom.formallyUnramified_algebraMap]
    exact (RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx)).mp H
  have h2 : Algebra.FormallyUnramified Γ(Y, U) (Localization.AtPrime p) :=
    .of_isLocalization p.primeCompl
  exact Algebra.FormallyUnramified.comp Γ(Y, U) (Localization.AtPrime p) (Localization.AtPrime q)

lemma exists_basicOpen_formallyUnramified_appLE [LocallyOfFiniteType f] {x : X} (U : Y.Opens)
    (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (H : (f.stalkMap x).hom.FormallyUnramified) :
    ∃ r : Γ(X, V), x ∈ X.basicOpen r ∧
      (f.appLE U (X.basicOpen r) ((X.basicOpen_le r).trans hVU)).hom.FormallyUnramified := by
  have := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have : Algebra.IsUnramifiedAt Γ(Y, U) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    isUnramifiedAt_of_formallyUnramified_stalkMap f U hU V hV hVU hx H
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := Γ(Y, U))
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  refine ⟨r, mem_basicOpen_of_not_mem hV hx r hrx, ?_⟩
  have := hV.isLocalization_basicOpen r
  rw [← RingHom.formallyUnramified_algebraMap] at hr
  rw [← appLE_comp_algebraMap_basicOpen f hVU r]
  convert RingHom.FormallyUnramified.respectsIso.1 _
      (IsLocalization.algEquiv (.powers r) (Localization.Away r) Γ(X, X.basicOpen r)).toRingEquiv hr
  ext a
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe,
    IsScalarTower.algebraMap_apply Γ(Y, U) Γ(X, V) (Localization.Away r), AlgEquiv.commutes,
    RingHom.algebraMap_toAlgebra]

end UnramifiedCharts

end EtaleNeighborhoods
end SchemeTheory
namespace AlgebraicGeometry
universe u
open CategoryTheory CategoryTheory.Limits
open SchemeTheory.EtaleNeighborhoods.UnramifiedCharts in
theorem exists_etale_opensInclusion_comp_of_formallyUnramified_stalkMap_of_smoothOfRelativeDimension
    {k : Type u} [Field k] {X Y : Scheme.{u}} (n : ℕ)
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension n fX] [SmoothOfRelativeDimension n fY]
    (φ : X ⟶ Y) (hφ : φ ≫ fY = fX) (x : X) (hx : (φ.stalkMap x).hom.FormallyUnramified) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ φ) := by
  subst hφ
  have hsY : Smooth fY := SmoothOfRelativeDimension.smooth n fY
  have hsX : Smooth (φ ≫ fY) := SmoothOfRelativeDimension.smooth n (φ ≫ fY)
  have : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ fY
  obtain ⟨U', hU', U₂, hU₂, hxU₂, e₂, hS⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := fY) (φ x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) hxU₂ (U₂.2.preimage φ.continuous)
  obtain ⟨r, hxr, hur⟩ := exists_basicOpen_formallyUnramified_appLE φ U₂ hU₂ V hV hVU hxV hx
  have hV₃ : IsAffineOpen (X.basicOpen r) := hV.basicOpen r
  have e₃ : X.basicOpen r ≤ (φ ≫ fY) ⁻¹ᵁ U' := by
    rw [Scheme.Hom.comp_preimage]
    exact ((X.basicOpen_le r).trans hVU).trans (Scheme.Hom.preimage_mono φ e₂)
  have hloc := HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) (φ ≫ fY) inferInstance
    ⟨U', hU'⟩ ⟨X.basicOpen r, hV₃⟩ e₃
  obtain ⟨s, hs, hsP⟩ := (RingHom.locally_iff_isLocalization
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso _).mp hloc
  obtain ⟨t, hts, htx⟩ : ∃ t ∈ s, t ∉ (hV₃.primeIdealOf ⟨x, hxr⟩).asIdeal := by
    by_contra! h
    have : Ideal.span (↑s : Set Γ(X, X.basicOpen r)) ≤ (hV₃.primeIdealOf ⟨x, hxr⟩).asIdeal :=
      Ideal.span_le.mpr h
    rw [hs, top_le_iff] at this
    exact (hV₃.primeIdealOf ⟨x, hxr⟩).isPrime.ne_top this
  have hxt : x ∈ X.basicOpen t := mem_basicOpen_of_not_mem hV₃ hxr t htx
  have hV₄ : IsAffineOpen (X.basicOpen t) := hV₃.basicOpen t
  have : IsLocalization.Away t Γ(X, X.basicOpen t) := hV₃.isLocalization_basicOpen t
  have hT : (((φ ≫ fY).appLE U' (X.basicOpen t) ((X.basicOpen_le t).trans e₃)).hom)
      |>.IsStandardSmoothOfRelativeDimension n := by
    rw [← appLE_comp_algebraMap_basicOpen]
    exact hsP t hts _
  have e₄ : X.basicOpen t ≤ φ ⁻¹ᵁ U₂ := (X.basicOpen_le t).trans ((X.basicOpen_le r).trans hVU)
  have hU4 : (φ.appLE U₂ (X.basicOpen t) e₄).hom.FormallyUnramified := by
    rw [← appLE_comp_algebraMap_basicOpen φ ((X.basicOpen_le r).trans hVU) t]
    exact RingHom.FormallyUnramified.stableUnderComposition _ _ hur
      (RingHom.formallyUnramified_algebraMap.mpr (.of_isLocalization (.powers t)))
  have hEt : (φ.appLE U₂ (X.basicOpen t) e₄).hom.Etale := by
    algebraize [(fY.appLE U' U₂ e₂).hom, (φ.appLE U₂ (X.basicOpen t) e₄).hom,
      ((φ ≫ fY).appLE U' (X.basicOpen t) ((X.basicOpen_le t).trans e₃)).hom]
    have : IsScalarTower Γ(Spec (CommRingCat.of k), U') Γ(Y, U₂) Γ(X, X.basicOpen t) :=
      IsScalarTower.of_algebraMap_eq' (by
        simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp,
          Scheme.Hom.appLE_comp_appLE])
    exact Algebra.Etale.of_formallyUnramified_of_isStandardSmoothOfRelativeDimension
      (R := Γ(Spec (CommRingCat.of k), U')) n
  refine ⟨X.basicOpen t, hxt, ?_⟩
  have : Etale (φ.resLE U₂ (X.basicOpen t) e₄) := by
    have : IsAffine _ := hU₂
    have : IsAffine _ := hV₄
    rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
    exact (RingHom.Etale.propertyIsLocal.respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso φ U₂ (X.basicOpen t) e₄)).mpr hEt
  rw [← Scheme.Hom.resLE_comp_ι φ e₄]
  infer_instance

end AlgebraicGeometry
end

end Src_DotTwoNeronPort109

section Src_DotTwoNeronPort125

section

namespace AlgebraicGeometry

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsLocallyNoetherian Y]
    (x : X) [IsIso (f.stalkMap x)] :
    ∃ U : X.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V, hV, g, hg1, hg2⟩ := spread_out_of_isGermInjective (sX := 𝟙 Y) (sY := f) (x := f x) (y
    := x)
    rfl (inv (f.stalkMap x)) (by
      rw [IsIso.hom_inv_id, Scheme.Hom.stalkMap_id]
      change 𝟙 _ = Y.presheaf.stalkSpecializes (specializes_refl (f x)) ≫ 𝟙 _
      rw [TopCat.Presheaf.stalkSpecializes_refl, Category.comp_id])
  rw [Category.comp_id] at hg2
  let W₀ : X.Opens := f ⁻¹ᵁ V
  have hxW₀ : x ∈ W₀ := hV
  have hrange : Set.range (W₀.ι ≫ f) ⊆ Set.range V.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact w.2
  let fV : (W₀ : Scheme.{u}) ⟶ V := IsOpenImmersion.lift V.ι (W₀.ι ≫ f) hrange
  have hfV : fV ≫ V.ι = W₀.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  let k : (W₀ : Scheme.{u}) ⟶ X := fV ≫ g
  have hk₀ : W₀.fromSpecStalkOfMem x hxW₀ ≫ k = W₀.fromSpecStalkOfMem x hxW₀ ≫ W₀.ι := by
    have h1 : W₀.fromSpecStalkOfMem x hxW₀ ≫ fV = Spec.map (f.stalkMap x) ≫ V.fromSpecStalkOfMem
      (f x) hV := by
      rw [← cancel_mono V.ι, Category.assoc, hfV, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
        Category.assoc,
        Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkMap_fromSpecStalk]
    change W₀.fromSpecStalkOfMem x hxW₀ ≫ fV ≫ g = _
    rw [← Category.assoc, h1, Category.assoc, ← hg1, ← Category.assoc, ← Spec.map_comp,
      IsIso.inv_hom_id,
      Spec.map_id, Category.id_comp, Scheme.Opens.fromSpecStalkOfMem_ι]
  let x₀ : (W₀ : Scheme.{u}) := ⟨x, hxW₀⟩
  have : IsLocallyNoetherian (W₀ : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian W₀.ι
  have : (W₀ : Scheme.{u}).IsGermInjectiveAt x₀ := inferInstance
  have hk : (W₀ : Scheme.{u}).fromSpecStalk x₀ ≫ k =
      (W₀ : Scheme.{u}).fromSpecStalk x₀ ≫ W₀.ι := by
    have h := hk₀
    simp only [Scheme.Opens.fromSpecStalkOfMem, Category.assoc] at h
    exact (cancel_epi (Spec.map (inv (W₀.ι.stalkMap x₀)))).mp h
  obtain ⟨W, hxW, hW⟩ := spread_out_unique_of_isGermInjective' k W₀.ι hk
  let jW : (W : Scheme.{u}) ⟶ X := W.ι ≫ W₀.ι
  let U : X.Opens := jW.opensRange
  have hxU : x ∈ U := ⟨⟨⟨x, hxW₀⟩, hxW⟩, rfl⟩
  let V' : (V : Scheme.{u}).Opens := g ⁻¹ᵁ U
  have hkW : W.ι ≫ k = jW := hW
  have hα_range : Set.range (W.ι ≫ fV) ⊆ Set.range V'.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change g ((W.ι ≫ fV) w) ∈ U
    rw [← Scheme.Hom.comp_apply, Category.assoc]
    change (W.ι ≫ k) w ∈ U
    rw [hkW]
    exact ⟨w, rfl⟩
  let α : (W : Scheme.{u}) ⟶ V' := IsOpenImmersion.lift V'.ι (W.ι ≫ fV) hα_range
  have hα : α ≫ V'.ι = W.ι ≫ fV := IsOpenImmersion.lift_fac _ _ _
  have hβ_range : Set.range (V'.ι ≫ g) ⊆ Set.range jW := by
    rintro _ ⟨v, rfl⟩
    exact v.2
  let β : (V' : Scheme.{u}) ⟶ W := IsOpenImmersion.lift jW (V'.ι ≫ g) hβ_range
  have hβ : β ≫ jW = V'.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hαβ : α ≫ β = 𝟙 _ := by
    rw [← cancel_mono jW, Category.assoc, hβ, ← Category.assoc, hα, Category.assoc,
      Category.id_comp]
    exact hkW
  have hβα : β ≫ α = 𝟙 _ := by
    rw [← cancel_mono (V'.ι ≫ V.ι), Category.assoc, ← Category.assoc α, hα, Category.assoc, hfV,
      Category.id_comp]
    rw [← Category.assoc W.ι, ← Category.assoc β, hβ, Category.assoc, hg2]
  have : IsIso α := ⟨⟨β, hαβ, hβα⟩⟩
  have hUι : U.ι = (IsOpenImmersion.isoOfRangeEq U.ι jW (by rw [Scheme.Opens.range_ι]; rfl)).hom ≫
    jW :=
    (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _).symm
  refine ⟨U, hxU, ?_⟩
  have hjWf : jW ≫ f = α ≫ V'.ι ≫ V.ι := by
    rw [← Category.assoc α, hα]
    simp only [jW, Category.assoc, hfV]
  rw [hUι, Category.assoc, hjWf]
  infer_instance

end AlgebraicGeometry
end

section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem exists_opens_comp_eq_base_eq_of_isLocalHom
    {X Y Y' : Scheme.{u}} (U : X.Opens) (α : (U : Scheme.{u}) ⟶ Y) (z : X) (hzU : z ∈ U)
    [X.IsGermInjectiveAt z]
    (β : Y' ⟶ Y) [LocallyOfFiniteType β]
    {O : Type u} [CommRing O] [IsLocalRing O]
    (ℓ₀ : Spec (CommRingCat.of O) ⟶ Y) (ℓ : Spec (CommRingCat.of O) ⟶ Y') (hℓ : ℓ ≫ β = ℓ₀)
    (φ : CommRingCat.of O ⟶ X.presheaf.stalk z) [IsLocalHom φ.hom]
    (hφ : Spec.map φ ≫ ℓ₀ = U.fromSpecStalkOfMem z hzU ≫ α) :
    ∃ (U' : X.Opens) (hU' : U' ≤ U) (hzU' : z ∈ U') (α' : (U' : Scheme.{u}) ⟶ Y'),
      α' ≫ β = X.homOfLE hU' ≫ α ∧ α'.base ⟨z, hzU'⟩ = ℓ.base (IsLocalRing.closedPoint O) := by
  let zU : (U : Scheme.{u}) := ⟨z, hzU⟩
  have : (U : Scheme.{u}).IsGermInjectiveAt zU := by
    have hzz : U.ι.base zU = z := rfl
    apply (isGermInjectiveAt_iff_of_isOpenImmersion (f := U.ι)
      (x := zU)).mp
    rw [hzz]
    infer_instance
  let w : Spec ((U : Scheme.{u}).presheaf.stalk zU) ⟶ Y' := Spec.map (U.ι.stalkMap zU)
    ≫ Spec.map φ ≫ ℓ
  have hUfrom : Spec.map (U.ι.stalkMap zU) ≫ U.fromSpecStalkOfMem z hzU = (U :
    Scheme.{u}).fromSpecStalk zU := by
    change Spec.map (U.ι.stalkMap zU) ≫
      Spec.map (inv (U.ι.stalkMap zU)) ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp, IsIso.inv_hom_id, Spec.map_id, Category.id_comp]
  have hw : w ≫ β = (U : Scheme.{u}).fromSpecStalk zU ≫ α := by
    simp only [w, Category.assoc, hℓ]
    erw [hφ, ← Category.assoc, hUfrom]
  obtain ⟨W, hzW, g, hg₁, hg₂⟩ := spread_out_of_isGermInjective' α β w hw
  have hzW' : z ∈ U.ι ''ᵁ W := (Scheme.Opens.mem_ι_image_iff (x := zU)).mpr hzW
  let zW : (W : Scheme.{u}) := ⟨zU, hzW⟩
  let zV : (U.ι ''ᵁ W : X.Opens).toScheme := ⟨z, hzW'⟩
  refine ⟨U.ι ''ᵁ W, Scheme.Opens.ι_image_le U W, hzW', (U.ι.isoImage W).inv ≫ g, ?_, ?_⟩
  · rw [Category.assoc, hg₂, ← Category.assoc]
    congr 1
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.isoImage_inv_ι, Scheme.homOfLE_ι]
  · have hpt : ((U.ι.isoImage W).inv ≫ g).base zV = g.base zW := by
      rw [Scheme.Hom.comp_apply]
      congr 1
      have h1 : ((U.ι.isoImage W).inv ≫ W.ι).base zV = zU := by
        apply U.ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, Category.assoc, Scheme.Hom.isoImage_inv_ι]
        rfl
      apply W.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, h1]
      rfl
    rw [hpt]
    let cU : Spec ((U : Scheme.{u}).presheaf.stalk zU) := IsLocalRing.closedPoint _
    have h2 : g zW = w cU := by
      rw [hg₁, Scheme.Hom.comp_apply]
      apply congrArg g
      apply W.ι.isOpenEmbedding.injective
      change zU = (W.fromSpecStalkOfMem zU hzW ≫ W.ι) cU
      rw [Scheme.Opens.fromSpecStalkOfMem_ι]
      exact Scheme.fromSpecStalk_closedPoint.symm
    rw [h2]
    change ℓ ((Spec.map φ) ((Spec.map (U.ι.stalkMap zU)) cU)) =
      ℓ (IsLocalRing.closedPoint O)
    apply congrArg ℓ
    have e1 : (Spec.map (U.ι.stalkMap zU)) cU =
        IsLocalRing.closedPoint (X.presheaf.stalk z) :=
      IsLocalRing.comap_closedPoint (U.ι.stalkMap zU).hom
    rw [e1]
    exact IsLocalRing.comap_closedPoint φ.hom

end AlgebraicGeometry
end

section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem isIso_morphismRestrict_of_isOpenImmersion_of_range_eq
    {P P' : Scheme.{u}} (β : P' ⟶ P) (U : P.Opens) (s : (U : Scheme.{u}) ⟶ P') [IsOpenImmersion s]
    (hsβ : s ≫ β = U.ι) (hsr : Set.range s.base = β.base ⁻¹' (U : Set P)) :
    IsIso (β ∣_ U) := by
  have hr : Set.range s.base = Set.range (β ⁻¹ᵁ U).ι.base := by
    rw [hsr, Scheme.Opens.range_ι]; rfl
  let e := IsOpenImmersion.isoOfRangeEq s (β ⁻¹ᵁ U).ι hr
  have he : e.hom ≫ (β ⁻¹ᵁ U).ι = s := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h1 : e.hom ≫ (β ∣_ U) = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, he, hsβ,
      Category.id_comp]
  have h2 : β ∣_ U = e.inv := by
    rw [← Category.id_comp (β ∣_ U), ← e.inv_hom_id, Category.assoc, h1, Category.comp_id]
  rw [h2]
  infer_instance

end AlgebraicGeometry
end

section

namespace AlgebraicGeometry

open CategoryTheory AlgebraicGeometry

universe u

namespace OpenImmNearDVR

theorem main
    {U W : Scheme.{u}} (v : U ⟶ W) [LocallyOfFiniteType v] [IsLocallyNoetherian W]
    (x : U) [IsDomain (U.presheaf.stalk x)] [IsDiscreteValuationRing (U.presheaf.stalk x)]
    (π : W.presheaf.stalk (v.base x)) (hπ0 : π ≠ 0) (hπ : (Ideal.span {π}).IsPrime)
    (hfrac : let : Algebra (W.presheaf.stalk (v.base x)) (FractionRing (U.presheaf.stalk x)) :=
        ((algebraMap (U.presheaf.stalk x) (FractionRing (U.presheaf.stalk x))).comp (v.stalkMap
          x).hom).toAlgebra
      IsFractionRing (W.presheaf.stalk (v.base x)) (FractionRing (U.presheaf.stalk x)))
    (hfs : let : Algebra (W.presheaf.stalk (v.base x)) (U.presheaf.stalk x) := (v.stalkMap
      x).hom.toAlgebra
      Algebra.FormallySmooth (W.presheaf.stalk (v.base x)) (U.presheaf.stalk x)) :
    ∃ V : U.Opens, x ∈ V ∧ IsOpenImmersion (V.ι ≫ v) := by
  classical
  let O := U.presheaf.stalk x
  let O' := W.presheaf.stalk (v.base x)
  let F := FractionRing O
  let φ : O' →+* O := (v.stalkMap x).hom
  let instOO : Algebra O' O := φ.toAlgebra
  let instOF : Algebra O' F := ((algebraMap O F).comp φ).toAlgebra
  have instT : @IsScalarTower O' O F instOO.toSMul Algebra.toSMul instOF.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsFractionRing O' F := hfrac
  have hφF : Function.Injective (algebraMap O' F) := IsFractionRing.injective O' F
  have hinj : Function.Injective (algebraMap O' O) := by
    intro a b hab
    apply hφF
    change algebraMap O F (φ a) = algebraMap O F (φ b)
    exact congrArg (algebraMap O F) hab
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU₀, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (v.base x)) isOpen_univ
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV₀, hle⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ v ⁻¹ᵁ U₀ from hxU₀) (v ⁻¹ᵁ U₀).2
  have e : V₀ ≤ v ⁻¹ᵁ U₀ := hle
  let A := Γ(W, U₀)
  let B := Γ(U, V₀)
  let instAB : Algebra A B := (v.appLE U₀ V₀ e).hom.toAlgebra
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  have hft : (v.appLE U₀ V₀ e).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) v inferInstance ⟨U₀, hU₀⟩ ⟨V₀, hV₀⟩ e
  have : Algebra.FiniteType A B := hft
  have : Algebra.FinitePresentation A B := (Algebra.FinitePresentation.of_finiteType).mp
    inferInstance
  let 𝔓 := hV₀.primeIdealOf ⟨x, hxV₀⟩
  have hsmooth : 𝔓 ∈ Algebra.smoothLocus A B := by
    rw [← formallySmooth_stalkMap_iff U₀ hU₀ V₀ hV₀ e hxV₀]
    exact hfs
  have : Algebra.IsSmoothAt A 𝔓.asIdeal := hsmooth
  obtain ⟨s, hs𝔓, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth A 𝔓.asIdeal
  have : Algebra.Smooth A (Localization.Away s) := hsm
  let instBO : Algebra B O := TopCat.Presheaf.algebra_section_stalk U.presheaf (⟨x, hxV₀⟩ : V₀)
  have hlocO : IsLocalization.AtPrime O 𝔓.asIdeal := hV₀.isLocalization_stalk ⟨x, hxV₀⟩
  let instAO : Algebra A O := ((algebraMap B O).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let instAO' : Algebra A O' := TopCat.Presheaf.algebra_section_stalk W.presheaf (⟨v.base x, hxU₀⟩
    : U₀)
  have hlocO' : IsLocalization.AtPrime O' (hU₀.primeIdealOf ⟨v.base x, hxU₀⟩).asIdeal :=
    hU₀.isLocalization_stalk ⟨v.base x, hxU₀⟩
  have htower : ∀ a : A, algebraMap O' O (algebraMap A O' a) = algebraMap A O a := by
    intro a
    change (v.stalkMap x).hom ((W.presheaf.germ U₀ (v.base x) hxU₀).hom a) =
      (U.presheaf.germ V₀ x hxV₀).hom ((v.appLE U₀ V₀ e).hom a)
    have hv := congrArg (fun ψ => ψ.hom a) (Scheme.Hom.germ_stalkMap v U₀ x hxU₀)
    have hr := congrArg (fun ψ => ψ.hom ((v.app U₀).hom a))
      (U.presheaf.germ_res (homOfLE e) x hxV₀)
    exact hv.trans hr.symm
  have : IsScalarTower A O' O := IsScalarTower.of_algebraMap_eq fun a => (htower a).symm
  let Bs := Localization.Away s
  let 𝔓s : Ideal Bs := Ideal.map (algebraMap B Bs) 𝔓.asIdeal
  have hdisj : Disjoint (Submonoid.powers s : Set B) ↑𝔓.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime s).mpr hs𝔓
  have h𝔓s : 𝔓s.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) Bs _
    inferInstance hdisj
  have hcomap : 𝔓s.comap (algebraMap B Bs) = 𝔓.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) Bs inferInstance hdisj
  let O₂ := Localization.AtPrime 𝔓s
  have : IsLocalization.AtPrime O₂ 𝔓.asIdeal := by
    have h := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers s) O₂ 𝔓s
    convert h using 2
    exact hcomap.symm
  have : Module.Flat A Bs := inferInstance
  have : Module.Flat Bs O₂ := IsLocalization.flat O₂ 𝔓s.primeCompl
  have : Module.Flat A O₂ := Module.Flat.trans A Bs O₂
  let eO : O₂ ≃ₐ[B] O := IsLocalization.algEquiv 𝔓.asIdeal.primeCompl O₂ O
  have : Module.Flat A O :=
    Module.Flat.of_linearEquiv ((eO.restrictScalars A).toLinearEquiv).symm
  have : Module.Flat O' O :=
    (Module.flat_iff_of_isLocalization O' (hU₀.primeIdealOf ⟨v.base x, hxU₀⟩).asIdeal.primeCompl
      O).mpr inferInstance
  have : IsLocalHom (algebraMap O' O) := inferInstanceAs (IsLocalHom (v.stalkMap x).hom)
  have hbij : Function.Bijective (algebraMap O' O) :=
    IsDiscreteValuationRing.bijective_algebraMap_of_flat_of_isLocalHom_of_isFractionRing
      (O' := O') (O := O) (F := F) hinj π hπ0 hπ
  have : IsIso (v.stalkMap x) := by
    have : v.stalkMap x = (RingEquiv.ofBijective φ hbij).toCommRingCatIso.hom := by
      ext a; rfl
    rw [this]
    infer_instance
  exact AlgebraicGeometry.exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType v x

end OpenImmNearDVR

theorem exists_isOpenImmersion_of_formallySmooth_stalk_of_isFractionRing_of_isDiscreteValuationRing
    {U W : Scheme.{u}} (v : U ⟶ W) [LocallyOfFiniteType v] [IsLocallyNoetherian W]
    (x : U) [IsDomain (U.presheaf.stalk x)] [IsDiscreteValuationRing (U.presheaf.stalk x)]
    (π : W.presheaf.stalk (v.base x)) (hπ0 : π ≠ 0) (hπ : (Ideal.span {π}).IsPrime)
    (hfrac : let : Algebra (W.presheaf.stalk (v.base x)) (FractionRing (U.presheaf.stalk x)) :=
        ((algebraMap (U.presheaf.stalk x) (FractionRing (U.presheaf.stalk x))).comp (v.stalkMap
          x).hom).toAlgebra
      IsFractionRing (W.presheaf.stalk (v.base x)) (FractionRing (U.presheaf.stalk x)))
    (hfs : let : Algebra (W.presheaf.stalk (v.base x)) (U.presheaf.stalk x) := (v.stalkMap
      x).hom.toAlgebra
      Algebra.FormallySmooth (W.presheaf.stalk (v.base x)) (U.presheaf.stalk x)) :
    ∃ V : U.Opens, x ∈ V ∧ IsOpenImmersion (V.ι ≫ v) :=
  OpenImmNearDVR.main v x π hπ0 hπ hfrac hfs

end AlgebraicGeometry
end

section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem Smooth.snd_apply_eq_and_exists_isOpenImmersion_homOfLE_comp_of_formallySmooth_stalk
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Z X Y : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R)) (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) [Smooth z] [Smooth f] [Smooth g] [LocallyOfFiniteType g]
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint
      R → y = η)
    (yT : ↑Y) (hyT : g.base yT = IsLocalRing.closedPoint R)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z g) (hv₁ : v ≫ pullback.fst z g = U₀.ι ≫ pullback.fst z f)
    (hgen : yT ⤳ (v ≫ pullback.snd z g).base ⟨η, hηU⟩)
    (hdom : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
    (hdom' : IsDomain ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)))
    (hfrac : let : Algebra ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ :
      Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) (FractionRing ((U₀ :
          Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ :
        Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))
    (hfs : let : Algebra ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ :
      Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := (v.stalkMap ⟨η, hηU⟩).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z g).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ :
        Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :
    (v ≫ pullback.snd z g).base ⟨η, hηU⟩ = yT ∧
      ∃ (U₁ : (pullback z f).Opens) (_ : η ∈ U₁) (h₁ : U₁ ≤ U₀),
        IsOpenImmersion ((pullback z f).homOfLE h₁ ≫ v) := by
  classical
  set x : ↥(U₀ : Scheme.{u}) := ⟨η, hηU⟩ with hx
  have hU₀ι : ∀ u : ↥(U₀ : Scheme.{u}), U₀.ι.base u = u.1 := fun u => rfl
  have hQ : v ≫ pullback.fst z g ≫ z = U₀.ι ≫ pullback.fst z f ≫ z := by rw [← Category.assoc,
    hv₁, Category.assoc]
  have hxs : (U₀.ι ≫ pullback.fst z f ≫ z).base x = IsLocalRing.closedPoint R := by
    rw [Scheme.Hom.comp_apply]; exact hη
  have hxmax : ∀ y : ↥(U₀ : Scheme.{u}), y ⤳ x → (U₀.ι ≫ pullback.fst z f ≫ z).base y =
    IsLocalRing.closedPoint R →
      y = x := by
    intro y hy hys
    apply U₀.ι.isOpenEmbedding.injective
    rw [Scheme.Hom.comp_apply] at hys
    exact hmax _ (hy.map U₀.ι.continuous) hys
  obtain ⟨_, hdvr⟩ :=
    AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R (U₀.ι ≫
      pullback.fst z f ≫ z)
      x hxs hxmax
  have : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk x) := hdom
  have : IsDiscreteValuationRing ((U₀ : Scheme.{u}).presheaf.stalk x) := hdvr
  obtain ⟨ϖ, hϖirr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖirr
  have hvxs : (pullback.fst z g ≫ z).base (v.base x) = IsLocalRing.closedPoint R := by
    rw [← Scheme.Hom.comp_apply, hQ]; exact hxs
  let algQ : Algebra R ((pullback z g).presheaf.stalk (v.base x)) := NeronModelInfra.stalkAlgebra
    (pullback.fst z g ≫ z) (v.base x)
  obtain ⟨hπ0, hπ⟩ :=
    AlgebraicGeometry.Smooth.algebraMap_stalk_ne_zero_and_isPrime_span_of_apply_eq_closedPoint ϖ hϖ
      (pullback.fst z g ≫ z) (v.base x) hvxs
      (NeronModelInfra.fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (pullback.fst z g ≫
        z) (v.base x))
  have : LocallyOfFiniteType (v ≫ pullback.fst z g ≫ z) := by rw [hQ]; infer_instance
  have : LocallyOfFiniteType v := locallyOfFiniteType_of_comp v (pullback.fst z g ≫ z)
  have : IsLocallyNoetherian (pullback z g) := LocallyOfFiniteType.isLocallyNoetherian
    (pullback.fst z g ≫ z)
  have : IsDomain ((pullback z g).presheaf.stalk (v.base x)) := hdom'
  obtain ⟨V₁, hxV₁, hV₁⟩ :=
    exists_isOpenImmersion_of_formallySmooth_stalk_of_isFractionRing_of_isDiscreteValuationRing
      v x (algebraMap R _ ϖ) hπ0 hπ hfrac hfs
  let U₁ : (pullback z f).Opens := U₀.ι ''ᵁ V₁
  have h₁ : U₁ ≤ U₀ := Scheme.Opens.ι_image_le U₀ V₁
  have hηU₁ : η ∈ U₁ := ⟨x, hxV₁, rfl⟩
  have hhom : (pullback z f).homOfLE h₁ = (U₀.ι.isoImage V₁).inv ≫ V₁.ι := by
    rw [← cancel_mono U₀.ι, Scheme.homOfLE_ι, Category.assoc, Scheme.Hom.isoImage_inv_ι]
  have hv : IsOpenImmersion ((pullback z f).homOfLE h₁ ≫ v) := by
    rw [hhom, Category.assoc]; infer_instance
  refine ⟨?_, U₁, hηU₁, h₁, hv⟩
  have hgen₁ : GeneralizingMap ((pullback z f).homOfLE h₁ ≫ v).base :=
    Topology.IsOpenEmbedding.generalizingMap ((pullback z f).homOfLE h₁ ≫ v).isOpenEmbedding
  have hgen₂ : GeneralizingMap (pullback.snd z g).base := Flat.generalizingMap _
  have hgenq := hgen₁.comp hgen₂
  set x₁ : ↥(U₁ : Scheme.{u}) := ⟨η, hηU₁⟩ with hx₁
  have hx₁x : ((pullback z f).homOfLE h₁).base x₁ = x := by
    apply U₀.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    rfl
  have hstr : U₁.ι ≫ pullback.fst z f ≫ z = ((pullback z f).homOfLE h₁ ≫ v) ≫ pullback.snd z g ≫ g
    := by
    rw [← Scheme.homOfLE_ι (pullback z f) h₁, Category.assoc, ← hQ, pullback.condition,
      Category.assoc]
  have key : ∀ y' : ↥Y, y' ⤳ (pullback.snd z g).base (v.base x) → g.base y' =
    IsLocalRing.closedPoint R →
      y' = (pullback.snd z g).base (v.base x) := by
    intro y' hy' hy's
    have hy'' : y' ⤳ ((pullback.snd z g).base ∘ ((pullback z f).homOfLE h₁ ≫ v).base) x₁ := by
      rwa [Function.comp_apply, Scheme.Hom.comp_apply, hx₁x]
    obtain ⟨x', hx'x₁, hx'y⟩ := hgenq hy''
    have hsp : U₁.ι.base x' ⤳ η := hx'x₁.map U₁.ι.continuous
    have hx's : (pullback.fst z f ≫ z).base (U₁.ι.base x') = IsLocalRing.closedPoint R := by
      rw [← Scheme.Hom.comp_apply, hstr, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ←
        Function.comp_apply
        (f := ⇑(ConcreteCategory.hom (pullback.snd z g).base)), hx'y]
      exact hy's
    have hx'η : U₁.ι.base x' = η := hmax _ hsp hx's
    have hx'eq : x' = x₁ := U₁.ι.isOpenEmbedding.injective hx'η
    rw [← hx'y, hx'eq, Function.comp_apply, Scheme.Hom.comp_apply, hx₁x]
  rw [Scheme.Hom.comp_apply] at hgen ⊢
  exact (key yT hgen hyT).symm

end AlgebraicGeometry
end

end Src_DotTwoNeronPort125

section Src_DotTwoNeronPort211

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Opposite TopologicalSpace

variable {R : Type u} [CommRing R] {V : Scheme.{u}}

namespace Scheme.OrderedAffineCover

def preimage {Z : Scheme.{u}} (i : Z ⟶ V) [IsClosedImmersion i] (K : V.OrderedAffineCover) :
    Z.OrderedAffineCover where
  ι := K.ι
  U j := i ⁻¹ᵁ K.U j
  isAffineOpen j := (K.isAffineOpen j).preimage i
  iSup_eq_top := Scheme.Hom.iSup_preimage_eq_top i K.iSup_eq_top

@[simp] theorem preimage_U {Z : Scheme.{u}} (i : Z ⟶ V) [IsClosedImmersion i] (K :
  V.OrderedAffineCover) (j : K.ι) :
    (K.preimage i).U j = i ⁻¹ᵁ K.U j := rfl

end Scheme.OrderedAffineCover

namespace OModulePresheaf

variable {π : V ⟶ Spec (.of R)}

def prod (F G : OModulePresheaf π) : OModulePresheaf π where
  obj U := F.obj U × G.obj U
  module U := inferInstance
  moduleSections U := Prod.instModule
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    exact ⟨fun r a x => Prod.ext (smul_assoc r a x.1) (smul_assoc r a x.2)⟩
  res h := (F.res h).prodMap (G.res h)
  res_smul h a x := Prod.ext (F.res_smul h a x.1) (G.res_smul h a x.2)
  res_refl U := LinearMap.ext fun x =>
    Prod.ext (LinearMap.congr_fun (F.res_refl U) x.1) (LinearMap.congr_fun (G.res_refl U) x.2)
  res_comp h h' := LinearMap.ext fun x =>
    Prod.ext (LinearMap.congr_fun (F.res_comp h h') x.1) (LinearMap.congr_fun (G.res_comp h h') x.2)

def fstHom (F G : OModulePresheaf π) : Hom (F.prod G) F := ⟨fun _U => LinearMap.fst R _ _, fun _ _
    _ => rfl, fun _ => rfl⟩

def sndHom (F G : OModulePresheaf π) : Hom (F.prod G) G := ⟨fun _U => LinearMap.snd R _ _, fun _ _
    _ => rfl, fun _ => rfl⟩

@[simp] theorem prod_obj (F G : OModulePresheaf π) (U : V.Opens) : (F.prod G).obj U = (F.obj U ×
  G.obj U) := rfl
@[simp] theorem fstHom_app (F G : OModulePresheaf π) (U : V.Opens) (x : (F.prod G).obj U) :
  (F.fstHom G).app U x = x.1 := rfl
@[simp] theorem sndHom_app (F G : OModulePresheaf π) (U : V.Opens) (x : (F.prod G).obj U) :
  (F.sndHom G).app U x = x.2 := rfl

def pow (F : OModulePresheaf π) (n : ℕ) : OModulePresheaf π where
  obj U := Fin n → F.obj U
  module U := inferInstance
  moduleSections U := Pi.module _ _ _
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    exact ⟨fun r a x => funext fun j => smul_assoc r a (x j)⟩
  res h := LinearMap.compLeft (F.res h) (Fin n)
  res_smul h a x := funext fun j => F.res_smul h a (x j)
  res_refl U := LinearMap.ext fun x => funext fun j => LinearMap.congr_fun (F.res_refl U) (x j)
  res_comp h h' := LinearMap.ext fun x => funext fun j => LinearMap.congr_fun (F.res_comp h h') (x
    j)

@[simp] theorem pow_obj (F : OModulePresheaf π) (n : ℕ) (U : V.Opens) : (F.pow n).obj U = (Fin n →
  F.obj U) := rfl
theorem pow_res_apply (F : OModulePresheaf π) (n : ℕ) {U U' : V.Opens} (h : U ≤ U') (x : (F.pow
    n).obj U') (j : Fin n) :
    (F.pow n).res h x j = F.res h (x j) := rfl

variable (π) in

def zero : OModulePresheaf π where
  obj _ := PUnit.{u + 1}
  module _ := inferInstance
  moduleSections _ := inferInstance
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    exact ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  res _ := 0
  res_smul _ _ _ := Subsingleton.elim _ _
  res_refl _ := Subsingleton.elim _ _
  res_comp _ _ := Subsingleton.elim _ _

instance (U : V.Opens) : Subsingleton ((zero π).obj U) := inferInstanceAs (Subsingleton PUnit.{u +
  1})

def restrOpen (F : OModulePresheaf π) (W₀ : V.Opens) : OModulePresheaf π where
  obj U := F.obj (U ⊓ W₀)
  module U := inferInstance
  moduleSections U := Module.compHom _ (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := Scheme.TwoAffineOpenCover.algebraOfHom π (U ⊓ W₀)
    let : Module Γ(V, U) (F.obj (U ⊓ W₀)) :=
      Module.compHom _ (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom
    refine ⟨fun r a x => ?_⟩
    change (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom (r • a) • x
      = r • ((V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom a • x)
    rw [Algebra.smul_def, map_mul, mul_smul,
      show (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom (algebraMap R Γ(V, U) r)
        = algebraMap R Γ(V, U ⊓ W₀) r from (Scheme.TwoAffineOpenCover.restrictAlgHom π
          inf_le_left).commutes r,
      algebraMap_smul]
  res h := F.res (inf_le_inf_right W₀ h)
  res_smul {U U'} h a x := by
    change F.res _ ((V.presheaf.map (homOfLE (inf_le_left : U' ⊓ W₀ ≤ U')).op).hom a • x)
      = (V.presheaf.map (homOfLE (inf_le_left : U ⊓ W₀ ≤ U)).op).hom
          ((V.presheaf.map (homOfLE h).op).hom a) • F.res (inf_le_inf_right W₀ h) x
    rw [F.res_smul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply (g := V.presheaf.map _),
      ← V.presheaf.map_comp, ← V.presheaf.map_comp]
    rfl
  res_refl U := F.res_refl (U ⊓ W₀)
  res_comp h h' := F.res_comp (inf_le_inf_right W₀ h) (inf_le_inf_right W₀ h')

@[simp] theorem restrOpen_obj (F : OModulePresheaf π) (W₀ U : V.Opens) : (F.restrOpen W₀).obj U =
  F.obj (U ⊓ W₀) := rfl
theorem restrOpen_res (F : OModulePresheaf π) (W₀ : V.Opens) {U U' : V.Opens} (h : U ≤ U') :
    (F.restrOpen W₀).res h = F.res (inf_le_inf_right W₀ h) := rfl

section KerImCoker

variable {F G : OModulePresheaf π} (φ : Hom F G)

abbrev submoduleSections (U : V.Opens) {M : OModulePresheaf π} (p : Submodule R (M.obj U))
    (hp : ∀ (a : Γ(V, U)) (x : M.obj U), x ∈ p → a • x ∈ p) : Module Γ(V, U) p :=
  letI : SMul Γ(V, U) p := ⟨fun a x => ⟨a • x.1, hp a x.1 x.2⟩⟩
  Function.Injective.module Γ(V, U) ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ Subtype.val_injective
    (fun _ _ => rfl)

theorem range_smul_mem (U : V.Opens) (a : Γ(V, U)) (x : G.obj U) (hx : x ∈ LinearMap.range (φ.app
    U)) :
    a • x ∈ LinearMap.range (φ.app U) := by
  obtain ⟨s, rfl⟩ := hx; exact ⟨a • s, φ.app_smul U a s⟩

theorem ker_smul_mem (U : V.Opens) (a : Γ(V, U)) (x : F.obj U) (hx : x ∈ LinearMap.ker (φ.app U)) :
    a • x ∈ LinearMap.ker (φ.app U) :=
  LinearMap.mem_ker.mpr ((φ.app_smul U a x).trans (by rw [LinearMap.mem_ker.mp hx, smul_zero]))

def ker : OModulePresheaf π where
  obj U := LinearMap.ker (φ.app U)
  module U := inferInstance
  moduleSections U := submoduleSections U _ (ker_smul_mem φ U)
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := submoduleSections U _ (ker_smul_mem φ U)
    exact ⟨fun r a x => Subtype.ext (smul_assoc r a x.1)⟩
  res h := (F.res h).restrict fun x hx => LinearMap.mem_ker.mpr <|
    (φ.naturality_apply h x).trans ((congrArg (G.res h) (LinearMap.mem_ker.mp hx)).trans (map_zero
      _))
  res_smul h a x := Subtype.ext (F.res_smul h a x.1)
  res_refl U := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (F.res_refl U) x.1)
  res_comp h h' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (F.res_comp h h') x.1)

def im : OModulePresheaf π where
  obj U := LinearMap.range (φ.app U)
  module U := inferInstance
  moduleSections U := submoduleSections U _ (range_smul_mem φ U)
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := submoduleSections U _ (range_smul_mem φ U)
    exact ⟨fun r a x => Subtype.ext (smul_assoc r a x.1)⟩
  res h := (G.res h).restrict fun x ⟨s, hs⟩ => ⟨F.res h s, hs ▸ φ.naturality_apply h s⟩
  res_smul h a x := Subtype.ext (G.res_smul h a x.1)
  res_refl U := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (G.res_refl U) x.1)
  res_comp h h' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (G.res_comp h h') x.1)

abbrev cokerModuleSections (U : V.Opens) : Module Γ(V, U) (G.obj U ⧸ LinearMap.range
  (φ.app U)) :=
  letI : SMul Γ(V, U) (G.obj U ⧸ LinearMap.range (φ.app U)) :=
    ⟨fun a => Quotient.map' (a • ·) fun x y hxy => (Submodule.quotientRel_def _).mpr <| by
      rw [← smul_sub]; exact range_smul_mem φ U a _ ((Submodule.quotientRel_def _).mp hxy)⟩
  Function.Surjective.module Γ(V, U) ⟨⟨Submodule.Quotient.mk, rfl⟩, fun _ _ => rfl⟩
    (Submodule.Quotient.mk_surjective _) (fun _ _ => rfl)

def coker : OModulePresheaf π where
  obj U := G.obj U ⧸ LinearMap.range (φ.app U)
  module U := inferInstance
  moduleSections U := cokerModuleSections φ U
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := cokerModuleSections φ U
    exact ⟨fun r a => Quotient.ind' fun x => congrArg Submodule.Quotient.mk (smul_assoc r a x)⟩
  res {U U'} h := Submodule.mapQ _ _ (G.res h) fun x ⟨s, hs⟩ => ⟨F.res h s, hs ▸
    φ.naturality_apply h s⟩
  res_smul {U U'} h a z := z.inductionOn' fun x => congrArg Submodule.Quotient.mk (G.res_smul h a x)
  res_refl U := LinearMap.ext fun z => z.inductionOn' fun x =>
    congrArg Submodule.Quotient.mk (LinearMap.congr_fun (G.res_refl U) x)
  res_comp {U U' U''} h h' := LinearMap.ext fun z => z.inductionOn' fun x =>
    congrArg Submodule.Quotient.mk (LinearMap.congr_fun (G.res_comp h h') x)

@[simp] theorem ker_obj (U : V.Opens) : (ker φ).obj U = LinearMap.ker (φ.app U) := rfl
@[simp] theorem im_obj (U : V.Opens) : (im φ).obj U = LinearMap.range (φ.app U) := rfl
@[simp] theorem coker_obj (U : V.Opens) : (coker φ).obj U = (G.obj U ⧸ LinearMap.range (φ.app U))
  := rfl
theorem ker_res_coe {U U' : V.Opens} (h : U ≤ U') (x : (ker φ).obj U') : ((ker φ).res h x).1 =
    F.res h x.1 := rfl
theorem im_res_coe {U U' : V.Opens} (h : U ≤ U') (x : (im φ).obj U') : ((im φ).res h x).1 = G.res
    h x.1 := rfl
theorem coker_res_mk {U U' : V.Opens} (h : U ≤ U') (x : G.obj U') :
    (coker φ).res h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (G.res h x) := rfl
theorem ker_smul_coe (U : V.Opens) (a : Γ(V, U)) (x : (ker φ).obj U) : (a • x).1 = a • x.1 := rfl
theorem im_smul_coe (U : V.Opens) (a : Γ(V, U)) (x : (im φ).obj U) : (a • x).1 = a • x.1 := rfl
theorem coker_smul_mk (U : V.Opens) (a : Γ(V, U)) (x : G.obj U) :
    (a • (show (coker φ).obj U from Submodule.Quotient.mk x)) = (show (coker φ).obj U from
      Submodule.Quotient.mk (a • x)) := rfl

def kerImSES : SES (ker φ) F (im φ) where
  inc :=
    { app := fun U => (LinearMap.ker (φ.app U)).subtype,
      app_smul := fun _ _ _ => rfl,
      naturality := fun _ => rfl }
  proj := { app := fun U => (φ.app U).rangeRestrict
            app_smul := fun U a x => Subtype.ext (φ.app_smul U a x)
            naturality := fun h => LinearMap.ext fun x => Subtype.ext (φ.naturality_apply h x) }
  injective _ := Subtype.val_injective
  surjective U := LinearMap.surjective_rangeRestrict (φ.app U)
  exact U := (Submodule.range_subtype _).trans (LinearMap.ker_rangeRestrict (φ.app U)).symm

def imCokerSES : SES (im φ) G (coker φ) where
  inc :=
    { app := fun U => (LinearMap.range (φ.app U)).subtype,
      app_smul := fun _ _ _ => rfl,
      naturality := fun _ => rfl }
  proj :=
    { app := fun U => (LinearMap.range (φ.app U)).mkQ,
      app_smul := fun _ _ _ => rfl,
      naturality := fun _ => rfl }
  injective _ := Subtype.val_injective
  surjective _ := Submodule.Quotient.mk_surjective _
  exact _ := (Submodule.range_subtype _).trans (Submodule.ker_mkQ _).symm

theorem kerImSES_inc_app (U : V.Opens) (x : (ker φ).obj U) : (kerImSES φ).inc.app U x = x.1 := rfl
theorem kerImSES_proj_app (U : V.Opens) (x : F.obj U) : ((kerImSES φ).proj.app U x).1 = φ.app U x
    := rfl
theorem imCokerSES_inc_app (U : V.Opens) (x : (im φ).obj U) : (imCokerSES φ).inc.app U x = x.1 :=
    rfl
theorem imCokerSES_proj_app (U : V.Opens) (x : G.obj U) : (imCokerSES φ).proj.app U x = (show
    (coker φ).obj U from Submodule.Quotient.mk x) := rfl

end KerImCoker

section Pushforward

variable {Z : Scheme.{u}} (i : Z ⟶ V)

theorem appLE_algebraMap (U : V.Opens) (r : R) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (i ≫ π) (i ⁻¹ᵁ U)
    (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom (algebraMap R Γ(V, U) r) = algebraMap R Γ(Z, i ⁻¹ᵁ U) r := by
  change (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom ((π.appLE ⊤ U le_top).hom _) = ((i ≫ π).appLE ⊤ (i ⁻¹ᵁ
    U) le_top).hom _
  rw [← CommRingCat.comp_apply]
  erw [Scheme.Hom.appLE_comp_appLE]

variable (π) in

def pushforward (H : OModulePresheaf (i ≫ π)) : OModulePresheaf π where
  obj U := H.obj (i ⁻¹ᵁ U)
  module U := inferInstance
  moduleSections U := Module.compHom _ (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom
  isScalarTower U := by
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    let := Scheme.TwoAffineOpenCover.algebraOfHom (i ≫ π) (i ⁻¹ᵁ U)
    let : Module Γ(V, U) (H.obj (i ⁻¹ᵁ U)) := Module.compHom _ (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom
    refine ⟨fun r a x => ?_⟩
    change (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom (r • a) • x = r • ((i.appLE U (i ⁻¹ᵁ U) le_rfl).hom a
      • x)
    rw [Algebra.smul_def, map_mul, mul_smul, appLE_algebraMap, algebraMap_smul]
  res h := H.res ((Opens.map i.base).monotone h)
  res_smul {U U'} h a x := by
    change H.res _ ((i.appLE U' (i ⁻¹ᵁ U') le_rfl).hom a • x)
      = (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom ((V.presheaf.map (homOfLE h).op).hom a) • H.res
        ((Opens.map i.base).monotone h) x
    rw [H.res_smul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply (f := V.presheaf.map _),
      Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  res_refl U := H.res_refl (i ⁻¹ᵁ U)
  res_comp h h' := H.res_comp ((Opens.map i.base).monotone h) ((Opens.map i.base).monotone h')

@[simp] theorem pushforward_obj (H : OModulePresheaf (i ≫ π)) (U : V.Opens) : (pushforward π i
  H).obj U = H.obj (i ⁻¹ᵁ U) := rfl
theorem pushforward_res (H : OModulePresheaf (i ≫ π)) {U U' : V.Opens} (h : U ≤ U') :
    (pushforward π i H).res h = H.res ((Opens.map i.base).monotone h) := rfl
theorem pushforward_smul (H : OModulePresheaf (i ≫ π)) (U : V.Opens) (a : Γ(V, U)) (x : H.obj (i
    ⁻¹ᵁ U)) :
    (a • (show (pushforward π i H).obj U from x)) = (show (pushforward π i H).obj U from (i.appLE
      U (i ⁻¹ᵁ U) le_rfl).hom a • x) := rfl

variable (π) in

abbrev pushforwardUnit : OModulePresheaf π := pushforward π i (unit (i ≫ π))

end Pushforward

section AffHoms

variable (F : OModulePresheaf π)

def AffHom.zeroFrom : AffHom (zero π) F where
  app _ := 0
  app_smul _ _ _ := by simp only [LinearMap.zero_apply, smul_zero]
  naturality _ := by rw [LinearMap.zero_comp, LinearMap.comp_zero]

def AffHom.zeroTo : AffHom F (zero π) where
  app _ := 0
  app_smul _ _ _ := Subsingleton.elim _ _
  naturality _ := LinearMap.ext fun _ => Subsingleton.elim _ _

def AffSES.zeroLeft : AffSES (zero π) F F where
  inc := AffHom.zeroFrom F
  proj := AffHom.id F
  injective _ := fun _ _ _ => Subsingleton.elim _ _
  surjective _ := Function.surjective_id
  exact _ := by
    change LinearMap.range (0 : _ →ₗ[R] _) = LinearMap.ker LinearMap.id
    rw [LinearMap.range_zero, LinearMap.ker_id]

def AffHom.powOne : AffHom (F.pow 1) F where
  app U := LinearMap.proj (R := R) (φ := fun _ : Fin 1 => F.obj U.1) 0
  app_smul _ _ _ := rfl
  naturality _ := rfl

def AffSES.powOne : AffSES (F.pow 1) F (zero π) where
  inc := AffHom.powOne F
  proj := AffHom.zeroTo F
  injective _ := fun f g h => funext fun j => Fin.fin_one_eq_zero j ▸ h
  surjective _ := fun x => ⟨0, Subsingleton.elim _ _⟩
  exact U := by
    apply le_antisymm
    · exact fun x _ => LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    · exact fun x _ => ⟨fun _ => x, rfl⟩

end AffHoms

structure DevissageStep (F : OModulePresheaf π) (Y : Closeds V) where

  Z₀ : Closeds V

  isIntegral : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme

  Z₀_le : Z₀ ≤ Y

  Z₀_nonempty : (Z₀ : Set V).Nonempty

  H : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π)

  isCoherent_pushforward : (pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
    H).IsCoherent

  isQuasicoherent_pushforward : (pushforward π (Scheme.IdealSheafData.vanishingIdeal
    Z₀).subschemeι H).IsQuasicoherent

  supportedIn_pushforward : (pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
    H).SupportedIn Z₀

  G₃ : OModulePresheaf π

  ses : AffSES (pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι H) F G₃

  Z₁ : Closeds V

  Z₁_lt : Z₁ < Y

  isCoherent_G₃ : G₃.IsCoherent

  isQuasicoherent_G₃ : G₃.IsQuasicoherent

  supportedIn_G₃ : G₃.SupportedIn Z₁

def HasDevissageStep : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
    [IsSeparated π]
    [IsNoetherian V] (F : OModulePresheaf π) (_ : F.IsCoherent) (_ : F.IsQuasicoherent) (Y :
      Closeds V)
    (_ : (Y : Set V).Nonempty) (_ : F.SupportedIn Y)
    (_ : ∀ U : V.affineOpens, ∀ a ∈ (Scheme.IdealSheafData.vanishingIdeal Y).ideal U, ∀ x : F.obj
      U.1, a • x = 0),
    Nonempty (F.DevissageStep Y)

end OModulePresheaf

end AlgebraicGeometry

end

end Src_DotTwoNeronPort211

section Src_DotTwoTamePort016

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian
namespace RelativeGroupLaw

section IsHom

variable {R : Type u} [CommRing R] {A A' A'' : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R)} {f'' : A'' ⟶ Spec
    (CommRingCat.of R)}

def IsHom (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R f') (ψ : SchemeHomOver f f') : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (G.mul t x y) ψ =
      G'.mul t (NeronModelInfra.schemeHomOverComp x ψ) (NeronModelInfra.schemeHomOverComp y ψ)

namespace IsHom

variable {G : RelativeGroupLaw R f} {G' : RelativeGroupLaw R f'} {G'' : RelativeGroupLaw R f''}

theorem mul {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (G.mul t x y) ψ =
      G'.mul t (NeronModelInfra.schemeHomOverComp x ψ) (NeronModelInfra.schemeHomOverComp y ψ) :=
  h t x y

theorem one {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    NeronModelInfra.schemeHomOverComp (G.one t) ψ = G'.one t := by
  let _ := G'.pointGroup t
  have h2 : NeronModelInfra.schemeHomOverComp (G.one t) ψ * NeronModelInfra.schemeHomOverComp
    (G.one t) ψ =
      NeronModelInfra.schemeHomOverComp (G.one t) ψ := by
    change G'.mul t _ _ = _
    rw [← h t, G.one_mul]
  exact mul_eq_left.mp h2

theorem inv {ψ : SchemeHomOver f f'} (h : IsHom G G' ψ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (G.inv t x) ψ = G'.inv t (NeronModelInfra.schemeHomOverComp x
      ψ) := by
  let _ := G'.pointGroup t
  have h2 : NeronModelInfra.schemeHomOverComp (G.inv t x) ψ * NeronModelInfra.schemeHomOverComp x ψ
    = 1 := by
    change G'.mul t _ _ = G'.one t
    rw [← h t, G.inv_mul_cancel, h.one]
  exact eq_inv_of_mul_eq_one_left h2

theorem id (G : RelativeGroupLaw R f) : IsHom G G (NeronModelInfra.schemeHomOverId f) := by
  intro T t x y
  simp only [NeronModelInfra.schemeHomOverComp_id_right]

theorem comp {ψ : SchemeHomOver f f'} {χ : SchemeHomOver f' f''} (hψ : IsHom G G' ψ) (hχ : IsHom G'
  G'' χ) :
    IsHom G G'' (NeronModelInfra.schemeHomOverComp ψ χ) := by
  intro T t x y
  rw [← NeronModelInfra.schemeHomOverComp_assoc, hψ t, hχ t,
    NeronModelInfra.schemeHomOverComp_assoc,
    NeronModelInfra.schemeHomOverComp_assoc]

end IsHom

theorem IsHom.fibreRestrictAlong {R' : Type u} [CommRing R'] (ι : Spec (CommRingCat.of R') ⟶ Spec
  (CommRingCat.of R))
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} {Gg : RelativeGroupLaw R g} {Gf :
      RelativeGroupLaw R f}
    {ψ : SchemeHomOver g f} (h : IsHom Gg Gf ψ) :
    IsHom (Gg.baseChange ι) (Gf.baseChange ι) (NeronModelInfra.fibreRestrictAlong ι f g ψ) := by
  intro T t x y
  apply (baseChangePointEquiv ι (f := f) t).injective
  change baseChangePointToBase ι _ = baseChangePointToBase ι _
  rw [baseChangePointToBase_comp_fibreRestrictAlong, baseChange_mul, baseChange_mul,
    baseChangePointToBase_ofBase, baseChangePointToBase_ofBase, h,
    baseChangePointToBase_comp_fibreRestrictAlong, baseChangePointToBase_comp_fibreRestrictAlong]

end IsHom

section KerPair

variable {R : Type u} [CommRing R] {A A' : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R)}

abbrev kerPair (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f') : Scheme.{u} :=
  pullback (pullback.fst (φ 0).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1)
    (pullback.fst (φ 1).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1)

abbrev kerPairι (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f') : kerPair G' φ ⟶ A :=
  pullback.fst (pullback.fst (φ 0).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1)
      (pullback.fst (φ 1).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1) ≫
    pullback.fst (φ 0).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1

abbrev kerPairStr (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f') :
    kerPair G' φ ⟶ Spec (CommRingCat.of R) :=
  kerPairι G' φ ≫ f

variable (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f')

theorem kerLeg_snd_eq (i : Fin 2) :
    pullback.snd (φ i).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1 =
      pullback.fst (φ i).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f := by
  have h1 := pullback.condition (f := (φ i).1) (g := (G'.one (𝟙 (Spec (CommRingCat.of R)))).1)
  have h2 := congrArg (· ≫ f') h1
  simp only [Category.assoc, (φ i).2, (G'.one (𝟙 (Spec (CommRingCat.of R)))).2, Category.comp_id]
    at h2
  exact h2.symm
theorem kerPair_snd_fst :
    pullback.snd (pullback.fst (φ 0).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1)
        (pullback.fst (φ 1).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1) ≫
      pullback.fst (φ 1).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1 = kerPairι G' φ :=
  pullback.condition.symm

theorem kerPair_snd_fst_assoc {Z : _} (h : _ ⟶ Z) :
    pullback.snd (pullback.fst (φ 0).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1)
        (pullback.fst (φ 1).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1) ≫
      pullback.fst (φ 1).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ h =
    pullback.fst (pullback.fst (φ 0).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1)
      (pullback.fst (φ 1).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1) ≫
    pullback.fst (φ 0).1 (G'.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply kerPair_snd_fst
  all_goals assumption


theorem kerPairι_comp (i : Fin 2) :
    kerPairι G' φ ≫ (φ i).1 = kerPairStr G' φ ≫ (G'.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  fin_cases i
  · change (pullback.fst _ _ ≫ pullback.fst _ _) ≫ (φ 0).1 = ((pullback.fst _ _ ≫ pullback.fst _ _)
      ≫ f) ≫ _
    simp only [Category.assoc]
    rw [pullback.condition (f := (φ 0).1), kerLeg_snd_eq G' φ 0, Category.assoc]
  · change kerPairι G' φ ≫ (φ 1).1 = (kerPairι G' φ ≫ f) ≫ _
    rw [← kerPair_snd_fst]
    simp only [Category.assoc]
    rw [pullback.condition (f := (φ 1).1), kerLeg_snd_eq G' φ 1, Category.assoc]

theorem one_coe_eq {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (G'.one t).1 = t ≫ (G'.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  have h := G'.one_natural (𝟙 _) t t (Category.comp_id t)
  rw [← h, schemeHomOverComp_coe]

theorem kerPairι_mem {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (z : SchemeHomOver t
  (kerPairStr G' φ))
    (i : Fin 2) :
    NeronModelInfra.schemeHomOverComp (⟨z.1 ≫ kerPairι G' φ,
      by rw [Category.assoc]; exact z.2⟩ : SchemeHomOver t f)
      (φ i) = G'.one t := by
  apply Subtype.ext
  rw [NeronModelInfra.schemeHomOverComp_coe, one_coe_eq, Category.assoc, kerPairι_comp, ←
    Category.assoc, z.2]

def kerPairLift {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f)
    (hx : ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t) : T ⟶ kerPair G' φ :=
  pullback.lift
    (pullback.lift x.1 t (by rw [← one_coe_eq]; exact congrArg Subtype.val (hx 0)))
    (pullback.lift x.1 t (by rw [← one_coe_eq]; exact congrArg Subtype.val (hx 1)))
    (by rw [pullback.lift_fst, pullback.lift_fst])
@[simp]
theorem kerPairLift_ι {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f)
    (hx : ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t) :
    kerPairLift G' φ x hx ≫ kerPairι G' φ = x.1 := by
  simp only [kerPairLift, ← Category.assoc, pullback.lift_fst]

def kerPairPointEquiv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    SchemeHomOver t (kerPairStr G' φ) ≃
      {x : SchemeHomOver t f // ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t} where
  toFun z := ⟨⟨z.1 ≫ kerPairι G' φ, by rw [Category.assoc]; exact z.2⟩, kerPairι_mem G' φ z⟩
  invFun x := ⟨kerPairLift G' φ x.1 x.2, by
    change _ ≫ kerPairι G' φ ≫ f = t
    rw [← Category.assoc, kerPairLift_ι]; exact x.1.2⟩
  left_inv z := by
    have hz : z.1 ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ f = t := by
      have := z.2; simp only [Category.assoc] at this; exact this
    apply Subtype.ext
    change kerPairLift G' φ ⟨z.1 ≫ kerPairι G' φ,
      by rw [Category.assoc]; exact z.2⟩ (kerPairι_mem G' φ z) = z.1
    apply pullback.hom_ext
    · rw [kerPairLift, pullback.lift_fst]
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        change z.1 ≫ kerPairι G' φ = (z.1 ≫ pullback.fst _ _) ≫ pullback.fst _ _
        rw [Category.assoc]
      · rw [pullback.lift_snd, kerLeg_snd_eq, Category.assoc, hz]
    · rw [kerPairLift, pullback.lift_snd]
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        change z.1 ≫ kerPairι G' φ = (z.1 ≫ pullback.snd _ _) ≫ pullback.fst _ _
        rw [Category.assoc, kerPair_snd_fst]
      · rw [pullback.lift_snd, kerLeg_snd_eq, Category.assoc, kerPair_snd_fst_assoc, hz]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact kerPairLift_ι G' φ x.1 x.2
@[simp]
theorem kerPairPointEquiv_apply_coe_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (z : SchemeHomOver t (kerPairStr G' φ)) :
    ((kerPairPointEquiv G' φ t z).1).1 = z.1 ≫ kerPairι G' φ :=
  rfl
@[simp]
theorem kerPairPointEquiv_symm_apply_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : {x : SchemeHomOver t f // ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t}) :
    ((kerPairPointEquiv G' φ t).symm x).1 ≫ kerPairι G' φ = x.1.1 :=
  kerPairLift_ι G' φ x.1 x.2

abbrev kerPairιOver : SchemeHomOver (kerPairStr G' φ) f :=
  ⟨kerPairι G' φ, rfl⟩

theorem kerPairPointEquiv_apply_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (z : SchemeHomOver t (kerPairStr G' φ)) :
    (kerPairPointEquiv G' φ t z).1 = NeronModelInfra.schemeHomOverComp z (kerPairιOver G' φ) :=
  rfl

theorem kerPairPointEquiv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (z : SchemeHomOver t
      (kerPairStr G' φ)) :
    (kerPairPointEquiv G' φ t' (schemeHomOverComp ψ hψ z)).1 =
      schemeHomOverComp ψ hψ (kerPairPointEquiv G' φ t z).1 :=
  Subtype.ext (Category.assoc _ _ _)

theorem kerPairPoint_ext {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {z w : SchemeHomOver t
  (kerPairStr G' φ)}
    (h : z.1 ≫ kerPairι G' φ = w.1 ≫ kerPairι G' φ) : z = w :=
  (kerPairPointEquiv G' φ t).injective (Subtype.ext (Subtype.ext h))

end KerPair

section KerPairLaw

variable {R : Type u} [CommRing R] {A A' : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R)}
variable (G : RelativeGroupLaw R f) (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f')
  (hφ : ∀ i, IsHom G G' (φ i))

section

variable {G G' φ}
include hφ

theorem kerPair_mul_mem {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) {x y : SchemeHomOver t f}
    (hx : ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t)
    (hy : ∀ i, NeronModelInfra.schemeHomOverComp y (φ i) = G'.one t) (i : Fin 2) :
    NeronModelInfra.schemeHomOverComp (G.mul t x y) (φ i) = G'.one t := by
  rw [hφ i t, hx i, hy i, G'.one_mul]

theorem kerPair_one_mem {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (i : Fin 2) :
    NeronModelInfra.schemeHomOverComp (G.one t) (φ i) = G'.one t :=
  IsHom.one (hφ i) t

theorem kerPair_inv_mem {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) {x : SchemeHomOver t f}
    (hx : ∀ i, NeronModelInfra.schemeHomOverComp x (φ i) = G'.one t) (i : Fin 2) :
    NeronModelInfra.schemeHomOverComp (G.inv t x) (φ i) = G'.one t := by
  let _ := G'.pointGroup t
  rw [IsHom.inv (hφ i) t, hx i]
  exact inv_one

end

def kerPairLaw : RelativeGroupLaw R (kerPairStr G' φ) where
  mul t z w := (kerPairPointEquiv G' φ t).symm
    ⟨G.mul t (kerPairPointEquiv G' φ t z).1 (kerPairPointEquiv G' φ t w).1,
      kerPair_mul_mem hφ t (kerPairPointEquiv G' φ t z).2 (kerPairPointEquiv G' φ t w).2⟩
  one t := (kerPairPointEquiv G' φ t).symm ⟨G.one t, kerPair_one_mem hφ t⟩
  inv t z := (kerPairPointEquiv G' φ t).symm
    ⟨G.inv t (kerPairPointEquiv G' φ t z).1, kerPair_inv_mem hφ t (kerPairPointEquiv G' φ t z).2⟩
  mul_assoc t x y z := by
    simp only [Equiv.apply_symm_apply, G.mul_assoc]
  one_mul t x := by
    simp only [Equiv.apply_symm_apply, G.one_mul, Subtype.coe_eta, Equiv.symm_apply_apply]
  mul_one t x := by
    simp only [Equiv.apply_symm_apply, G.mul_one, Subtype.coe_eta, Equiv.symm_apply_apply]
  inv_mul_cancel t x := by
    simp only [Equiv.apply_symm_apply, G.inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    apply kerPairPoint_ext
    rw [schemeHomOverComp_coe, Category.assoc, kerPairPointEquiv_symm_apply_coe,
      kerPairPointEquiv_symm_apply_coe]
    have h := congrArg Subtype.val (G.mul_natural t t' ψ hψ (kerPairPointEquiv G' φ t x).1
      (kerPairPointEquiv G' φ t y).1)
    rw [schemeHomOverComp_coe] at h
    rw [h, ← kerPairPointEquiv_natural, ← kerPairPointEquiv_natural]
@[simp]
theorem kerPairPointEquiv_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (z w : SchemeHomOver t (kerPairStr G' φ)) :
    (kerPairPointEquiv G' φ t ((kerPairLaw G G' φ hφ).mul t z w)).1 =
      G.mul t (kerPairPointEquiv G' φ t z).1 (kerPairPointEquiv G' φ t w).1 := by
  simp only [kerPairLaw, Equiv.apply_symm_apply]
@[simp]
theorem kerPairPointEquiv_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (kerPairPointEquiv G' φ t ((kerPairLaw G G' φ hφ).one t)).1 = G.one t := by
  simp only [kerPairLaw, Equiv.apply_symm_apply]
@[simp]
theorem kerPairPointEquiv_inv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (z : SchemeHomOver t (kerPairStr G' φ)) :
    (kerPairPointEquiv G' φ t ((kerPairLaw G G' φ hφ).inv t z)).1 =
      G.inv t (kerPairPointEquiv G' φ t z).1 := by
  simp only [kerPairLaw, Equiv.apply_symm_apply]

theorem kerPairι_isHom : IsHom (kerPairLaw G G' φ hφ) G (kerPairιOver G' φ) := by
  intro T t x y
  rw [← kerPairPointEquiv_apply_coe, kerPairPointEquiv_mul, kerPairPointEquiv_apply_coe,
    kerPairPointEquiv_apply_coe]

theorem IsCommutative.kerPairLaw (hc : G.IsCommutative) : (kerPairLaw G G' φ hφ).IsCommutative := by
  intro T t x y
  apply (kerPairPointEquiv G' φ t).injective
  apply Subtype.ext
  rw [kerPairPointEquiv_mul, kerPairPointEquiv_mul, hc t]

theorem kerPairPointEquiv_nsmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ)
    (z : SchemeHomOver t (kerPairStr G' φ)) :
    (kerPairPointEquiv G' φ t ((kerPairLaw G G' φ hφ).nsmul t n z)).1 = G.nsmul t n
      (kerPairPointEquiv G' φ t z).1 := by
  induction n with
  | zero => simp only [nsmul_zero, kerPairPointEquiv_one]
  | succ n ih => simp only [nsmul_succ, kerPairPointEquiv_mul, ih]

end KerPairLaw

section Properties

variable {R : Type u} [CommRing R] {A A' : Scheme.{u}}
  {f : A ⟶ Spec (CommRingCat.of R)} {f' : A' ⟶ Spec (CommRingCat.of R)}
variable (G' : RelativeGroupLaw R f') (φ : Fin 2 → SchemeHomOver f f')

theorem isClosedImmersion_one [IsSeparated f'] :
    IsClosedImmersion (G'.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  have : IsClosedImmersion ((G'.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f') := by
    rw [(G'.one (𝟙 (Spec (CommRingCat.of R)))).2]; infer_instance
  exact .of_comp _ f'

instance kerPairι_isClosedImmersion [IsSeparated f'] : IsClosedImmersion (kerPairι G' φ) := by
  let _ := isClosedImmersion_one G'
  infer_instance

instance kerPairStr_locallyOfFiniteType [IsSeparated f'] [LocallyOfFiniteType f] :
    LocallyOfFiniteType (kerPairStr G' φ) := by
  infer_instance

instance kerPairStr_quasiCompact [IsSeparated f'] [QuasiCompact f] : QuasiCompact (kerPairStr G' φ)
  := by
  infer_instance

instance kerPairStr_isSeparated [IsSeparated f'] [IsSeparated f] : IsSeparated (kerPairStr G' φ) :=
  by
  infer_instance

end Properties

end RelativeGroupLaw
end GoodReductionJacobian

end

end Src_DotTwoTamePort016

section Src_DotTwoTamePort032

universe u

open TensorProduct

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B]

variable (S) in

noncomputable
def AlgHom.equalizerCancelBaseChange (f g : A →ₐ[R] B) (T : Type u) [CommRing T]
    [Algebra R T] :
    (AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id (T ⊗[R] S) (T ⊗[R] S)) (Algebra.TensorProduct.map (AlgHom.id T T) f)) (Algebra.TensorProduct.map (AlgHom.id (T ⊗[R] S) (T ⊗[R] S)) (Algebra.TensorProduct.map (AlgHom.id T T) g))) ≃ₐ[T]
      (AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id (T ⊗[R] S) (T ⊗[R] S)) f) (Algebra.TensorProduct.map (AlgHom.id (T ⊗[R] S) (T ⊗[R] S)) g)) :=
  AlgHom.equalizerCongr
    (Algebra.TensorProduct.cancelBaseChange R T (T ⊗[R] S) (T ⊗[R] S) A)
    (Algebra.TensorProduct.cancelBaseChange R T (T ⊗[R] S) (T ⊗[R] S) B)
    (by
      apply Algebra.TensorProduct.ext'
      intro x y
      induction y using TensorProduct.inductionOn with
      | tmul t a =>
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
            Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
            AlgHom.id_apply, AlgHom.map_smul_of_tower]
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz])
    (by
      apply Algebra.TensorProduct.ext'
      intro x y
      induction y using TensorProduct.inductionOn with
      | tmul t a =>
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
            Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
            AlgHom.id_apply, AlgHom.map_smul_of_tower]
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]) |>.restrictScalars T

@[simp]
lemma AlgHom.equalizerCancelBaseChange_algebraMap (f g : A →ₐ[R] B) (T : Type u) [CommRing T]
    [Algebra R T] (x : T ⊗[R] S) :
    AlgHom.equalizerCancelBaseChange S f g T (algebraMap _ _ x) = algebraMap _ _ x := by
  simp only [AlgHom.equalizerCancelBaseChange, AlgEquiv.coe_restrictScalars, AlgEquiv.commutes]

lemma AlgHom.equalizerCongr_symm_apply {R A A' B B' : Type*} [CommSemiring R]
    [Semiring A] [Semiring A'] [Semiring B] [Semiring B']
    [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra R B']
    (eA : A ≃ₐ[R] A') (eB : B ≃ₐ[R] B')
    {f g : A →ₐ[R] B} {f' g' : A' →ₐ[R] B'}
    (hf : eB.toAlgHom.comp f = f'.comp eA) (hg : eB.toAlgHom.comp g = g'.comp eA)
    (x : AlgHom.equalizer f' g') :
    (AlgHom.equalizerCongr eA eB hf hg).symm x =
      ⟨eA.symm x, ((AlgHom.equalizerCongr eA eB hf hg).symm x).2⟩ :=
  rfl

lemma AlgHom.equalizerCongr_apply {R A A' B B' : Type*} [CommSemiring R]
    [Semiring A] [Semiring A'] [Semiring B] [Semiring B']
    [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra R B']
    (eA : A ≃ₐ[R] A') (eB : B ≃ₐ[R] B')
    {f g : A →ₐ[R] B} {f' g' : A' →ₐ[R] B'}
    (hf : eB.toAlgHom.comp f = f'.comp eA) (hg : eB.toAlgHom.comp g = g'.comp eA)
    (x : AlgHom.equalizer f g) :
    AlgHom.equalizerCongr eA eB hf hg x =
      ⟨eA x, (AlgHom.equalizerCongr eA eB hf hg x).2⟩ :=
  rfl

@[simp]
lemma AlgHom.equalizerCancelBaseChange_tmul (f g : A →ₐ[R] B) (T : Type u) [CommRing T]
    [Algebra R T] (x : A) (hx : x ∈ AlgHom.equalizer f g) :
    ((AlgHom.equalizerCancelBaseChange S f g T)
      ⟨1 ⊗ₜ[T] (1 ⊗ₜ[R] x), by simp only [AlgHom.mem_equalizer, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, show f x = g x from hx]⟩) =
        ⟨1 ⊗ₜ x, by simp only [AlgHom.mem_equalizer, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
          id_eq, show f x = g x from hx]⟩ := by
  ext : 1
  simp only [AlgHom.equalizerCancelBaseChange, AlgEquiv.coe_restrictScalars,
    AlgHom.equalizerCongr_apply, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]

lemma AlgHom.tensorEqualizerEquiv_symm_apply
    {R : Type*} (S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] (T : Type*) [CommRing T]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f g : A →ₐ[R] B) [Module.Flat R T]
    (x : A) (hx : x ∈ AlgHom.equalizer f g) :
    (f.tensorEqualizerEquiv S T g).symm ⟨1 ⊗ₜ x, by simp only [AlgHom.mem_equalizer,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, show f x = g x from hx]⟩ =
      1 ⊗ₜ ⟨x, hx⟩ := by
  apply (f.tensorEqualizerEquiv S T g).injective
  ext : 1
  simp only [AlgEquiv.apply_symm_apply, AlgHom.tensorEqualizerEquiv_apply,
    AlgHom.coe_tensorEqualizer, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Subalgebra.coe_val]

lemma AlgHom.tensorEqualizer_tmul_one (f g : A →ₐ[R] B) (x : S) :
    f.tensorEqualizer S S g (x ⊗ₜ 1) = algebraMap S _ x :=
  rfl

lemma AlgHom.tensorEqualizer_one_tmul {R : Type*} (S : Type*) [CommRing R]
      [CommRing S] [Algebra R S] (T : Type*) [CommRing T]
      [Algebra R T] [Algebra S T] [IsScalarTower R S T]
      {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (f g : A →ₐ[R] B) (x : AlgHom.equalizer f g) :
    f.tensorEqualizer S T g (1 ⊗ₜ x) = ⟨1 ⊗ₜ x, by simp only [AlgHom.mem_equalizer,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, show f x.1 = g x.1 from x.2]⟩ :=
  rfl

lemma AlgHom.tensorEqualizer_tmul_one' {R : Type*} (S : Type*) [CommRing R]
      [CommRing S] [Algebra R S] (T : Type*) [CommRing T]
      [Algebra R T] [Algebra S T] [IsScalarTower R S T]
      {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (f g : A →ₐ[R] B) (x : T) :
    f.tensorEqualizer S T g (x ⊗ₜ 1) = ⟨x ⊗ₜ 1, by
      change Algebra.TensorProduct.map (AlgHom.id S T) f (x ⊗ₜ[R] 1) =
        Algebra.TensorProduct.map (AlgHom.id S T) g (x ⊗ₜ[R] 1)
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        map_one, map_one]⟩ :=
  rfl

namespace Algebra

theorem tensorMap_assoc_symm (h : A →ₐ[R] B) (T : Type u) [CommRing T]
    [Algebra R T] :
    (TensorProduct.assoc R R T T S B).symm.toAlgHom.comp
        (TensorProduct.map (.id T T)
          ((TensorProduct.map (.id S S) h).restrictScalars R)) =
      ((TensorProduct.map (.id (T ⊗[R] S) (T ⊗[R] S)) h).restrictScalars T).comp
        (TensorProduct.assoc R R T T S A).symm.toAlgHom := by
  ext
  · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
      Function.comp_apply, TensorProduct.includeLeft_apply,
      TensorProduct.includeRight_apply, TensorProduct.map_tmul, AlgHom.coe_id,
      id_eq, map_one, TensorProduct.assoc_symm_tmul]
  · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
      Function.comp_apply, TensorProduct.includeRight_apply, TensorProduct.map_tmul,
      AlgHom.coe_id, id_eq, TensorProduct.assoc_symm_tmul]
noncomputable abbrev auxEquivRHS (f g : A →ₐ[R] B) (T : Type u) [CommRing T] [Algebra R T]
    [Module.Flat R T] :
    T ⊗[R] (AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id S S) f) (Algebra.TensorProduct.map (AlgHom.id S S) g)) ≃ₐ[T]
      (AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id (T ⊗[R] S) (T ⊗[R] S)) (Algebra.TensorProduct.map (AlgHom.id T T) f)) (Algebra.TensorProduct.map (AlgHom.id (T ⊗[R] S) (T ⊗[R] S)) (Algebra.TensorProduct.map (AlgHom.id T T) g))) :=
  let fS : S ⊗[R] A →ₐ[S] S ⊗[R] B :=
    TensorProduct.map (.id S S) f
  let gS : S ⊗[R] A →ₐ[S] S ⊗[R] B :=
    TensorProduct.map (.id S S) g
  let eBase :
      AlgHom.equalizer fS gS ≃ₐ[R]
        AlgHom.equalizer (fS.restrictScalars R) (gS.restrictScalars R) :=
    (AlgHom.equalizerRestrictScalars R fS gS).symm
  let aux :
      ↥(AlgHom.equalizer (TensorProduct.map (.id T T) (fS.restrictScalars R))
        (TensorProduct.map (.id T T) (gS.restrictScalars R))) ≃ₐ[T]
      ↥(AlgHom.equalizer (TensorProduct.map (.id (T ⊗[R] S) (T ⊗[R] S)) f)
        (TensorProduct.map (.id (T ⊗[R] S) (T ⊗[R] S)) g)) :=
    .trans
      (AlgHom.equalizerCongr
        (TensorProduct.assoc R R T T S A).symm
        (TensorProduct.assoc R R T T S B).symm
        (tensorMap_assoc_symm (S := S) f T)
        (tensorMap_assoc_symm (S := S) g T))
      (AlgHom.equalizerRestrictScalars T _ _)
  (TensorProduct.congr .refl eBase).trans <|
    (fS.restrictScalars R).tensorEqualizerEquiv T T
      (gS.restrictScalars R) |>.trans <|
      aux.trans (f.equalizerCancelBaseChange S g T).symm

lemma auxEquivRHS_symm_tmul (f g : A →ₐ[R] B) (T : Type u) [CommRing T] [Algebra R T]
    [Module.Flat R T] (x : S) :
    (auxEquivRHS (S := S) f g T).symm (algebraMap (T ⊗[R] S) _ (1 ⊗ₜ x)) =
      1 ⊗ₜ algebraMap _ _ x := by
  apply (auxEquivRHS (S := S) f g T).injective
  rw [AlgEquiv.apply_symm_apply]
  apply (f.equalizerCancelBaseChange S g T).injective
  change _ = (f.equalizerCancelBaseChange S g T)
    ((f.equalizerCancelBaseChange S g T).symm _)
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  simp only [AlgHom.equalizerCancelBaseChange_algebraMap, SubalgebraClass.coe_algebraMap,
    TensorProduct.algebraMap_apply, algebraMap_self, RingHom.id_apply, AlgEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
    TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
    AlgHom.equalizerRestrictScalars_symm_apply, AlgHom.tensorEqualizerEquiv_apply,
    AlgEquiv.trans_apply, AlgHom.equalizerRestrictScalars_apply]
  change
    (1 ⊗ₜ[R] x) ⊗ₜ[R] (1 : A) =
      (TensorProduct.assoc R R T T S A).symm
        (1 ⊗ₜ[R] (x ⊗ₜ[R] (1 : A)))
  rw [TensorProduct.assoc_symm_tmul]

lemma auxEquivRHS_symm_tmul' (f g : A →ₐ[R] B) (T : Type u) [CommRing T] [Algebra R T]
    [Module.Flat R T] (x : AlgHom.equalizer f g) :
    (auxEquivRHS (S := S) f g T).symm ⟨1 ⊗ₜ (1 ⊗ₜ x), by simp only [AlgHom.mem_equalizer,
      TensorProduct.map_tmul, AlgHom.coe_id, id_eq, show f x = g x from x.2]⟩ =
      1 ⊗ₜ ⟨1 ⊗ₜ x, by simp only [AlgHom.mem_equalizer, TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, show f x = g x from x.2]⟩ := by
  apply (auxEquivRHS (S := S) f g T).injective
  rw [AlgEquiv.apply_symm_apply]
  apply (f.equalizerCancelBaseChange S g T).injective
  change _ = (f.equalizerCancelBaseChange S g T)
    ((f.equalizerCancelBaseChange S g T).symm _)
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  simp only [SetLike.coe_mem, AlgHom.equalizerCancelBaseChange_tmul, AlgEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
    TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
    AlgHom.equalizerRestrictScalars_symm_apply, AlgHom.tensorEqualizerEquiv_apply,
    AlgEquiv.trans_apply, AlgHom.equalizerRestrictScalars_apply]
  change
    (1 ⊗ₜ[R] (1 : S)) ⊗ₜ[R] (x : A) =
      (TensorProduct.assoc R R T T S A).symm
        (1 ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (x : A)))
  rw [TensorProduct.assoc_symm_tmul]

noncomputable
def auxEquivLHS (f g : A →ₐ[R] B) (T : Type u) [CommRing T] [Algebra R T] [Module.Flat R T] :
    T ⊗[R] (S ⊗[R] (AlgHom.equalizer f g)) ≃ₐ[T] (T ⊗[R] S) ⊗[T] (AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id T T) f) (Algebra.TensorProduct.map (AlgHom.id T T) g)) :=
  .trans
    (.trans
      (TensorProduct.assoc R R T T S (AlgHom.equalizer f g)).symm
      (TensorProduct.cancelBaseChange R T T (T ⊗[R] S) (AlgHom.equalizer f g)).symm)
    (TensorProduct.congr .refl (f.tensorEqualizerEquiv T T g))

@[simp]
lemma auxEquivLHS_one_tmul_one (f g : A →ₐ[R] B) (T : Type u) [CommRing T] [Algebra R T]
    [Module.Flat R T] (x : S) :
    auxEquivLHS f g T (1 ⊗ₜ[R] (x ⊗ₜ[R] 1)) = (1 ⊗ₜ x) ⊗ₜ 1 :=
  rfl

lemma auxEquivLHS_one_one_tmul (f g : A →ₐ[R] B) (T : Type u) [CommRing T] [Algebra R T]
    [Module.Flat R T] (x : AlgHom.equalizer f g) :
    (auxEquivLHS (S := S) f g T) (1 ⊗ₜ[R] (1 ⊗ₜ[R] x)) =
      1 ⊗ₜ ⟨1 ⊗ₜ x, by simp only [AlgHom.mem_equalizer, TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, show f x.1 = g x.1 from x.2]⟩ :=
  rfl

variable (S) in
lemma TensorProduct.map_tensorEqualizer_bijective_iff_tensorEqualizer_map_bijective
    (f g : A →ₐ[R] B) (T : Type u) [CommRing T] [Algebra R T] [Module.Flat R T] :
    Function.Bijective ⇑(TensorProduct.map (AlgHom.id T T) (AlgHom.tensorEqualizer R S f g)) ↔
    Function.Bijective
            ((TensorProduct.map (.id T T) f).tensorEqualizer T (T ⊗[R] S)
                  (TensorProduct.map (.id T T) g)) := by
  let eLHS : T ⊗[R] (S ⊗[R] (AlgHom.equalizer f g)) ≃ₐ[T] (T ⊗[R] S) ⊗[T]
      (AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id T T) f) (Algebra.TensorProduct.map (AlgHom.id T T) g)) :=
    auxEquivLHS f g T
  let fTS :
      (T ⊗[R] S) ⊗[T] (T ⊗[R] A) →ₐ[T ⊗[R] S]
        (T ⊗[R] S) ⊗[T] (T ⊗[R] B) :=
    TensorProduct.map (.id (T ⊗[R] S) (T ⊗[R] S))
      (TensorProduct.map (.id T T) f)
  let gTS :
      (T ⊗[R] S) ⊗[T] (T ⊗[R] A) →ₐ[T ⊗[R] S]
        (T ⊗[R] S) ⊗[T] (T ⊗[R] B) :=
    TensorProduct.map (.id (T ⊗[R] S) (T ⊗[R] S))
      (TensorProduct.map (.id T T) g)
  let eRestrict :
      (AlgHom.equalizer (TensorProduct.map (.id T (T ⊗[R] S)) (Algebra.TensorProduct.map (AlgHom.id T T) f))
          (TensorProduct.map (.id T (T ⊗[R] S)) (Algebra.TensorProduct.map (AlgHom.id T T) g))) ≃ₐ[T]
        (AlgHom.equalizer fTS gTS) :=
    AlgHom.equalizerRestrictScalars T fTS gTS
  let eRHS : T ⊗[R] (AlgHom.equalizer (Algebra.TensorProduct.map (AlgHom.id S S) f) (Algebra.TensorProduct.map (AlgHom.id S S) g)) ≃ₐ[T]
      (AlgHom.equalizer (TensorProduct.map (.id T (T ⊗[R] S)) (Algebra.TensorProduct.map (AlgHom.id T T) f))
        (TensorProduct.map (.id T (T ⊗[R] S)) (Algebra.TensorProduct.map (AlgHom.id T T) g))) :=
    (auxEquivRHS f g T).trans eRestrict.symm
  have : IsScalarTower R T
      (T ⊗[R] ↥(AlgHom.equalizer (TensorProduct.map (AlgHom.id R S) f) (TensorProduct.map (AlgHom.id R S) g))) :=
    TensorProduct.isScalarTower_left
  let u := (TensorProduct.map (.id T T) f).tensorEqualizer T (T ⊗[R] S)
    (TensorProduct.map (.id T T) g)
  have heq : TensorProduct.map (AlgHom.id T T) (AlgHom.tensorEqualizer R S f g) =
      eRHS.symm.toAlgHom.comp
        (((TensorProduct.map (.id T T) f).tensorEqualizer T (T ⊗[R] S)
            (TensorProduct.map (.id T T) g)).comp
          eLHS.toAlgHom) := by
    ext x
    · simp only [TensorProduct.map_restrictScalars_comp_includeRight, AlgHom.coe_comp,
        Function.comp_apply, TensorProduct.includeLeft_apply, TensorProduct.includeRight_apply]
      change _ = eRHS.symm
        (((TensorProduct.map (.id T T) f).tensorEqualizer T (T ⊗[R] S)
          (TensorProduct.map (.id T T) g)) (eLHS (1 ⊗ₜ[R] (x ⊗ₜ[R] 1))))
      simp only [auxEquivLHS_one_tmul_one, eLHS]
      change 1 ⊗ₜ[R] (AlgHom.tensorEqualizer S S f g) (x ⊗ₜ 1) = eRHS.symm
        ((AlgHom.tensorEqualizer T (T ⊗[R] S)
          (TensorProduct.map (AlgHom.id T T) f) (TensorProduct.map (AlgHom.id T T) g))
          ((1 ⊗ₜ[R] x) ⊗ₜ[T] 1))
      rw [AlgHom.tensorEqualizer_tmul_one, AlgHom.tensorEqualizer_tmul_one']
      calc
        _ = (auxEquivRHS (S := S) f g T).symm
            (algebraMap (T ⊗[R] S) _ (1 ⊗ₜ[R] x)) :=
          (auxEquivRHS_symm_tmul (S := S) f g T x).symm
        _ = _ := by
          dsimp [eRHS, eRestrict, fTS, gTS]
          congr 1
    · simp only [TensorProduct.map_restrictScalars_comp_includeRight, AlgHom.coe_comp,
        AlgHom.coe_restrictScalars', Function.comp_apply, TensorProduct.includeRight_apply,
        eLHS]
      change _ = eRHS.symm (u (eLHS (1 ⊗ₜ[R] (1 ⊗ₜ[R] x))))
      rw [auxEquivLHS_one_one_tmul]
      rw [AlgHom.tensorEqualizer_one_tmul, AlgHom.tensorEqualizer_one_tmul]
      calc
        _ = (auxEquivRHS (S := S) f g T).symm
            ⟨1 ⊗ₜ[T] (1 ⊗ₜ[R] x), by simp only [AlgHom.mem_equalizer, map_tmul,
              AlgHom.coe_id, id_eq, show f x = g x from x.2]⟩ :=
          (auxEquivRHS_symm_tmul' (S := S) f g T x).symm
        _ = _ := by
          dsimp [eRHS, eRestrict, fTS, gTS]
          congr 1
  refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · rw [heq] at H
    rw [← Function.Bijective.of_comp_iff _ eLHS.bijective]
    rw [← Function.Bijective.of_comp_iff' eRHS.symm.bijective]
    exact H
  · rw [heq]
    apply eRHS.symm.bijective.comp
    exact H.comp eLHS.bijective

end Algebra

end Src_DotTwoTamePort032
