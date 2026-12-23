import Mathlib.Algebra.Module.SpanRank
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M035
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M047
import Conjectures.Erdos.MerelMaximalWeil.M048
import Conjectures.Erdos.MerelMaximalWeil.M049

section Src_DotTwoNeronPort016Part1

section

namespace AbelianVarieties.NOSProofs.AssociativityRestriction

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
    Topology

namespace PartialMultiplication

section Topo

variable {P : Type*} [TopologicalSpace P]

def DenseIn (S F : Set P) : Prop := F ⊆ closure (S ∩ F)

theorem denseIn_iff_dense_preimage_val (S F : Set P) :
    DenseIn S F ↔ Dense ((Subtype.val : F → P) ⁻¹' S) := by
  rw [DenseIn, Subtype.dense_iff, Subtype.image_preimage_coe, Set.inter_comm]

theorem denseIn_setOf_iff {p : P → Prop} (S : Set P) :
    DenseIn S {q | p q} ↔ Dense ((Subtype.val : {q // p q} → P) ⁻¹' S) :=
  denseIn_iff_dense_preimage_val S {q | p q}

theorem DenseIn.mono {S S' F : Set P} (h : DenseIn S F) (hS : S ⊆ S') : DenseIn S' F :=
  h.trans (closure_mono (Set.inter_subset_inter_left _ hS))

theorem DenseIn.image_iff {W : Type*} [TopologicalSpace W] {φ : W → P} (hφ : IsInducing φ) {F : Set
    P}
    (hd : DenseIn (Set.range φ) F) (S : Set W) :
    DenseIn (φ '' S) F ↔ DenseIn S (φ ⁻¹' F) := by
  constructor
  · intro h w hw
    rw [hφ.closure_eq_preimage_closure_image, Set.image_inter_preimage]
    exact h hw
  · intro h x hx
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨_, hyO, ⟨w, rfl⟩, hyF⟩ := mem_closure_iff.mp (hd hx) O hO hxO
    obtain ⟨w', hw'O, hw'S, hw'F⟩ :=
      mem_closure_iff.mp (h hyF) (φ ⁻¹' O) (hO.preimage hφ.continuous) hyO
    exact ⟨φ w', hw'O, ⟨w', hw'S, rfl⟩, hw'F⟩

theorem dense_fibre_transfer {W A B : Type*} [TopologicalSpace W] {φ : W → P} (hφ : IsOpenEmbedding
    φ)
    (pW : W → A) (pP : P → B) (g : A → B) (hg : Function.Injective g)
    (hcomm : ∀ z, pP (φ z) = g (pW z)) {S : Set P} (hS : S ⊆ Set.range φ) {SW : Set W}
    (hSW : SW = φ ⁻¹' S) (a : A)
    (hd : Dense ((Subtype.val : {q // pP q = g a} → P) ⁻¹' S)) :
    Dense ((Subtype.val : {z // pW z = a} → W) ⁻¹' SW) := by
  rw [← denseIn_setOf_iff] at hd ⊢
  have hF : φ ⁻¹' {q | pP q = g a} = {z | pW z = a} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcomm, hg.eq_iff]
  have hr : DenseIn (Set.range φ) {q | pP q = g a} := hd.mono hS
  have hSe : φ '' (φ ⁻¹' S) = S := Set.image_preimage_eq_of_subset hS
  rw [← hF, hSW]
  exact (DenseIn.image_iff hφ.isInducing hr _).mp (hSe.symm ▸ hd)

end Topo

section GenericPoint

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

theorem isLocalization_away {ϖ : R} (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ K where
  map_units := by
    rintro ⟨y, n, rfl⟩
    exact IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (pow_ne_zero n
      hϖ.ne_zero))
  surj := by
    intro z
    obtain ⟨⟨a, b, hb⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) z
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero hb) hϖ
    refine ⟨⟨a * ↑v⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    simp only at h ⊢
    have hϖn : (ϖ ^ n : R) = b * ↑v⁻¹ := by
      rw [hv, mul_assoc, mul_comm (ϖ ^ n), ← mul_assoc, Units.mul_inv, one_mul]
    rw [hϖn, map_mul, map_mul, ← mul_assoc, h]
  exists_of_eq := by
    intro x y h
    exact ⟨1, by simpa only [OneMemClass.coe_one, one_mul] using IsFractionRing.injective R K h⟩

scoped instance isOpenImmersion_specGenericFibreInclusion : IsOpenImmersion
    (specGenericFibreInclusion R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : IsLocalization.Away ϖ K := isLocalization_away R K hϖ
  exact IsOpenImmersion.of_isLocalization ϖ

theorem range_specGenericFibreInclusion :
    Set.range (specGenericFibreInclusion R K).base = {q | q ≠ IsLocalRing.closedPoint R} := by
  ext q
  constructor
  · rintro ⟨s, rfl⟩ h
    have hs : s.asIdeal.IsPrime := s.isPrime
    have h1 := congrArg PrimeSpectrum.asIdeal h
    change Ideal.comap (algebraMap R K) s.asIdeal = IsLocalRing.maximalIdeal R at h1
    rw [Ideal.eq_bot_of_prime s.asIdeal,
      Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)] at h1
    exact IsDiscreteValuationRing.not_a_field' (R := R) h1.symm
  · intro hq
    have hbot : q.asIdeal = ⊥ := by
      by_contra hne
      apply hq
      have hmax := Ideal.IsPrime.isMaximal q.isPrime hne
      exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap (algebraMap R K) (⊥ : Ideal K) = q.asIdeal
    rw [hbot, Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)]

variable {R K}

theorem isDominant_fst_specGenericFibreInclusion {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of R))
    [Smooth g] : IsDominant (pullback.fst g (specGenericFibreInclusion R K)) := by
  refine ⟨?_⟩
  rw [DenseRange, Scheme.Pullback.range_fst, dense_iff_inter_open]
  rintro O hO ⟨z, hz⟩
  have hopen : IsOpen (g.base '' O) := g.isOpenMap O hO
  let η : ↥(Spec (CommRingCat.of R)) := ⟨(⊥ : Ideal R), Ideal.isPrime_bot⟩
  have hη : η ∈ g.base '' O := by
    have hgz : g.base z ∈ g.base '' O := ⟨z, hz, rfl⟩
    have hsp : η ⤳ g.base z := (PrimeSpectrum.le_iff_specializes η (g.base z)).mp bot_le
    exact hsp.mem_open hopen hgz
  obtain ⟨o, ho, hoη⟩ := hη
  refine ⟨o, ho, ?_⟩
  change g.base o ∈ Set.range (specGenericFibreInclusion R K).base
  rw [hoη, range_specGenericFibreInclusion]
  intro h
  have h1 := congrArg PrimeSpectrum.asIdeal h
  exact IsDiscreteValuationRing.not_a_field' (R := R) h1.symm

end GenericPoint

section Algebra

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
variable {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)

def MulRel {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (a b τ : SchemeHomOver t f) : Prop :=
  NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f t τ) e =
    LXK.mul (pullback.snd t (specGenericFibreInclusion R K))
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f t a) e)
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f t b) e)

variable {K LXK f e}

theorem grj_comp_eq {B T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {g : A ⟶ B}
    (ψ : SchemeHomOver t' t) (x : SchemeHomOver t g) :
    GoodReductionJacobian.schemeHomOverComp ψ.1 ψ.2 x = NeronModelInfra.schemeHomOverComp ψ x := rfl

theorem MulRel.comp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec
    (CommRingCat.of R)}
    {a b τ : SchemeHomOver t f} (h : MulRel K LXK f e a b τ) (ψ : SchemeHomOver t' t) :
    MulRel K LXK f e (NeronModelInfra.schemeHomOverComp ψ a) (NeronModelInfra.schemeHomOverComp ψ b)
      (NeronModelInfra.schemeHomOverComp ψ τ) := by
  unfold MulRel at h ⊢
  have h2 := congrArg (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K t t' ψ)) h
  rw [← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp] at h2
  rw [h2, ← grj_comp_eq, LXK.mul_natural, grj_comp_eq, grj_comp_eq, ← schemeHomOverComp_assoc,
    ← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp, ←
      genericFibreRestrict_schemeHomOverComp]

theorem comp_e_injective [IsIso e.1] {S : Scheme.{u}} {s : S ⟶ Spec (CommRingCat.of K)}
    {x y : SchemeHomOver s (pullback.snd f (specGenericFibreInclusion R K))}
    (h : NeronModelInfra.schemeHomOverComp x e = NeronModelInfra.schemeHomOverComp y e) : x = y :=
      by
  apply Subtype.ext
  rw [← cancel_mono e.1]
  exact congrArg Subtype.val h

theorem MulRel.gfr_assoc [IsIso e.1] {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {a b c ab bc abc₁ abc₂ : SchemeHomOver t f}
    (h₁ : MulRel K LXK f e a b ab) (h₂ : MulRel K LXK f e b c bc)
    (h₃ : MulRel K LXK f e ab c abc₁) (h₄ : MulRel K LXK f e a bc abc₂) :
    genericFibreRestrict R K f t abc₁ = genericFibreRestrict R K f t abc₂ := by
  apply comp_e_injective (e := e)
  unfold MulRel at h₁ h₂ h₃ h₄
  rw [h₃, h₄, h₁, h₂, LXK.mul_assoc]

theorem fst_comp_eq_of_gfr_eq {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {x y :
    SchemeHomOver t f}
    (h : genericFibreRestrict R K f t x = genericFibreRestrict R K f t y) :
    pullback.fst t (specGenericFibreInclusion R K) ≫ x.1 =
      pullback.fst t (specGenericFibreInclusion R K) ≫ y.1 := by
  rw [← genericFibreRestrict_coe_comp_fst, ← genericFibreRestrict_coe_comp_fst, h]

theorem mulRel_iff_display (U : (pullback f f).Opens) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫
    f) f)
    (c d : SchemeHomOver (pullback.fst f f ≫ f) f) :
    MulRel K LXK f e
      (NeronModelInfra.schemeHomOverComp (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) _)
        c)
      (NeronModelInfra.schemeHomOverComp (⟨U.ι, rfl⟩ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) _)
        d) τ ↔
    (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (U.ι ≫ pullback.fst f f ≫ f) τ) e).1 =
      pullback.map (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) c)
            e)
          (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) d)
            e)).1 := by
  set incl : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) (pullback.fst f f ≫ f) := ⟨U.ι, rfl⟩
  have hmap : pullback.map (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
      (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) =
      (genericFibreRestrict R K (pullback.fst f f ≫ f) _ incl).1 :=
    (genericFibreRestrict_coe_eq_pullbackMap _ _ incl _ _).symm
  have key : (genericFibreRestrict R K (pullback.fst f f ≫ f) _ incl).1 ≫
      (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
        (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) c) e)
        (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) d)
          e)).1 =
      (LXK.mul (pullback.snd (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f _ (NeronModelInfra.schemeHomOverComp incl c)) e)
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f _ (NeronModelInfra.schemeHomOverComp incl d)) e)).1 := by
    have h := congrArg Subtype.val (LXK.mul_natural _ _ (genericFibreRestrict R K (pullback.fst f f
      ≫ f) _ incl).1
      (genericFibreRestrict R K (pullback.fst f f ≫ f) _ incl).2
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) c) e)
      (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) d) e))
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h
    rw [h, grj_comp_eq, grj_comp_eq, ← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc,
      ← genericFibreRestrict_schemeHomOverComp, ← genericFibreRestrict_schemeHomOverComp]
  rw [hmap, key, MulRel]
  exact Subtype.ext_iff

theorem mulRel_of_display (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f)
    f)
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
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (w : SchemeHomOver t (W.ι ≫ pullback.fst f f ≫ f)) (a b τ : SchemeHomOver t f)
    (ha : a.1 = w.1 ≫ W.ι ≫ pullback.fst f f) (hb : b.1 = w.1 ≫ W.ι ≫ pullback.snd f f)
    (hτ : τ.1 = w.1 ≫ m.1) : MulRel K LXK f e a b τ := by
  have relm := ((mulRel_iff_display (K := K) (LXK := LXK) (e := e) W m ⟨pullback.fst f f, rfl⟩
    ⟨pullback.snd f f, pullback.condition.symm⟩).mpr hmK).comp w
  have ea : a = NeronModelInfra.schemeHomOverComp w
      (NeronModelInfra.schemeHomOverComp (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) _)
        (⟨pullback.fst f f, rfl⟩ : SchemeHomOver (pullback.fst f f ≫ f) f)) :=
    Subtype.ext (by rw [ha]; rfl)
  have eb : b = NeronModelInfra.schemeHomOverComp w
      (NeronModelInfra.schemeHomOverComp (⟨W.ι, rfl⟩ : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) _)
        (⟨pullback.snd f f, pullback.condition.symm⟩ : SchemeHomOver (pullback.fst f f ≫ f) f)) :=
    Subtype.ext (by rw [hb]; rfl)
  have eτ : τ = NeronModelInfra.schemeHomOverComp w m := Subtype.ext (by rw [hτ]; rfl)
  rw [ea, eb, eτ]
  exact relm

end Algebra

section Restrict

variable {R : Type u} [CommRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
variable (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)

def jj : pullback (X'.ι ≫ f) (X'.ι ≫ f) ⟶ pullback f f :=
  pullback.map (X'.ι ≫ f) (X'.ι ≫ f) f f X'.ι X'.ι (𝟙 _) (Category.comp_id _) (Category.comp_id _)

@[simp]
theorem jj_fst : jj f X' ≫ pullback.fst f f = pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι :=
  pullback.lift_fst _ _ _

@[simp] theorem jj_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    jj f X' ≫ pullback.fst f f ≫ hassoc = pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι ≫ hassoc := by
  have hreassoc : jj f X' ≫ pullback.fst f f = pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι := by first | exact jj_fst .. | (apply jj_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem jj_snd : jj f X' ≫ pullback.snd f f = pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι :=
  pullback.lift_snd _ _ _

@[simp] theorem jj_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    jj f X' ≫ pullback.snd f f ≫ hassoc = pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι ≫ hassoc := by
  have hreassoc : jj f X' ≫ pullback.snd f f = pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι := by first | exact jj_snd .. | (apply jj_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

scoped instance isOpenImmersion_jj : IsOpenImmersion (jj f X') :=
  MorphismProperty.pullbackMap (P := @IsOpenImmersion) (f := X'.ι ≫ f) (g := X'.ι ≫ f) (f' := f) (g'
    := f)
    (i₁ := X'.ι) (i₂ := X'.ι) inferInstance inferInstance rfl rfl

theorem range_jj : Set.range (jj f X').base =
    {q | (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f f).base q ∈ X'} := by
  rw [jj, Scheme.Pullback.range_map, Scheme.Opens.range_ι]
  rfl

theorem jj_injective : Function.Injective (jj f X').base := (jj f X').isOpenEmbedding.injective

theorem fst_jj_apply (q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) :
    (pullback.fst f f).base ((jj f X').base q) = X'.ι.base ((pullback.fst (X'.ι ≫ f) (X'.ι ≫
      f)).base q) := by
  rw [← Scheme.Hom.comp_apply, jj_fst, Scheme.Hom.comp_apply]

theorem snd_jj_apply (q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) :
    (pullback.snd f f).base ((jj f X').base q) = X'.ι.base ((pullback.snd (X'.ι ≫ f) (X'.ι ≫
      f)).base q) := by
  rw [← Scheme.Hom.comp_apply, jj_snd, Scheme.Hom.comp_apply]

def UY : (pullback (X'.ι ≫ f) (X'.ι ≫ f)).Opens := jj f X' ⁻¹ᵁ U

theorem mem_UY (q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) : q ∈ UY f X' U ↔ (jj f X').base q ∈ U :=
    Iff.rfl

theorem coe_UY : (UY f X' U : Set ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) = (jj f X').base ⁻¹' (U : Set
    _) := rfl

theorem range_UYι_jj : Set.range ((UY f X' U).ι ≫ jj f X').base ⊆ Set.range U.ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact z.2

def w₀ : (UY f X' U : Scheme.{u}) ⟶ (U : Scheme.{u}) :=
  IsOpenImmersion.lift U.ι ((UY f X' U).ι ≫ jj f X') (range_UYι_jj f X' U)

@[simp]
theorem w₀_ι : w₀ f X' U ≫ U.ι = (UY f X' U).ι ≫ jj f X' := IsOpenImmersion.lift_fac _ _ _

@[simp] theorem w₀_ι_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    w₀ f X' U ≫ U.ι ≫ hassoc = (UY f X' U).ι ≫ jj f X' ≫ hassoc := by
  have hreassoc : w₀ f X' U ≫ U.ι = (UY f X' U).ι ≫ jj f X' := by first | exact w₀_ι .. | (apply w₀_ι <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

scoped instance isOpenImmersion_w₀ : IsOpenImmersion (w₀ f X' U) := by
  have : IsOpenImmersion (w₀ f X' U ≫ U.ι) := by rw [w₀_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ U.ι

def θ : (UY f X' U : Scheme.{u}) ⟶ (W : Scheme.{u}) := w₀ f X' U ≫ (pullback f f).homOfLE hUW

@[simp]
theorem θ_ι : θ f W X' U hUW ≫ W.ι = (UY f X' U).ι ≫ jj f X' := by
  rw [θ, Category.assoc, Scheme.homOfLE_ι, w₀_ι]

@[simp] theorem θ_ι_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    θ f W X' U hUW ≫ W.ι ≫ hassoc = (UY f X' U).ι ≫ jj f X' ≫ hassoc := by
  have hreassoc : θ f W X' U hUW ≫ W.ι = (UY f X' U).ι ≫ jj f X' := by first | exact θ_ι .. | (apply θ_ι <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

scoped instance isOpenImmersion_θ : IsOpenImmersion (θ f W X' U hUW) := by
  unfold θ; infer_instance

theorem θ_apply_coe (z : ↥(UY f X' U)) :
    ((θ f W X' U hUW).base z).1 = (jj f X').base z.1 := by
  exact congrArg (fun g : (UY f X' U : Scheme.{u}) ⟶ pullback f f => g.base z)
    (θ_ι f W X' U hUW)

variable (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧
  (pullback.snd f f).base q ∈ X' ∧ m.1.base ⟨q, hUW hq⟩ ∈ X')

include hU₂ in
theorem U_subset_range_jj : (U : Set ↑(pullback f f)) ⊆ Set.range (jj f X').base := by
  intro q hq
  rw [range_jj]
  exact ⟨(hU₂ q hq).1, (hU₂ q hq).2.1⟩

include hU₂ in
theorem range_θ : Set.range (θ f W X' U hUW).base = {w | W.ι.base w ∈ U} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    change ((θ f W X' U hUW).base z).1 ∈ U
    exact (θ_apply_coe f W X' U hUW z).symm ▸ z.2
  · intro hw
    obtain ⟨q', hq'⟩ := U_subset_range_jj f W m X' U hUW hU₂ hw
    have hq'U : q' ∈ UY f X' U := by
      change (jj f X').base q' ∈ U
      rw [hq']
      exact hw
    refine ⟨⟨q', hq'U⟩, ?_⟩
    apply Subtype.ext
    rw [θ_apply_coe]
    exact hq'

include hU₂ in
theorem range_θm : Set.range (θ f W X' U hUW ≫ m.1).base ⊆ Set.range X'.ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Hom.comp_apply]
  have hz : (jj f X').base z.1 ∈ U := z.2
  have key := (hU₂ _ hz).2.2
  have hθz : (θ f W X' U hUW).base z = ⟨(jj f X').base z.1, hUW hz⟩ := Subtype.ext (θ_apply_coe f W
    X' U hUW z)
  rw [hθz]
  exact key

def mY₁ : (UY f X' U : Scheme.{u}) ⟶ (X' : Scheme.{u}) :=
  IsOpenImmersion.lift X'.ι (θ f W X' U hUW ≫ m.1) (range_θm f W m X' U hUW hU₂)

@[simp]
theorem mY₁_ι : mY₁ f W m X' U hUW hU₂ ≫ X'.ι = θ f W X' U hUW ≫ m.1 := IsOpenImmersion.lift_fac _ _
    _

@[simp] theorem mY₁_ι_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    mY₁ f W m X' U hUW hU₂ ≫ X'.ι ≫ hassoc = θ f W X' U hUW ≫ m.1 ≫ hassoc := by
  have hreassoc : mY₁ f W m X' U hUW hU₂ ≫ X'.ι = θ f W X' U hUW ≫ m.1 := by first | exact mY₁_ι .. | (apply mY₁_ι <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem mY₁_over : mY₁ f W m X' U hUW hU₂ ≫ (X'.ι ≫ f) =
    (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f) := by
  rw [mY₁_ι_assoc, m.2, θ_ι_assoc, jj_fst_assoc]

def mY : SchemeHomOver ((UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f)) (X'.ι ≫ f)
    :=
  ⟨mY₁ f W m X' U hUW hU₂, mY₁_over f W m X' U hUW hU₂⟩

theorem mY_coe : (mY f W m X' U hUW hU₂).1 = mY₁ f W m X' U hUW hU₂ := rfl

def PhiY : (UY f X' U : Scheme.{u}) ⟶ pullback (X'.ι ≫ f) (X'.ι ≫ f) :=
  pullback.lift (f := (X'.ι ≫ f)) (g := (X'.ι ≫ f)) ((UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫
    f))
    (mY f W m X' U hUW hU₂).1 ((Category.assoc _ _ _).trans (mY f W m X' U hUW hU₂).2.symm)

def PsiY : (UY f X' U : Scheme.{u}) ⟶ pullback (X'.ι ≫ f) (X'.ι ≫ f) :=
  pullback.lift (f := (X'.ι ≫ f)) (g := (X'.ι ≫ f)) (mY f W m X' U hUW hU₂).1
    ((UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f))
    ((mY f W m X' U hUW hU₂).2.trans (by rw [Category.assoc, pullback.condition]))

@[simp]
theorem PhiY_fst : PhiY f W m X' U hUW hU₂ ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) =
    (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) := pullback.lift_fst _ _ _

@[simp] theorem PhiY_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    PhiY f W m X' U hUW hU₂ ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ hassoc = (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ hassoc := by
  have hreassoc : PhiY f W m X' U hUW hU₂ ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) = (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) := by first | exact PhiY_fst .. | (apply PhiY_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem PhiY_snd : PhiY f W m X' U hUW hU₂ ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) =
    mY₁ f W m X' U hUW hU₂ := pullback.lift_snd _ _ _

@[simp] theorem PhiY_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    PhiY f W m X' U hUW hU₂ ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ hassoc = mY₁ f W m X' U hUW hU₂ ≫ hassoc := by
  have hreassoc : PhiY f W m X' U hUW hU₂ ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) = mY₁ f W m X' U hUW hU₂ := by first | exact PhiY_snd .. | (apply PhiY_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem PsiY_fst : PsiY f W m X' U hUW hU₂ ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) =
    mY₁ f W m X' U hUW hU₂ := pullback.lift_fst _ _ _

@[simp] theorem PsiY_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    PsiY f W m X' U hUW hU₂ ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ hassoc = mY₁ f W m X' U hUW hU₂ ≫ hassoc := by
  have hreassoc : PsiY f W m X' U hUW hU₂ ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) = mY₁ f W m X' U hUW hU₂ := by first | exact PsiY_fst .. | (apply PsiY_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem PsiY_snd : PsiY f W m X' U hUW hU₂ ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) =
    (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) := pullback.lift_snd _ _ _

@[simp] theorem PsiY_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    PsiY f W m X' U hUW hU₂ ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ hassoc = (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ hassoc := by
  have hreassoc : PsiY f W m X' U hUW hU₂ ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) = (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) := by first | exact PsiY_snd .. | (apply PsiY_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem Phi_fst : firstMultiplicationChart f W m ≫ pullback.fst f f = W.ι ≫ pullback.fst f f :=
    pullback.lift_fst _ _ _

@[simp] theorem Phi_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    firstMultiplicationChart f W m ≫ pullback.fst f f ≫ hassoc = W.ι ≫ pullback.fst f f ≫ hassoc := by
  have hreassoc : firstMultiplicationChart f W m ≫ pullback.fst f f = W.ι ≫ pullback.fst f f := by first | exact Phi_fst .. | (apply Phi_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem Phi_snd : firstMultiplicationChart f W m ≫ pullback.snd f f = m.1 := pullback.lift_snd _ _ _

@[simp] theorem Phi_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    firstMultiplicationChart f W m ≫ pullback.snd f f ≫ hassoc = m.1 ≫ hassoc := by
  have hreassoc : firstMultiplicationChart f W m ≫ pullback.snd f f = m.1 := by first | exact Phi_snd .. | (apply Phi_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem Psi_fst : secondMultiplicationChart f W m ≫ pullback.fst f f = m.1 :=
    pullback.lift_fst _ _ _

@[simp] theorem Psi_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    secondMultiplicationChart f W m ≫ pullback.fst f f ≫ hassoc = m.1 ≫ hassoc := by
  have hreassoc : secondMultiplicationChart f W m ≫ pullback.fst f f = m.1 := by first | exact Psi_fst .. | (apply Psi_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem Psi_snd : secondMultiplicationChart f W m ≫ pullback.snd f f = W.ι ≫ pullback.snd f f :=
    pullback.lift_snd _ _ _

@[simp] theorem Psi_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    secondMultiplicationChart f W m ≫ pullback.snd f f ≫ hassoc = W.ι ≫ pullback.snd f f ≫ hassoc := by
  have hreassoc : secondMultiplicationChart f W m ≫ pullback.snd f f = W.ι ≫ pullback.snd f f := by first | exact Psi_snd .. | (apply Psi_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem PhiY_jj : PhiY f W m X' U hUW hU₂ ≫ jj f X' = θ f W X' U hUW
    ≫ firstMultiplicationChart f W m := by
  apply pullback.hom_ext
  · rw [Category.assoc, jj_fst, PhiY_fst_assoc, Category.assoc, Phi_fst, θ_ι_assoc, jj_fst]
  · rw [Category.assoc, jj_snd, PhiY_snd_assoc, mY₁_ι, Category.assoc, Phi_snd]

theorem PsiY_jj : PsiY f W m X' U hUW hU₂ ≫ jj f X' = θ f W X' U hUW
    ≫ secondMultiplicationChart f W m := by
  apply pullback.hom_ext
  · rw [Category.assoc, jj_fst, PsiY_fst_assoc, mY₁_ι, Category.assoc, Psi_fst]
  · rw [Category.assoc, jj_snd, PsiY_snd_assoc, Category.assoc, Psi_snd, θ_ι_assoc, jj_snd]

theorem isOpenImmersion_PhiY (hΦ : IsOpenImmersion (firstMultiplicationChart f W m)) :
    IsOpenImmersion (PhiY f W m X' U
    hUW hU₂) := by
  have : IsOpenImmersion (PhiY f W m X' U hUW hU₂ ≫ jj f X') := by rw [PhiY_jj]; infer_instance
  exact IsOpenImmersion.of_comp _ (jj f X')

theorem isOpenImmersion_PsiY (hΨ : IsOpenImmersion (secondMultiplicationChart f W m)) :
    IsOpenImmersion (PsiY f W m X' U
    hUW hU₂) := by
  have : IsOpenImmersion (PsiY f W m X' U hUW hU₂ ≫ jj f X') := by rw [PsiY_jj]; infer_instance
  exact IsOpenImmersion.of_comp _ (jj f X')

theorem range_comp_base {A B C : Scheme.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) :
    Set.range (φ ≫ ψ).base = ψ.base '' Set.range φ.base := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]

include hU₂ in
theorem image_Phi_eq : (firstMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U} =
    (jj f X').base '' Set.range (PhiY f W m X' U hUW hU₂).base := by
  rw [← range_θ f W m X' U hUW hU₂, ← range_comp_base, ← range_comp_base, PhiY_jj]

include hU₂ in
theorem image_Psi_eq : (secondMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U} =
    (jj f X').base '' Set.range (PsiY f W m X' U hUW hU₂).base := by
  rw [← range_θ f W m X' U hUW hU₂, ← range_comp_base, ← range_comp_base, PsiY_jj]

variable (hU₃ : ∀ x : X, x ∈ X' →
    Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f))
      ⁻¹'
        (U : Set ↑(pullback f f))) ∧
    Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f))
      ⁻¹'
        (U : Set ↑(pullback f f))) ∧
    Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f))
      ⁻¹'
        ((firstMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U})) ∧
    Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f))
      ⁻¹'
        ((firstMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U})) ∧
    Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f f))
      ⁻¹'
        ((secondMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U})) ∧
    Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f f))
      ⁻¹'
        ((secondMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U})))

theorem X'ι_injective : Function.Injective X'.ι.base := X'.ι.isOpenEmbedding.injective

include hU₂ hU₃ in
theorem dense_UY_fst (x : ↥X') :
    Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) //
      (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f)).base q = x} → _) ⁻¹' (UY f X' U : Set _)) :=
  dense_fibre_transfer (jj f X').isOpenEmbedding _ _ X'.ι.base (X'ι_injective X') (fst_jj_apply f
    X')
    (U_subset_range_jj f W m X' U hUW hU₂) (coe_UY f X' U) x (hU₃ x.1 x.2).1

include hU₂ hU₃ in
theorem dense_UY_snd (x : ↥X') :
    Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) //
      (pullback.snd (X'.ι ≫ f) (X'.ι ≫ f)).base q = x} → _) ⁻¹' (UY f X' U : Set _)) :=
  dense_fibre_transfer (jj f X').isOpenEmbedding _ _ X'.ι.base (X'ι_injective X') (snd_jj_apply f
    X')
    (U_subset_range_jj f W m X' U hUW hU₂) (coe_UY f X' U) x (hU₃ x.1 x.2).2.1

theorem range_PhiY_eq : Set.range (PhiY f W m X' U hUW hU₂).base =
    (jj f X').base ⁻¹' ((firstMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U}) := by
  rw [image_Phi_eq f W m X' U hUW hU₂, Set.preimage_image_eq _ (jj_injective f X')]

theorem range_PsiY_eq : Set.range (PsiY f W m X' U hUW hU₂).base =
    (jj f X').base ⁻¹' ((secondMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U}) := by
  rw [image_Psi_eq f W m X' U hUW hU₂, Set.preimage_image_eq _ (jj_injective f X')]

include hUW hU₂ in
theorem image_Phi_subset : (firstMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U}
    ⊆ Set.range (jj f X').base := by
  rw [image_Phi_eq f W m X' U hUW hU₂]
  exact Set.image_subset_range _ _

include hUW hU₂ in
theorem image_Psi_subset : (secondMultiplicationChart f W m).base '' {w | W.ι.base w ∈ U}
    ⊆ Set.range (jj f X').base := by
  rw [image_Psi_eq f W m X' U hUW hU₂]
  exact Set.image_subset_range _ _

include hU₃ in
theorem dense_PhiY_fst (x : ↥X') :
    Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) //
      (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f)).base q = x} → _) ⁻¹' Set.range (PhiY f W m X' U hUW
        hU₂).base) :=
  dense_fibre_transfer (jj f X').isOpenEmbedding _ _ X'.ι.base (X'ι_injective X') (fst_jj_apply f
    X')
    (image_Phi_subset f W m X' U hUW hU₂) (range_PhiY_eq f W m X' U hUW hU₂) x (hU₃ x.1 x.2).2.2.1

include hU₃ in
theorem dense_PhiY_snd (x : ↥X') :
    Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) //
      (pullback.snd (X'.ι ≫ f) (X'.ι ≫ f)).base q = x} → _) ⁻¹' Set.range (PhiY f W m X' U hUW
        hU₂).base) :=
  dense_fibre_transfer (jj f X').isOpenEmbedding _ _ X'.ι.base (X'ι_injective X') (snd_jj_apply f
    X')
    (image_Phi_subset f W m X' U hUW hU₂) (range_PhiY_eq f W m X' U hUW hU₂) x (hU₃ x.1 x.2).2.2.2.1

include hU₃ in
theorem dense_PsiY_fst (x : ↥X') :
    Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) //
      (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f)).base q = x} → _) ⁻¹' Set.range (PsiY f W m X' U hUW
        hU₂).base) :=
  dense_fibre_transfer (jj f X').isOpenEmbedding _ _ X'.ι.base (X'ι_injective X') (fst_jj_apply f
    X')
    (image_Psi_subset f W m X' U hUW hU₂) (range_PsiY_eq f W m X' U hUW hU₂) x
    (hU₃ x.1 x.2).2.2.2.2.1

include hU₃ in
theorem dense_PsiY_snd (x : ↥X') :
    Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) //
      (pullback.snd (X'.ι ≫ f) (X'.ι ≫ f)).base q = x} → _) ⁻¹' Set.range (PsiY f W m X' U hUW
        hU₂).base) :=
  dense_fibre_transfer (jj f X').isOpenEmbedding _ _ X'.ι.base (X'ι_injective X') (snd_jj_apply f
    X')
    (image_Psi_subset f W m X' U hUW hU₂) (range_PsiY_eq f W m X' U hUW hU₂) x
    (hU₃ x.1 x.2).2.2.2.2.2

theorem mem_UY_of_ne_closedPoint [IsLocalRing R]
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U)
    (q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)))
    (hq : (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f)).base q ≠ IsLocalRing.closedPoint R) :
    q ∈ UY f X' U := by
  change (jj f X').base q ∈ U
  apply hU₁
  have h : (pullback.fst f f ≫ f).base ((jj f X').base q) =
      (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f)).base q := by
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, jj_fst, Category.assoc]
  rw [h]
  exact hq

theorem restrict_clause {T : Scheme.{u}} (w : T ⟶ (U : Scheme.{u})) (a b : T ⟶ (X' : Scheme.{u}))
    (ha : a ≫ X'.ι = w ≫ U.ι ≫ pullback.fst f f) (hb : b ≫ X'.ι = w ≫ U.ι ≫ pullback.snd f f) :
    ∃ v : T ⟶ (UY f X' U : Scheme.{u}),
      v ≫ (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) = a ∧
      v ≫ (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) = b ∧
      v ≫ (mY f W m X' U hUW hU₂).1 ≫ X'.ι = w ≫ (pullback f f).homOfLE hUW ≫ m.1 := by
  have hab : a ≫ (X'.ι ≫ f) = b ≫ (X'.ι ≫ f) := by
    have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ ha; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra1); have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hb; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra2); rw [hra1, hra2, pullback.condition]
  let v₀ : T ⟶ pullback (X'.ι ≫ f) (X'.ι ≫ f) := pullback.lift a b hab
  have hv₀ : v₀ ≫ jj f X' = w ≫ U.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, jj_fst, pullback.lift_fst_assoc, ha, Category.assoc]
    · rw [Category.assoc, jj_snd, pullback.lift_snd_assoc, hb, Category.assoc]
  have hr : Set.range v₀.base ⊆ Set.range (UY f X' U).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (jj f X').base (v₀.base x) ∈ U
    rw [← Scheme.Hom.comp_apply, hv₀, Scheme.Hom.comp_apply]
    exact (w.base x).2
  let v : T ⟶ (UY f X' U : Scheme.{u}) := IsOpenImmersion.lift (UY f X' U).ι v₀ hr
  have hv : v ≫ (UY f X' U).ι = v₀ := IsOpenImmersion.lift_fac _ _ _
  have hvw : v ≫ w₀ f X' U = w := by
    have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hv; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra3); rw [← cancel_mono U.ι, Category.assoc, w₀_ι, hra3, hv₀]
  refine ⟨v, ?_, ?_, ?_⟩
  · have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hv; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra4); rw [hra4, pullback.lift_fst]
  · have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hv; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra5); rw [hra5, pullback.lift_snd]
  · have hra6 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hvw; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra6); rw [mY_coe, mY₁_ι, θ, Category.assoc, hra6]

end Restrict

section AssocFrame

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable (D : (pullback y y).Opens) (M : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y)

abbrev DD : Scheme.{u} := pullback (D.ι ≫ pullback.snd y y) (D.ι ≫ pullback.fst y y)

abbrev Q12 : DD y D ⟶ D := pullback.fst (D.ι ≫ pullback.snd y y) (D.ι ≫ pullback.fst y y)

abbrev Q23 : DD y D ⟶ D := pullback.snd (D.ι ≫ pullback.snd y y) (D.ι ≫ pullback.fst y y)

theorem Q12_snd : Q12 y D ≫ D.ι ≫ pullback.snd y y = Q23 y D ≫ D.ι ≫ pullback.fst y y :=
  pullback.condition

theorem Q12_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    Q12 y D ≫ D.ι ≫ pullback.snd y y ≫ hassoc = Q23 y D ≫ D.ι ≫ pullback.fst y y ≫ hassoc := by
  have hreassoc : Q12 y D ≫ D.ι ≫ pullback.snd y y = Q23 y D ≫ D.ι ≫ pullback.fst y y := by first | exact Q12_snd .. | (apply Q12_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem fst_y : pullback.fst y y ≫ y = pullback.snd y y ≫ y :=
  pullback.condition

theorem fst_y_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    pullback.fst y y ≫ y ≫ hassoc = pullback.snd y y ≫ y ≫ hassoc := by
  have hreassoc : pullback.fst y y ≫ y = pullback.snd y y ≫ y := by first | exact fst_y .. | (apply fst_y <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem M_y : M.1 ≫ y = D.ι ≫ pullback.fst y y ≫ y := M.2

theorem M_y_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    M.1 ≫ y ≫ hassoc = D.ι ≫ pullback.fst y y ≫ y ≫ hassoc := by
  have hreassoc : M.1 ≫ y = D.ι ≫ pullback.fst y y ≫ y := by first | exact M_y .. | (apply M_y <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

def mulFst : DD y D ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (Q12 y D ≫ M.1) (Q23 y D ≫ D.ι ≫ pullback.snd y y)
    (by simp only [Category.assoc, M_y, fst_y, Q12_snd_assoc])

def mulSnd : DD y D ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (Q12 y D ≫ D.ι ≫ pullback.fst y y) (Q23 y D ≫ M.1)
    (by simp only [Category.assoc, M_y, fst_y, Q12_snd_assoc])

@[simp]
theorem mulFst_fst : mulFst y D M ≫ pullback.fst y y = Q12 y D ≫ M.1 := pullback.lift_fst _ _ _

@[simp] theorem mulFst_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    mulFst y D M ≫ pullback.fst y y ≫ hassoc = Q12 y D ≫ M.1 ≫ hassoc := by
  have hreassoc : mulFst y D M ≫ pullback.fst y y = Q12 y D ≫ M.1 := by first | exact mulFst_fst .. | (apply mulFst_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem mulFst_snd : mulFst y D M ≫ pullback.snd y y = Q23 y D ≫ D.ι ≫ pullback.snd y y :=
  pullback.lift_snd _ _ _

@[simp] theorem mulFst_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    mulFst y D M ≫ pullback.snd y y ≫ hassoc = Q23 y D ≫ D.ι ≫ pullback.snd y y ≫ hassoc := by
  have hreassoc : mulFst y D M ≫ pullback.snd y y = Q23 y D ≫ D.ι ≫ pullback.snd y y := by first | exact mulFst_snd .. | (apply mulFst_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem mulSnd_fst : mulSnd y D M ≫ pullback.fst y y = Q12 y D ≫ D.ι ≫ pullback.fst y y :=
  pullback.lift_fst _ _ _

@[simp] theorem mulSnd_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    mulSnd y D M ≫ pullback.fst y y ≫ hassoc = Q12 y D ≫ D.ι ≫ pullback.fst y y ≫ hassoc := by
  have hreassoc : mulSnd y D M ≫ pullback.fst y y = Q12 y D ≫ D.ι ≫ pullback.fst y y := by first | exact mulSnd_fst .. | (apply mulSnd_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem mulSnd_snd : mulSnd y D M ≫ pullback.snd y y = Q23 y D ≫ M.1 := pullback.lift_snd _ _ _

@[simp] theorem mulSnd_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    mulSnd y D M ≫ pullback.snd y y ≫ hassoc = Q23 y D ≫ M.1 ≫ hassoc := by
  have hreassoc : mulSnd y D M ≫ pullback.snd y y = Q23 y D ≫ M.1 := by first | exact mulSnd_snd .. | (apply mulSnd_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

def A : (DD y D).Opens := mulFst y D M ⁻¹ᵁ D ⊓ mulSnd y D M ⁻¹ᵁ D

theorem mem_A (x : ↑(DD y D)) : x ∈ A y D M ↔ (mulFst y D M).base x ∈ D ∧ (mulSnd y D M).base x ∈ D
    := by
  simp only [A, TopologicalSpace.Opens.mem_inf, Scheme.Hom.mem_preimage]

theorem range_A_mulFst : Set.range ((A y D M).ι ≫ mulFst y D M).base ⊆ Set.range D.ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  exact ((mem_A y D M x.1).mp x.2).1

theorem range_A_mulSnd : Set.range ((A y D M).ι ≫ mulSnd y D M).base ⊆ Set.range D.ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  exact ((mem_A y D M x.1).mp x.2).2

def dF : (A y D M : Scheme.{u}) ⟶ D :=
  IsOpenImmersion.lift D.ι ((A y D M).ι ≫ mulFst y D M) (range_A_mulFst y D M)

def dG : (A y D M : Scheme.{u}) ⟶ D :=
  IsOpenImmersion.lift D.ι ((A y D M).ι ≫ mulSnd y D M) (range_A_mulSnd y D M)

@[simp]
theorem dF_ι : dF y D M ≫ D.ι = (A y D M).ι ≫ mulFst y D M := IsOpenImmersion.lift_fac _ _ _

@[simp] theorem dF_ι_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    dF y D M ≫ D.ι ≫ hassoc = (A y D M).ι ≫ mulFst y D M ≫ hassoc := by
  have hreassoc : dF y D M ≫ D.ι = (A y D M).ι ≫ mulFst y D M := by first | exact dF_ι .. | (apply dF_ι <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem dG_ι : dG y D M ≫ D.ι = (A y D M).ι ≫ mulSnd y D M := IsOpenImmersion.lift_fac _ _ _

@[simp] theorem dG_ι_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    dG y D M ≫ D.ι ≫ hassoc = (A y D M).ι ≫ mulSnd y D M ≫ hassoc := by
  have hreassoc : dG y D M ≫ D.ι = (A y D M).ι ≫ mulSnd y D M := by first | exact dG_ι .. | (apply dG_ι <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

def FF : (A y D M : Scheme.{u}) ⟶ Y := dF y D M ≫ M.1

def GG : (A y D M : Scheme.{u}) ⟶ Y := dG y D M ≫ M.1

def tA : (A y D M : Scheme.{u}) ⟶ Spec (CommRingCat.of R) :=
  (A y D M).ι ≫ Q12 y D ≫ D.ι ≫ pullback.fst y y ≫ y

scoped instance smooth_tA [Smooth y] : Smooth (tA y D M) := by
  unfold tA; infer_instance

theorem FF_y : FF y D M ≫ y = tA y D M := by
  simp only [FF, tA, Category.assoc, M_y, dF_ι_assoc, mulFst_fst_assoc]

theorem GG_y : GG y D M ≫ y = tA y D M := by
  simp only [GG, tA, Category.assoc, M_y, dG_ι_assoc, mulSnd_fst_assoc]

theorem assoc_of_FF_eq_GG (hFG : FF y D M = GG y D M)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (u v p q : SchemeHomOver t (D.ι ≫ pullback.fst y y ≫ y))
    (h₁ : u.1 ≫ D.ι ≫ pullback.snd y y = v.1 ≫ D.ι ≫ pullback.fst y y)
    (h₂ : p.1 ≫ D.ι ≫ pullback.fst y y = u.1 ≫ M.1)
    (h₃ : p.1 ≫ D.ι ≫ pullback.snd y y = v.1 ≫ D.ι ≫ pullback.snd y y)
    (h₄ : q.1 ≫ D.ι ≫ pullback.fst y y = u.1 ≫ D.ι ≫ pullback.fst y y)
    (h₅ : q.1 ≫ D.ι ≫ pullback.snd y y = v.1 ≫ M.1) :
    p.1 ≫ M.1 = q.1 ≫ M.1 := by
  let τ₀ : T ⟶ DD y D := pullback.lift u.1 v.1 h₁
  have hF : τ₀ ≫ mulFst y D M = p.1 ≫ D.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, mulFst_fst, pullback.lift_fst_assoc, Category.assoc, h₂]
    · rw [Category.assoc, mulFst_snd, pullback.lift_snd_assoc, Category.assoc, h₃]
  have hG : τ₀ ≫ mulSnd y D M = q.1 ≫ D.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, mulSnd_fst, pullback.lift_fst_assoc, Category.assoc, h₄]
    · rw [Category.assoc, mulSnd_snd, pullback.lift_snd_assoc, Category.assoc, h₅]
  have hr : Set.range τ₀.base ⊆ Set.range (A y D M).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    refine (mem_A y D M _).mpr ⟨?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, hF]
      exact (p.1.base x).2
    · rw [← Scheme.Hom.comp_apply, hG]
      exact (q.1.base x).2
  let τ : T ⟶ A y D M := IsOpenImmersion.lift (A y D M).ι τ₀ hr
  have hτ : τ ≫ (A y D M).ι = τ₀ := IsOpenImmersion.lift_fac _ _ _
  have hp : p.1 = τ ≫ dF y D M := by
    have hra7 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hτ; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra7); rw [← cancel_mono D.ι, Category.assoc, dF_ι, hra7, hF]
  have hq : q.1 = τ ≫ dG y D M := by
    have hra8 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hτ; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra8); rw [← cancel_mono D.ι, Category.assoc, dG_ι, hra8, hG]
  have key := congrArg (fun φ => τ ≫ φ) hFG
  simp only [FF, GG] at key
  rw [hp, hq, Category.assoc, Category.assoc]
  exact key

end AssocFrame

section Assoc

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [Smooth f] [IsSeparated f]
variable (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
variable (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
variable (hmK : (NeronModelInfra.schemeHomOverComp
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
variable (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
variable (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧
  (pullback.snd f f).base q ∈ X' ∧ m.1.base ⟨q, hUW hq⟩ ∈ X')

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth f] [IsSeparated f] [IsIso
    e.1] in
include hmK in
theorem mulRel_UY {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (z : T ⟶ (UY f X' U : Scheme.{u})) (a b τ : SchemeHomOver t f)
    (ha : a.1 = z ≫ (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι)
    (hb : b.1 = z ≫ (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι)
    (hτ : τ.1 = z ≫ (mY f W m X' U hUW hU₂).1 ≫ X'.ι) : MulRel K LXK f e a b τ := by
  have hw : (z ≫ θ f W X' U hUW) ≫ W.ι ≫ pullback.fst f f ≫ f = t := by
    rw [← a.2, ha]
    simp only [Category.assoc, θ_ι_assoc, jj_fst_assoc]
  refine mulRel_of_display W m hmK ⟨z ≫ θ f W X' U hUW, hw⟩ a b τ ?_ ?_ ?_
  · rw [ha, Category.assoc, θ_ι_assoc, jj_fst]
  · rw [hb, Category.assoc, θ_ι_assoc, jj_snd]
  · rw [hτ, mY_coe, mY₁_ι, Category.assoc]

include hmK in
theorem FF_eq_GG :
    FF (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂) = GG (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW
      hU₂) := by
  have : IsReduced (A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂) : Scheme.{u}) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
      (tA (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂))
  have : IsDominant (pullback.fst (tA (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂))
      (specGenericFibreInclusion R K)) :=
    isDominant_fst_specGenericFibreInclusion _
  refine ext_of_isDominant_of_isSeparated (X'.ι ≫ f) ?_
    (pullback.fst (tA (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)) (specGenericFibreInclusion R
      K)) ?_
  · rw [FF_y, GG_y]
  let t : (A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂) : Scheme.{u}) ⟶ Spec (CommRingCat.of R)
    :=
    tA (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)
  have ht : t = (A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q12 (X'.ι ≫ f) (UY f X' U) ≫
      (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι ≫ f := rfl
  let a : SchemeHomOver t f :=
    ⟨(A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q12 (X'.ι ≫ f) (UY f X' U) ≫ (UY f X'
      U).ι ≫
      pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι, by simp only [Category.assoc, ht]⟩
  have ha : a.1 = (A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q12 (X'.ι ≫ f) (UY f X' U)
    ≫
      (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι := rfl
  let b : SchemeHomOver t f :=
    ⟨(A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q12 (X'.ι ≫ f) (UY f X' U) ≫ (UY f X'
      U).ι ≫
      pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι, by
        simp only [Category.assoc, ht]
        rw [← fst_y (X'.ι ≫ f)]⟩
  have hb : b.1 = (A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q12 (X'.ι ≫ f) (UY f X' U)
    ≫
      (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι := rfl
  let c : SchemeHomOver t f :=
    ⟨(A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q23 (X'.ι ≫ f) (UY f X' U) ≫ (UY f X'
      U).ι ≫
      pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι, by
        simp only [Category.assoc, ht]
        rw [← fst_y (X'.ι ≫ f), ← Q12_snd_assoc (X'.ι ≫ f) (UY f X' U), ← fst_y (X'.ι ≫ f)]⟩
  have hc : c.1 = (A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q23 (X'.ι ≫ f) (UY f X' U)
    ≫
      (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) ≫ X'.ι := rfl
  let ab : SchemeHomOver t f :=
    ⟨(A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q12 (X'.ι ≫ f) (UY f X' U) ≫
      (mY f W m X' U hUW hU₂).1 ≫ X'.ι, by
        simp only [Category.assoc, ht]
        rw [M_y (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)]⟩
  have hab : ab.1 = (A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q12 (X'.ι ≫ f) (UY f X'
    U) ≫
      (mY f W m X' U hUW hU₂).1 ≫ X'.ι := rfl
  let bc : SchemeHomOver t f :=
    ⟨(A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q23 (X'.ι ≫ f) (UY f X' U) ≫
      (mY f W m X' U hUW hU₂).1 ≫ X'.ι, by
        simp only [Category.assoc, ht]
        rw [M_y (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂), ← Q12_snd_assoc (X'.ι ≫ f) (UY f X'
          U),
          ← fst_y (X'.ι ≫ f)]⟩
  have hbc : bc.1 = (A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q23 (X'.ι ≫ f) (UY f X'
    U) ≫
      (mY f W m X' U hUW hU₂).1 ≫ X'.ι := rfl
  let abc₁ : SchemeHomOver t f :=
    ⟨FF (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂) ≫ X'.ι, by rw [Category.assoc, FF_y]⟩
  have habc₁ : abc₁.1 = FF (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂) ≫ X'.ι := rfl
  let abc₂ : SchemeHomOver t f :=
    ⟨GG (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂) ≫ X'.ι, by rw [Category.assoc, GG_y]⟩
  have habc₂ : abc₂.1 = GG (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂) ≫ X'.ι := rfl
  have r₁ : MulRel K LXK f e a b ab :=
    mulRel_UY K LXK f e W m hmK X' U hUW hU₂
      ((A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q12 (X'.ι ≫ f) (UY f X' U)) a b ab
      (by rw [ha, Category.assoc]) (by rw [hb, Category.assoc]) (by rw [hab, Category.assoc])
  have r₂ : MulRel K LXK f e b c bc :=
    mulRel_UY K LXK f e W m hmK X' U hUW hU₂
      ((A (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)).ι ≫ Q23 (X'.ι ≫ f) (UY f X' U)) b c bc
      (by rw [hb, Category.assoc, Q12_snd_assoc]) (by rw [hc, Category.assoc]) (by rw [hbc,
        Category.assoc])
  have r₃ : MulRel K LXK f e ab c abc₁ :=
    mulRel_UY K LXK f e W m hmK X' U hUW hU₂ (dF (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)) ab
      c abc₁
      (by rw [hab, dF_ι_assoc, mulFst_fst_assoc]) (by rw [hc, dF_ι_assoc, mulFst_snd_assoc])
      (by rw [habc₁, FF, Category.assoc])
  have r₄ : MulRel K LXK f e a bc abc₂ :=
    mulRel_UY K LXK f e W m hmK X' U hUW hU₂ (dG (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)) a
      bc abc₂
      (by rw [ha, dG_ι_assoc, mulSnd_fst_assoc]) (by rw [hbc, dG_ι_assoc, mulSnd_snd_assoc])
      (by rw [habc₂, GG, Category.assoc])
  have key := fst_comp_eq_of_gfr_eq (MulRel.gfr_assoc r₁ r₂ r₃ r₄)
  rw [habc₁, habc₂] at key
  rw [← cancel_mono X'.ι, Category.assoc, Category.assoc]
  exact key

include hmK in
theorem hassocY {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (u v p q : SchemeHomOver t ((UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f)))
    (h₁ : u.1 ≫ (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) =
      v.1 ≫ (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f))
    (h₂ : p.1 ≫ (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) = u.1 ≫ (mY f W m X' U hUW
      hU₂).1)
    (h₃ : p.1 ≫ (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) =
      v.1 ≫ (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f))
    (h₄ : q.1 ≫ (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) =
      u.1 ≫ (UY f X' U).ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f))
    (h₅ : q.1 ≫ (UY f X' U).ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) = v.1 ≫ (mY f W m X' U hUW
      hU₂).1) :
    p.1 ≫ (mY f W m X' U hUW hU₂).1 = q.1 ≫ (mY f W m X' U hUW hU₂).1 :=
  assoc_of_FF_eq_GG (X'.ι ≫ f) (UY f X' U) (mY f W m X' U hUW hU₂)
    (FF_eq_GG K LXK f e W m hmK X' U hUW hU₂) t u v p q h₁ h₂ h₃ h₄ h₅

end Assoc

end PartialMultiplication

end

end AbelianVarieties.NOSProofs.AssociativityRestriction

namespace NeronModelInfra

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open AbelianVarieties.NOSProofs.AssociativityRestriction

theorem
  exists_forall_dense_preimage_fibre_comp_eq_comp_of_forall_dense_preimage_fibre_of_relativeGroupLaw
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [QuasiCompact f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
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
    (hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.1 (W.ι ≫ pullback.snd f f)
        (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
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
    ∃ (UY : (pullback (X'.ι ≫ f) (X'.ι ≫ f)).Opens)
      (mY : SchemeHomOver (UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f)) (X'.ι ≫ f)),
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) // (pullback.fst (X'.ι ≫ f)
        (X'.ι ≫ f)).base q = x} → ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) ⁻¹'
          (UY : Set ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) // (pullback.snd (X'.ι ≫ f)
        (X'.ι ≫ f)).base q = x} → ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) ⁻¹'
          (UY : Set ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))))) ∧
      IsOpenImmersion
          (pullback.lift (f := (X'.ι ≫ f)) (g := (X'.ι ≫ f)) (UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫
            f)) mY.1
            ((Category.assoc _ _ _).trans mY.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) // (pullback.fst (X'.ι ≫ f)
        (X'.ι ≫ f)).base q = x} → ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) ⁻¹'
          (Set.range (pullback.lift (f := (X'.ι ≫ f)) (g := (X'.ι ≫ f)) (UY.ι ≫ pullback.fst (X'.ι ≫
            f) (X'.ι ≫ f)) mY.1
            ((Category.assoc _ _ _).trans mY.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) // (pullback.snd (X'.ι ≫ f)
        (X'.ι ≫ f)).base q = x} → ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) ⁻¹'
          (Set.range (pullback.lift (f := (X'.ι ≫ f)) (g := (X'.ι ≫ f)) (UY.ι ≫ pullback.fst (X'.ι ≫
            f) (X'.ι ≫ f)) mY.1
            ((Category.assoc _ _ _).trans mY.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := (X'.ι ≫ f)) (g := (X'.ι ≫ f)) mY.1 (UY.ι ≫ pullback.snd (X'.ι ≫ f)
            (X'.ι ≫ f))
            (mY.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) // (pullback.fst (X'.ι ≫ f)
        (X'.ι ≫ f)).base q = x} → ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) ⁻¹'
          (Set.range (pullback.lift (f := (X'.ι ≫ f)) (g := (X'.ι ≫ f)) mY.1 (UY.ι ≫ pullback.snd
            (X'.ι ≫ f) (X'.ι ≫ f))
            (mY.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)) // (pullback.snd (X'.ι ≫ f)
        (X'.ι ≫ f)).base q = x} → ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f))) ⁻¹'
          (Set.range (pullback.lift (f := (X'.ι ≫ f)) (g := (X'.ι ≫ f)) mY.1 (UY.ι ≫ pullback.snd
            (X'.ι ≫ f) (X'.ι ≫ f))
            (mY.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
          (u v p q : SchemeHomOver t (UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f))),
        u.1 ≫ UY.ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) = v.1 ≫ UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι
          ≫ f) →
        p.1 ≫ UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) = u.1 ≫ mY.1 →
        p.1 ≫ UY.ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) = v.1 ≫ UY.ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι
          ≫ f) →
        q.1 ≫ UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) = u.1 ≫ UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι
          ≫ f) →
        q.1 ≫ UY.ι ≫ pullback.snd (X'.ι ≫ f) (X'.ι ≫ f) = v.1 ≫ mY.1 →
        p.1 ≫ mY.1 = q.1 ≫ mY.1) ∧
      (∀ q : ↑(pullback (X'.ι ≫ f) (X'.ι ≫ f)),
        (pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) ≫ (X'.ι ≫ f)).base q ≠ IsLocalRing.closedPoint R → q ∈
          UY) ∧
      (∀ {T : Scheme.{u}} (w : T ⟶ (U : Scheme.{u})) (a b : T ⟶ (X' : Scheme.{u})),
        a ≫ X'.ι = w ≫ U.ι ≫ pullback.fst f f → b ≫ X'.ι = w ≫ U.ι ≫ pullback.snd f f →
        ∃ v : T ⟶ (UY : Scheme.{u}),
          v ≫ UY.ι ≫ pullback.fst (X'.ι ≫ f) (X'.ι ≫ f) = a ∧ v ≫ UY.ι ≫ pullback.snd (X'.ι ≫ f)
            (X'.ι ≫ f) = b ∧
          v ≫ mY.1 ≫ X'.ι = w ≫ (pullback f f).homOfLE hUW ≫ m.1) := by
  refine ⟨PartialMultiplication.UY f X' U, PartialMultiplication.mY f W m X' U hUW hU₂, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact fun x => PartialMultiplication.dense_UY_fst f W m X' U hUW hU₂ hU₃ x
  · exact fun x => PartialMultiplication.dense_UY_snd f W m X' U hUW hU₂ hU₃ x
  · exact PartialMultiplication.isOpenImmersion_PhiY f W m X' U hUW hU₂ hΦ
  · exact fun x => PartialMultiplication.dense_PhiY_fst f W m X' U hUW hU₂ hU₃ x
  · exact fun x => PartialMultiplication.dense_PhiY_snd f W m X' U hUW hU₂ hU₃ x
  · exact PartialMultiplication.isOpenImmersion_PsiY f W m X' U hUW hU₂ hΨ
  · exact fun x => PartialMultiplication.dense_PsiY_fst f W m X' U hUW hU₂ hU₃ x
  · exact fun x => PartialMultiplication.dense_PsiY_snd f W m X' U hUW hU₂ hU₃ x
  · intro T t u v p q h₁ h₂ h₃ h₄ h₅
    exact PartialMultiplication.hassocY K LXK f e W m hmK X' U hUW hU₂ t u v p q h₁ h₂ h₃ h₄ h₅
  · exact fun q hq => PartialMultiplication.mem_UY_of_ne_closedPoint f X' U hU₁ q hq
  · intro T w a b ha hb
    exact PartialMultiplication.restrict_clause f W m X' U hUW hU₂ w a b ha hb

end NeronModelInfra
end

end Src_DotTwoNeronPort016Part1

section Src_DotTwoNeronPort086

section ProofImplementation

namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

namespace GoodReductionJacobian


namespace RelativeGroupLaw


namespace WeilExtField
namespace DIAG

end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
namespace GoodReductionJacobian
namespace RelativeGroupLaw
namespace WeilExtField
namespace DIAG

open IsLocalRing

theorem exists_nat_of_add_natCast_eq {x : WithBot ℕ∞} {k n : ℕ} (h : x + (k : WithBot ℕ∞) = n) :
    ∃ d : ℕ, x = d ∧ d + k = n := by
  induction x using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact (WithBot.bot_ne_coe h).elim
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) + (k : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := h
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, WithBot.coe_eq_coe] at h'
      exact ENat.top_ne_natCast n (by simpa only [top_add] using h')
    | coe d => exact ⟨d, rfl, by exact_mod_cast h⟩

theorem exists_nat_ringKrullDim_of_le {S : Type u} [CommRing S] [Nontrivial S] {n : ℕ}
    (h : ringKrullDim S ≤ n) : ∃ d : ℕ, ringKrullDim S = d := by
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim S := ringKrullDim_nonneg_of_nontrivial
  generalize hx : ringKrullDim S = x at h h0
  induction x using WithBot.recBotCoe with
  | bot => exact (WithBot.not_coe_le_bot (0 : ℕ∞) h0).elim
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := h
      rw [WithBot.coe_le_coe] at h'
      exact ENat.top_ne_natCast n (le_antisymm h' le_top)
    | coe d => exact ⟨d, rfl⟩

theorem height_add_le_of_strictChain {S : Type u} [CommRing S] [IsNoetherianRing S] {n : ℕ}
    (Q : Fin (n + 1) → Ideal S) (hQ : ∀ i, (Q i).IsPrime) (hlt : ∀ j : Fin n, Q j.castSucc < Q
      j.succ)
    (i : Fin (n + 1)) : (Q 0).height + (i : ℕ) ≤ (Q i).height := by
  refine Fin.induction (by simp only [Fin.val_zero, Nat.cast_zero, add_zero, le_refl])
    (fun j ih => ?_) i
  have := hQ j.castSucc
  have hh := Ideal.height_strict_mono_of_isPrime (hlt j)
  calc (Q 0).height + ((j.succ : Fin (n + 1)) : ℕ)
      = (Q 0).height + (j.castSucc : ℕ) + 1 := by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_assoc]
    _ ≤ (Q j.castSucc).height + 1 := add_le_add ih le_rfl
    _ ≤ (Q j.succ).height := Order.add_one_le_of_lt hh

theorem exists_isPrime_map_le_height_le_one
    {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsLocalRing A] [IsNoetherianRing
      B] [IsLocalRing B]
    (φ : A →+* B) (hφ : Function.Surjective φ) [IsLocalHom φ] (nA nB : ℕ)
    (_hA : ringKrullDim A = nA) (hB : ringKrullDim B = nB)
    (hCM : ∀ 𝔔 : Ideal A, 𝔔.IsPrime → ringKrullDim (A ⧸ 𝔔) + 𝔔.height = nA)
    (hRS : ((RingHom.ker φ).spanFinrank : WithBot ℕ∞) + nB = nA)
    (p : Ideal A) [hpP : p.IsPrime] (hp : p.height ≤ 1) :
    ∃ P : Ideal B, P.IsPrime ∧ p.map φ ≤ P ∧ P.height ≤ 1 := by
  classical
  set I := RingHom.ker φ with hI
  have hIfg : I.FG := IsNoetherian.noetherian I
  set μ := I.spanFinrank with hμdef
  have hμ : μ + nB = nA := by
    have h := hRS
    exact_mod_cast h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p.height = k := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hpP.ne_top)
    exact ⟨k, hk.symm⟩
  have hk1 : k ≤ 1 := by rw [hk] at hp; exact_mod_cast hp
  obtain ⟨dAp, hdAp, hdk⟩ : ∃ d : ℕ, ringKrullDim (A ⧸ p) = d ∧ d + k = nA := by
    refine exists_nat_of_add_natCast_eq ?_
    have h := hCM p hpP
    rw [hk] at h
    exact_mod_cast h
  have : Nontrivial (A ⧸ p) := ⟨⟨0, 1, fun h => hpP.ne_top (Ideal.Quotient.zero_eq_one_iff.mp h)⟩⟩
  have : IsLocalRing (A ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p)
    Ideal.Quotient.mk_surjective
  set J : Ideal (A ⧸ p) := I.map (Ideal.Quotient.mk p) with hJ
  have hJμ : J.spanFinrank ≤ μ := Ideal.spanFinrank_map_le_of_fg (Ideal.Quotient.mk p) hIfg
  have hmA : (maximalIdeal A).map (Ideal.Quotient.mk p) ≠ ⊤ := by
    rw [Ne, Ideal.map_eq_top_iff_of_ker_le (Ideal.Quotient.mk p)
      (by rw [Ideal.mk_ker]; exact le_maximalIdeal hpP.ne_top)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)]
    exact (maximalIdeal.isMaximal A).ne_top
  have hIle : I ≤ maximalIdeal A := le_maximalIdeal (RingHom.ker_ne_top φ)
  have hJne : J ≠ ⊤ := fun h => hmA (top_le_iff.mp (h ▸ Ideal.map_mono hIle))
  have hJle : J ≤ maximalIdeal (A ⧸ p) := le_maximalIdeal hJne
  have krull := Ideal.height_le_height_add_spanFinrank_of_le hJle
  have hmJ : (maximalIdeal (A ⧸ p)).map (Ideal.Quotient.mk J) ≠ ⊤ := by
    rw [Ne, Ideal.map_eq_top_iff_of_ker_le (Ideal.Quotient.mk J) (by rw [Ideal.mk_ker]; exact hJle)
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)]
    exact (maximalIdeal.isMaximal (A ⧸ p)).ne_top
  have h2 : ((((maximalIdeal (A ⧸ p)).map (Ideal.Quotient.mk J)).height : ℕ∞) : WithBot ℕ∞)
      ≤ ringKrullDim ((A ⧸ p) ⧸ J) := Ideal.height_le_ringKrullDim_of_ne_top hmJ
  have h1 : (((maximalIdeal (A ⧸ p)).height : ℕ∞) : WithBot ℕ∞) = dAp := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hdAp]
  set K : Ideal B := p.map φ with hK
  have hcomp : ((RingHom.quotientKerEquivOfSurjective hφ : A ⧸ I ≃+* B) : A ⧸ I →+* B).comp
      (Ideal.Quotient.mk I) = φ := by
    ext a
    change φ.kerLift (Ideal.Quotient.mk _ a) = φ a
    exact RingHom.kerLift_mk φ a
  have e2 : A ⧸ (I ⊔ p) ≃+* B ⧸ K := by
    refine (DoubleQuot.quotQuotEquivQuotSup I p).symm.trans ?_
    refine Ideal.quotientEquiv (p.map (Ideal.Quotient.mk I)) K
      (RingHom.quotientKerEquivOfSurjective hφ) ?_
    rw [hK, Ideal.map_map, hcomp]
  have hdimeq : ringKrullDim ((A ⧸ p) ⧸ J) = ringKrullDim (B ⧸ K) := by
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup p I), sup_comm,
      ringKrullDim_eq_of_ringEquiv e2]
  have hKle : K ≤ maximalIdeal B := by
    rw [hK, Ideal.map_le_iff_le_comap, IsLocalRing.maximalIdeal_comap]
    exact le_maximalIdeal hpP.ne_top
  have hKne : K ≠ ⊤ := fun h => (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ hKle))
  have : Nontrivial (B ⧸ K) := ⟨⟨0, 1, fun h => hKne (Ideal.Quotient.zero_eq_one_iff.mp h)⟩⟩
  obtain ⟨dBK, hdBK⟩ : ∃ d : ℕ, ringKrullDim (B ⧸ K) = d :=
    exists_nat_ringKrullDim_of_le ((ringKrullDim_quotient_le K).trans hB.le)
  have hineq : dAp ≤ dBK + μ := by
    have h3 : ((maximalIdeal (A ⧸ p)).height : ℕ∞) ≤
        ((maximalIdeal (A ⧸ p)).map (Ideal.Quotient.mk J)).height + μ :=
      krull.trans (add_le_add le_rfl (by exact_mod_cast hJμ))
    have h3' : ((((maximalIdeal (A ⧸ p)).height : ℕ∞) : WithBot ℕ∞)) ≤
        ((((maximalIdeal (A ⧸ p)).map (Ideal.Quotient.mk J)).height : ℕ∞) : WithBot ℕ∞) + (μ :
          WithBot ℕ∞) := by
      exact_mod_cast h3
    rw [h1] at h3'
    have h4 : (dAp : WithBot ℕ∞) ≤ ringKrullDim ((A ⧸ p) ⧸ J) + μ := h3'.trans (add_le_add h2
      le_rfl)
    rw [hdimeq, hdBK] at h4
    exact_mod_cast h4
  have hnB : nB ≤ dBK + 1 := by omega
  obtain ⟨l, hl⟩ : ∃ l : LTSeries (PrimeSpectrum (B ⧸ K)), l.length = nB - 1 := by
    refine (Order.le_krullDim_iff).mp ?_
    change (((nB - 1 : ℕ)) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ K)
    rw [hdBK]; exact_mod_cast (by omega : nB - 1 ≤ dBK)
  let Q : Fin (l.length + 1) → Ideal B := fun i => (l i).asIdeal.comap (Ideal.Quotient.mk K)
  have hQprime : ∀ i, (Q i).IsPrime := fun i => Ideal.comap_isPrime _ _
  have hKQ : ∀ i, K ≤ Q i := fun i x hx => by
    change (Ideal.Quotient.mk K) x ∈ (l i).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Submodule.zero_mem _
  have hQlt : ∀ j : Fin l.length, Q j.castSucc < Q j.succ := fun j => by
    have hs : (l j.castSucc).asIdeal < (l j.succ).asIdeal := l.step j
    refine lt_of_le_of_ne (Ideal.comap_mono hs.le) (fun h => hs.ne ?_)
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h
  have hchain := height_add_le_of_strictChain Q hQprime hQlt (Fin.last _)
  have htop : ((Q (Fin.last _)).height : ℕ∞) ≤ nB := by
    have h := Ideal.height_le_ringKrullDim_of_ne_top (hQprime (Fin.last _)).ne_top
    rw [hB] at h
    exact_mod_cast h
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (Q 0).height = a := by
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top (hQprime 0).ne_top)
    exact ⟨a, ha.symm⟩
  refine ⟨Q 0, hQprime 0, hKQ 0, ?_⟩
  rw [ha] at hchain ⊢
  simp only [Fin.val_last, hl] at hchain
  have hfin : (a : ℕ∞) + ((nB - 1 : ℕ) : ℕ∞) ≤ nB := hchain.trans htop
  have : a + (nB - 1) ≤ nB := by exact_mod_cast hfin
  exact_mod_cast (by omega : a ≤ 1)

end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u

namespace GoodReductionJacobian


namespace RelativeGroupLaw


namespace WeilExtField
namespace DIAG

end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
namespace GoodReductionJacobian
namespace RelativeGroupLaw
namespace WeilExtField
namespace DIAG

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem coheight_fromSpecStalk {X : Scheme.{u}} (x : X) (p : ↥(Spec (X.presheaf.stalk x))) :
    Order.coheight ((X.fromSpecStalk x).base p) = Order.coheight p := by
  have hemb := (X.fromSpecStalk x).isEmbedding
  have hspec_iff : ∀ a b : ↥(Spec (X.presheaf.stalk x)),
      (X.fromSpecStalk x).base a ⤳ (X.fromSpecStalk x).base b ↔ a ⤳ b :=
    fun a b => hemb.specializes_iff
  have hstrict : StrictMono (α := ↥(Spec (X.presheaf.stalk x))) (X.fromSpecStalk x).base :=
    fun a b hab => ⟨(hspec_iff b a).mpr hab.1, fun hle => hab.2 ((hspec_iff a b).mp hle)⟩
  have hpx : (X.fromSpecStalk x).base p ⤳ x := by
    have hmem : (X.fromSpecStalk x).base p ∈ Set.range (X.fromSpecStalk x).base := ⟨p, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem; exact hmem
  apply le_antisymm
  · rw [Order.coheight_le_iff']
    intro l hl_head
    have hmem : ∀ j, ∃ q : ↥(Spec (X.presheaf.stalk x)),
        (X.fromSpecStalk x).base q = l.toFun j := by
      intro j
      have hle : (X.fromSpecStalk x).base p ≤ l.toFun j := hl_head ▸ LTSeries.head_le l j
      have hgen : l.toFun j ⤳ x :=
        Specializes.trans (show l.toFun j ⤳ (X.fromSpecStalk x).base p from hle) hpx
      have hmem' : l.toFun j ∈ Set.range (X.fromSpecStalk x).base := by
        rw [Scheme.range_fromSpecStalk]; exact hgen
      exact hmem'
    choose g hg using hmem
    have hgstep : ∀ j : Fin l.length, g j.castSucc < g j.succ := by
      intro j
      have hl_step := l.step j
      refine ⟨(hspec_iff _ _).mp ?_, fun hba => ?_⟩
      · rw [hg, hg]; exact hl_step.1
      · exact hl_step.2 ((hg j.succ) ▸ (hg j.castSucc) ▸ (hspec_iff _ _).mpr hba)
    set l' : LTSeries ↥(Spec (X.presheaf.stalk x)) := ⟨l.length, g, hgstep⟩ with hl'
    have hl'_head : l'.head = p :=
      hemb.injective ((hg 0).trans (hl_head ▸ rfl))
    calc (l.length : ℕ∞) = l'.length := rfl
      _ ≤ Order.coheight l'.head := Order.length_le_coheight_head
      _ = Order.coheight p := by rw [hl'_head]
  · rw [Order.coheight_le_iff']
    intro l hl_head
    have := Order.length_le_coheight_head (p := l.map (X.fromSpecStalk x).base hstrict)
    rwa [LTSeries.head_map, hl_head, LTSeries.map_length] at this

theorem ringKrullDim_stalk_fromSpecStalk {X : Scheme.{u}} (x : X) (p : ↥(Spec (X.presheaf.stalk
  x))) :
    ringKrullDim (X.presheaf.stalk ((X.fromSpecStalk x).base p)) = p.asIdeal.height := by
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, coheight_fromSpecStalk,
    ← AlgebraicGeometry.idealHeight_eq_coheight]

theorem exists_specializes_diagonal_of_ringKrullDim_le_one_of_quotient_add_height
    {R : Type u} [CommRing R] {T : Scheme.{u}} [IsLocallyNoetherian T]
    (t : T ⟶ Spec (CommRingCat.of R)) [IsLocallyNoetherian (pullback t t)] (y : T)
    (nA : ℕ) (hA : ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) = nA)
    (hCM : ∀ 𝔔 : Ideal ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)), 𝔔.IsPrime →
      ringKrullDim (((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) ⧸ 𝔔) + 𝔔.height
        = nA)
    (hRS : ((RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank : WithBot ℕ∞)
        + ringKrullDim (T.presheaf.stalk y)
      = ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)))
    (η : ↑(pullback t t)) (hη : η ⤳ (pullback.diagonal t).base y)
    (hdim : ringKrullDim ((pullback t t).presheaf.stalk η) ≤ 1) :
    ∃ ξ : T, ξ ⤳ y ∧ ringKrullDim (T.presheaf.stalk ξ) ≤ 1 ∧ η ⤳ (pullback.diagonal t).base ξ := by
  classical
  have : IsNoetherianRing ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) :=
    inferInstance
  have : IsNoetherianRing (T.presheaf.stalk y) := inferInstance
  have : IsLocalHom ((pullback.diagonal t).stalkMap y).hom := inferInstance
  have hφ : Function.Surjective ((pullback.diagonal t).stalkMap y).hom :=
    (pullback.diagonal t).stalkMap_surjective y
  obtain ⟨nB, hB, hμ⟩ : ∃ nB : ℕ, ringKrullDim (T.presheaf.stalk y) = nB ∧
      nB + (RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank = nA := by
    refine exists_nat_of_add_natCast_eq ?_
    rw [add_comm, hRS, hA]
  have hRS' : ((RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank : WithBot ℕ∞) + nB
    = nA := by
    exact_mod_cast (show (RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank + nB = nA
      by omega)
  obtain ⟨p, hp⟩ : ∃ p : ↥(Spec ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y))),
      ((pullback t t).fromSpecStalk ((pullback.diagonal t).base y)).base p = η := by
    have hmem : η ∈ Set.range ((pullback t t).fromSpecStalk ((pullback.diagonal t).base y)).base :=
      by
      rw [Scheme.range_fromSpecStalk]; exact hη
    exact hmem
  have hp_ht : p.asIdeal.height ≤ 1 := by
    have h := ringKrullDim_stalk_fromSpecStalk ((pullback.diagonal t).base y) p
    rw [hp] at h
    have h' : (p.asIdeal.height : WithBot ℕ∞) ≤ 1 := h ▸ hdim
    exact_mod_cast h'
  have hp_prime : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨P, hPprime, hPle, hPht⟩ := exists_isPrime_map_le_height_le_one
    ((pullback.diagonal t).stalkMap y).hom hφ nA nB hA hB hCM hRS' p.asIdeal hp_ht
  let qP : ↥(Spec (T.presheaf.stalk y)) := ⟨P, hPprime⟩
  refine ⟨(T.fromSpecStalk y).base qP, ?_, ?_, ?_⟩
  · have hmem : (T.fromSpecStalk y).base qP ∈ Set.range (T.fromSpecStalk y).base := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem; exact hmem
  · rw [ringKrullDim_stalk_fromSpecStalk y qP]
    exact_mod_cast hPht
  · have hnat : (pullback.diagonal t).base ((T.fromSpecStalk y).base qP) =
        ((pullback t t).fromSpecStalk ((pullback.diagonal t).base y)).base
          ((Spec.map ((pullback.diagonal t).stalkMap y)).base qP) := by
      have key := congrArg (fun k => (Scheme.Hom.toLRSHom k).base qP)
        (Scheme.SpecMap_stalkMap_fromSpecStalk (pullback.diagonal t) (x := y))
      exact key.symm
    rw [hnat, ← hp]
    refine ((pullback t t).fromSpecStalk ((pullback.diagonal t).base
      y)).isEmbedding.specializes_iff.mpr ?_
    refine (PrimeSpectrum.le_iff_specializes _ _).mp ?_
    change p.asIdeal ≤ ((Spec.map ((pullback.diagonal t).stalkMap y)).base qP).asIdeal
    exact Ideal.map_le_iff_le_comap.mp hPle

end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u

namespace GoodReductionJacobian


namespace RelativeGroupLaw


namespace WeilExtField
namespace DIAG

end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
namespace GoodReductionJacobian
namespace RelativeGroupLaw
namespace WeilExtField
namespace DIAG

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem exists_specializes_ringKrullDim_stalk_le_one {X : Scheme.{u}} (x : X) :
    ∃ ξ : X, ξ ⤳ x ∧ ringKrullDim (X.presheaf.stalk ξ) ≤ 1 := by
  have hZ : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hZc : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  let ξ := hZ.genericPoint
  have hξ : IsGenericPoint ξ (irreducibleComponent x) := hZ.isGenericPoint_genericPoint hZc
  refine ⟨ξ, hξ.specializes mem_irreducibleComponent, ?_⟩
  have hmax : IsMax ξ := by
    intro b hb
    have hbξ : b ⤳ ξ := hb
    have hsub : irreducibleComponent x ⊆ closure {b} := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hbξ))
        isClosed_closure
    have heq : closure {b} = irreducibleComponent x :=
      eq_irreducibleComponent (isIrreducible_singleton.closure).isPreirreducible hsub
    change ξ ⤳ b
    rw [specializes_iff_mem_closure, hξ.def, ← heq]
    exact subset_closure (Set.mem_singleton b)
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hmax]
  exact_mod_cast zero_le_one

theorem dense_of_forall_ringKrullDim_le_one {X : Scheme.{u}} (V : X.Opens)
    (hV : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → x ∈ V) : Dense (V : Set X) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hx⟩
  obtain ⟨ξ, hξx, hξ⟩ := exists_specializes_ringKrullDim_stalk_le_one x
  exact ⟨ξ, hξx.mem_open hO hx, hV ξ hξ⟩

theorem dense_inf_preimage_of_dense {R : Type u} [CommRing R] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) [UniversallyOpen t] (V : T.Opens) (hV : Dense (V : Set T)) :
    Dense ((((pullback.fst t t) ⁻¹ᵁ V ⊓ (pullback.snd t t) ⁻¹ᵁ V : (pullback t t).Opens)) : Set
      ↑(pullback t t)) := by
  have h1 : Dense (((pullback.fst t t) ⁻¹ᵁ V : (pullback t t).Opens) : Set ↑(pullback t t)) :=
    hV.preimage (Scheme.Hom.isOpenMap (pullback.fst t t))
  have h2 : Dense (((pullback.snd t t) ⁻¹ᵁ V : (pullback t t).Opens) : Set ↑(pullback t t)) :=
    hV.preimage (Scheme.Hom.isOpenMap (pullback.snd t t))
  rw [TopologicalSpace.Opens.coe_inf]
  exact h1.inter_of_isOpen_left h2 ((pullback.fst t t) ⁻¹ᵁ V).2

end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u

noncomputable section
namespace GoodReductionJacobian


namespace RelativeGroupLaw


namespace WeilExtField
namespace C3


end C3
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
noncomputable section
namespace GoodReductionJacobian
namespace RelativeGroupLaw
namespace WeilExtField
namespace C3
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian
open TopologicalSpace
open Topology

variable {k : Type u} [Field k] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}

theorem eq_one_of_mul_eq (G : RelativeGroupLaw k f) {S : Scheme.{u}}
    (g : S ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver g f) (h : G.mul g x y = y) : x = G.one g := by
  calc x = G.mul g x (G.one g) := (G.mul_one g x).symm
    _ = G.mul g x (G.mul g y (G.inv g y)) := by rw [G.mul_inv_cancel]
    _ = G.mul g (G.mul g x y) (G.inv g y) := by rw [G.mul_assoc]
    _ = G.one g := by rw [h, G.mul_inv_cancel]
omit [Field k] in
theorem isDominant_homOfLE_inf {X : Scheme.{u}} (U V : X.Opens) (hV : Dense (V : Set X)) :
    IsDominant (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) := by
  rw [isDominant_iff]
  have hrange : Set.range (X.homOfLE (inf_le_left : U ⊓ V ≤ U)).base =
      (Subtype.val : ↥U → X) ⁻¹' ((U ⊓ V : X.Opens) : Set X) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).base x).1 ∈ ((U ⊓ V : X.Opens) : Set X)
      exact (Scheme.homOfLE_apply (X := X) (inf_le_left : U ⊓ V ≤ U)
        (show ↥(U ⊓ V) from x)).symm ▸ x.2
    · intro hy
      refine ⟨⟨y.1, hy⟩, ?_⟩
      exact Subtype.ext (Scheme.homOfLE_apply (X := X)
        (inf_le_left : U ⊓ V ≤ U) ⟨y.1, hy⟩)
  intro y
  rw [hrange]
  have hcl : (Subtype.val ⁻¹' closure ((U ⊓ V : X.Opens) : Set X) : Set ↥U) =
      closure (Subtype.val ⁻¹' ((U ⊓ V : X.Opens) : Set X)) :=
    (IsOpen.isOpenMap_subtype_val U.2).preimage_closure_eq_closure_preimage continuous_subtype_val _
  have hy : y ∈ closure (Subtype.val ⁻¹' ((U ⊓ V : X.Opens) : Set X) : Set ↥U) := by
    rw [← hcl]
    change y.1 ∈ closure ((U : Set X) ∩ (V : Set X))
    exact hV.open_subset_closure_inter U.2 y.2
  exact hy

theorem diagonal_restrict_comp_eq_unit (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : Dense (V : Set T)) (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hrec : ∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1,
              by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1,
            by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) :
    (pullback.diagonal t ∣_ W) ≫ d.1 =
      ((pullback.diagonal t) ⁻¹ᵁ W).ι ≫ t ≫ (G.one (𝟙 (Spec (CommRingCat.of k)))).1 := by
  have : IsReduced T :=
    AlgebraicGeometry.isReduced_of_smooth_of_field t
  set U : T.Opens := (pullback.diagonal t) ⁻¹ᵁ W with hU
  have : IsReduced (U : Scheme.{u}) := isReduced_of_isOpenImmersion U.ι
  set e := G.one (𝟙 (Spec (CommRingCat.of k))) with he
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
  have := isDominant_homOfLE_inf U V hV
  refine ext_of_isDominant_of_isSeparated f (hL.trans hR.symm) (T.homOfLE (inf_le_left : U ⊓ V ≤
    U)) ?_
  set a : (U ⊓ V).toScheme ⟶ W.toScheme := T.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ (pullback.diagonal
    t ∣_ W)
    with ha
  set b : (U ⊓ V).toScheme ⟶ V.toScheme := T.homOfLE (inf_le_right : U ⊓ V ≤ V) with hb0
  have hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι := by
    rw [ha, Category.assoc, hΔfst, Scheme.homOfLE_ι, hb0, Scheme.homOfLE_ι]
  have hc : a ≫ W.ι ≫ pullback.snd t t = b ≫ V.ι := by
    rw [ha, Category.assoc, hΔsnd, Scheme.homOfLE_ι, hb0, Scheme.homOfLE_ι]
  have key := hrec _ a b b hb hc
  have hone := eq_one_of_mul_eq G _ _ _ key
  have h1 : a ≫ d.1 = (a ≫ W.ι ≫ pullback.fst t t ≫ t) ≫ e.1 := by
    have h2 := congrArg Subtype.val hone
    rw [← G.one_natural (𝟙 (Spec (CommRingCat.of k))) (a ≫ W.ι ≫ pullback.fst t t ≫ t)
      (a ≫ W.ι ≫ pullback.fst t t ≫ t) (Category.comp_id _)] at h2
    exact h2
  calc T.homOfLE _ ≫ (pullback.diagonal t ∣_ W) ≫ d.1 = a ≫ d.1 := by rw [ha, Category.assoc]
    _ = (a ≫ W.ι ≫ pullback.fst t t ≫ t) ≫ e.1 := h1
    _ = T.homOfLE _ ≫ U.ι ≫ t ≫ e.1 := by
        rw [ha]
        simp only [Category.assoc]
        have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hΔfst; (try simp only [Category.assoc, Category.comp_id, Category.id_comp] at hra1); rw [hra1]

end C3
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
noncomputable section

end

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian
open Topology

namespace GoodReductionJacobian


namespace RelativeGroupLaw


namespace WeilExtField
namespace C3b

end C3b
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open Topology
open GoodReductionJacobian.RelativeGroupLaw
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian
namespace GoodReductionJacobian
namespace RelativeGroupLaw
namespace WeilExtField
namespace C3b

theorem exists_rationalMap_component_affine
    {k : Type u} [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV1 : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f)
    (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f)
    (hVV : ∀ p : ↑(pullback t t), (pullback.fst t t).base p ∈ V → (pullback.snd t t).base p ∈ V → p
      ∈ W)
    (hrec : ∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1,
              by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1,
            by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩)
    (hmax : ∀ (W' : (pullback t t).Opens) (d' : SchemeHomOver (W'.ι ≫ pullback.fst t t ≫ t) f)
        (W₀ : (pullback t t).Opens) (h₀ : W₀ ≤ W ⊓ W'),
        ((W' : Set ↑(pullback t t)) ⊆ closure (W₀ : Set ↑(pullback t t))) →
        (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 = (pullback t t).homOfLE (h₀.trans
          inf_le_right) ≫ d'.1 →
        W' ≤ W ∧ ∀ (S : Scheme.{u}) (a' : S ⟶ ↑W') (a : S ⟶ ↑W), a' ≫ W'.ι = a ≫ W.ι → a' ≫ d'.1 =
          a ≫ d.1)
    (y : T) (P₀ : (pullback t t).Opens) [IrreducibleSpace (P₀ : Scheme.{u})]
    (hyP₀ : (pullback.diagonal t).base y ∈ P₀)
    (H : A.Opens) (hHe : ∀ s : ↥(Spec (CommRingCat.of k)), (G.one (𝟙 (Spec (CommRingCat.of
      k)))).1.base s ∈ H) :
    ∃ u : (P₀ : Scheme.{u}) ⤏ (H : Scheme.{u}),
      (∀ p : ↥P₀, p ∈ u.domain → P₀.ι.base p ∈ W) ∧
      (∀ ξ : T, ξ ∈ V → ξ ⤳ y →
        ∃ hξ : (pullback.diagonal t).base ξ ∈ P₀, (⟨(pullback.diagonal t).base ξ, hξ⟩ : ↥P₀) ∈
          u.domain) := by
  classical
  have : IsReduced (pullback t t) :=
    AlgebraicGeometry.isReduced_of_smooth_of_field (pullback.fst t t ≫ t)
  have hV : Dense (V : Set T) :=
    GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG.dense_of_forall_ringKrullDim_le_one V
      hV1
  have hC3a := GoodReductionJacobian.RelativeGroupLaw.WeilExtField.C3.diagonal_restrict_comp_eq_unit
    G t V hV v W d hrec
  have hdΔ : ∀ (θ : T) (hθ : (pullback.diagonal t).base θ ∈ W),
      d.1.base ⟨(pullback.diagonal t).base θ, hθ⟩ ∈ H := by
    intro θ hθ
    have hθ' : θ ∈ (pullback.diagonal t) ⁻¹ᵁ W := by rw [Scheme.Hom.mem_preimage]; exact hθ
    let z : ((pullback.diagonal t) ⁻¹ᵁ W).toScheme := ⟨θ, hθ'⟩
    have e1 := congrArg
      (fun φ : ((pullback.diagonal t) ⁻¹ᵁ W).toScheme ⟶ A => φ z) hC3a
    simp only [Scheme.Hom.comp_apply] at e1
    have e2 : (pullback.diagonal t ∣_ W) z =
        (⟨(pullback.diagonal t) θ, hθ⟩ : W.toScheme) :=
      Subtype.ext (morphismRestrict_base_coe (pullback.diagonal t) W z)
    rw [e2] at e1
    exact e1.symm ▸ hHe _
  have key : ∀ θ : T, θ ∈ V → θ ⤳ y →
      (pullback.diagonal t).base θ ∈ P₀ ∧ (pullback.diagonal t).base θ ∈ W := by
    intro θ hθV hθy
    refine ⟨(hθy.map (Scheme.Hom.continuous (pullback.diagonal t))).mem_open P₀.2 hyP₀, hVV _ ?_ ?_⟩
    · rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]; exact hθV
    · rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]; exact hθV
  obtain ⟨θ₀, hθ₀y, hθ₀dim⟩ :=
    DIAG.exists_specializes_ringKrullDim_stalk_le_one y
  have hθ₀V : θ₀ ∈ V := hV1 θ₀ hθ₀dim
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
  have hℓmem : ∀ z : U₀.toScheme, ℓ z ∈ d.1 ⁻¹ᵁ H := by
    intro z
    have hz : P₀.ι.base (U₀.ι.base z) ∈ WH := (Scheme.Hom.mem_preimage _).mp z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = ℓ.base z := by
      apply W.ι.isOpenEmbedding.injective
      refine hwz.trans ?_
      show P₀.ι.base (U₀.ι.base z) = W.ι.base (ℓ.base z)
      simpa only [Scheme.Hom.comp_apply] using
        (congrArg (fun φ : U₀.toScheme ⟶ pullback t t => φ z) hℓ).symm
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
    have : IsDominant ((P₀ : Scheme.{u}).homOfLE hW₀g) := by
      rw [isDominant_iff]
      have hrange : Set.range ((P₀ : Scheme.{u}).homOfLE hW₀g).base =
          (Subtype.val : ↥g.domain → ↥P₀) ⁻¹' (SetLike.coe W₀) := by
        ext q; constructor
        · rintro ⟨x, rfl⟩
          change (((P₀ : Scheme.{u}).homOfLE hW₀g).base x).1 ∈ (SetLike.coe W₀)
          exact (Scheme.homOfLE_apply (X := P₀.toScheme) hW₀g
            (show ↥W₀ from x)).symm ▸ x.2
        · intro hq
          exact ⟨⟨q.1, hq⟩, Subtype.ext
            (Scheme.homOfLE_apply (X := P₀.toScheme) hW₀g ⟨q.1, hq⟩)⟩
      intro q
      rw [hrange]
      have hcl : (Subtype.val ⁻¹' closure (SetLike.coe W₀) : Set ↥g.domain) =
          closure (Subtype.val ⁻¹' (SetLike.coe W₀)) :=
        (IsOpen.isOpenMap_subtype_val g.domain.2).preimage_closure_eq_closure_preimage
          continuous_subtype_val _
      have hq : q ∈ closure (Subtype.val ⁻¹' (SetLike.coe W₀) : Set ↥g.domain) := by
        rw [← hcl]; exact hW₀d q.1
      exact hq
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
    have hdense' : ((W' : (pullback t t).Opens) : Set ↑(pullback t t)) ⊆ closure (W₀' : Set
      ↑(pullback t t)) := by
      rintro _ ⟨q, -, rfl⟩
      have hq : q ∈ closure (SetLike.coe W₀) := hW₀d q
      have := image_closure_subset_closure_image (Scheme.Hom.continuous P₀.ι) ⟨q, hq, rfl⟩
      rwa [← Scheme.Hom.coe_image] at this
    have hagree' : (pullback t t).homOfLE (h₀.trans inf_le_left) ≫ d.1 =
        (pullback t t).homOfLE (h₀.trans inf_le_right) ≫ d'.1 := by
      let j := Scheme.Hom.isoImage P₀.ι W₀
      rw [← cancel_epi j.hom]
      have hL : j.hom ≫ (pullback t t).homOfLE (h₀.trans inf_le_left) = (P₀ : Scheme.{u}).homOfLE
        hW₀g₀ ≫ ℓ := by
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

end C3b
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open Topology
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian

namespace GoodReductionJacobian


namespace RelativeGroupLaw


namespace WeilExtField
namespace DIAG

end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open Topology
open GoodReductionJacobian.RelativeGroupLaw
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian
namespace GoodReductionJacobian
namespace RelativeGroupLaw
namespace WeilExtField
namespace DIAG

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

theorem exists_nat_ringKrullDim_eq_of_isRegularLocalRing (A : Type u) [CommRing A]
  [IsRegularLocalRing A] :
    ∃ n : ℕ, ringKrullDim A = n :=
  ⟨(maximalIdeal A).spanFinrank, (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm⟩

theorem isCohenMacaulayOfDim_of_isRegularLocalRing (A : Type u) [CommRing A] [IsRegularLocalRing A]
    (n : ℕ) (hA : ringKrullDim A = n) : IsCohenMacaulayOfDim A n := by
  have : IsNoetherianRing A := inferInstance
  refine ⟨hA, ?_⟩
  have h := IsRegularLocalRing.depth_self_eq_ringKrullDim A
  rw [hA] at h
  have h' : ((Module.depth A A : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := by
    rw [h, WithBot.coe_natCast]
  exact WithBot.coe_injective h'

theorem ringKrullDim_quotient_add_height_of_isRegularLocalRing (A : Type u) [CommRing A]
  [IsRegularLocalRing A]
    (n : ℕ) (hA : ringKrullDim A = n) :
    ∀ 𝔔 : Ideal A, 𝔔.IsPrime → ringKrullDim (A ⧸ 𝔔) + 𝔔.height = n := by
  intro 𝔔 h𝔔
  have : IsNoetherianRing A := inferInstance
  exact IsLocalRing.IsCohenMacaulayOfDim.ringKrullDim_quotient_add_height
    (isCohenMacaulayOfDim_of_isRegularLocalRing A n hA) 𝔔

theorem krull_transfer_inputs
    (k : Type u) [Field k]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t] (y : T) :
    ∃ nA : ℕ, ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) = nA ∧
      (∀ 𝔔 : Ideal ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)), 𝔔.IsPrime →
        ringKrullDim (((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) ⧸ 𝔔) +
          𝔔.height = nA) ∧
      ((RingHom.ker ((pullback.diagonal t).stalkMap y).hom).spanFinrank : WithBot ℕ∞)
          + ringKrullDim (T.presheaf.stalk y)
        = ringKrullDim ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) := by
  have hregP : IsRegularLocalRing ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y)) :=
    AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := pullback.fst t t ≫ t) _
  have hregT : IsRegularLocalRing (T.presheaf.stalk y) :=
    AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := t) y
  obtain ⟨nA, hA⟩ := exists_nat_ringKrullDim_eq_of_isRegularLocalRing
    ((pullback t t).presheaf.stalk ((pullback.diagonal t).base y))
  refine ⟨nA, hA, ringKrullDim_quotient_add_height_of_isRegularLocalRing _ nA hA, ?_⟩
  exact IsRegularLocalRing.spanFinrank_ker_add_ringKrullDim_eq ((pullback.diagonal t).stalkMap
    y).hom
    ((pullback.diagonal t).stalkMap_surjective y)

end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open Topology
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian

namespace GoodReductionJacobian


namespace RelativeGroupLaw


namespace WeilExtField
namespace DIAG
namespace B

end B
end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open Topology
open GoodReductionJacobian.RelativeGroupLaw
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian
namespace GoodReductionJacobian
namespace RelativeGroupLaw
namespace WeilExtField
namespace DIAG
namespace B

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem isIntegral_and_isLocallyNoetherian_and_isIntegrallyClosed_of_isIrreducible
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : IsIrreducible (U : Set X)) :
    IsIntegral (U : Scheme.{u}) ∧ IsLocallyNoetherian (U : Scheme.{u}) ∧
      ∀ p : ↥U, IsIntegrallyClosed ((U : Scheme.{u}).presheaf.stalk p) := by
  have : IsReduced X := by
    have : ∀ x : X, IsReduced (X.presheaf.stalk x) := fun x =>
      haveI := (hX x).1
      inferInstance
    exact isReduced_of_isReduced_stalk X
  have : IrreducibleSpace (U : Scheme.{u}) := Subtype.irreducibleSpace hU
  refine ⟨(isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨‹_›, inferInstance⟩,
    inferInstance, ?_⟩
  intro p
  have := (hX p.1).2
  exact IsIntegrallyClosed.of_equiv (U.stalkIso p).symm.commRingCatIsoToRingEquiv

theorem exists_isAffineOpen_forall_mem_of_isLocalRing
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}} (e : Spec (CommRingCat.of R) ⟶ A) :
    ∃ H : A.Opens, IsAffineOpen H ∧ ∀ s : ↥(Spec (CommRingCat.of R)), e.base s ∈ H := by
  obtain ⟨_, ⟨H, hH, rfl⟩, hxH, -⟩ := A.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (e.base (IsLocalRing.closedPoint R))) isOpen_univ
  exact ⟨H, hH, fun s =>
    ((IsLocalRing.specializes_closedPoint s).map e.base.hom.continuous).mem_open H.2 hxH⟩

theorem specializes_ι_of_specializes {X : Scheme.{u}} (U : X.Opens) {a b : ↥U} (h : a ⤳ b) :
    U.ι.base a ⤳ U.ι.base b :=
  h.map U.ι.base.hom.continuous

theorem specializes_of_specializes_ι {X : Scheme.{u}} (U : X.Opens) {a b : ↥U} (h : U.ι.base a ⤳
  U.ι.base b) :
    a ⤳ b :=
  U.ι.isOpenEmbedding.isInducing.specializes_iff.mp h

theorem ringKrullDim_stalk_ι {X : Scheme.{u}} (U : X.Opens) (a : ↥U) :
    ringKrullDim (X.presheaf.stalk (U.ι.base a)) = ringKrullDim ((U : Scheme.{u}).presheaf.stalk a)
      :=
  ringKrullDim_eq_of_ringEquiv (U.stalkIso a).symm.commRingCatIsoToRingEquiv

theorem ι_base_apply_mk {X : Scheme.{u}} (U : X.Opens) (x : X) (hx : x ∈ U) : U.ι.base ⟨x, hx⟩ = x
  :=
  rfl

end B
end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open Topology
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian

namespace GoodReductionJacobian


namespace RelativeGroupLaw


namespace WeilExtField
namespace DIAG


end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open Topology
open GoodReductionJacobian.RelativeGroupLaw
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian
namespace GoodReductionJacobian
namespace RelativeGroupLaw
namespace WeilExtField
namespace DIAG
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian
open Topology

theorem diag_assembly
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV1 : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1,
              by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1, by
            rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) := by
  classical
  have hV : Dense (V : Set T) := dense_of_forall_ringKrullDim_le_one V hV1
  obtain ⟨W, d, hVV, hrec, hmax⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isGreatest_opens_difference_extension_of_dense k
      G t V hV v
  refine ⟨W, d, ?_, hrec⟩
  intro y
  by_contra hy
  set q : ↑(pullback t t) := (pullback.diagonal t).base y with hq_def
  have hTln : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have hPln : IsLocallyNoetherian (pullback t t) := LocallyOfFiniteType.isLocallyNoetherian
    (pullback.fst t t ≫ t)
  have hPn : ∀ p : ↑(pullback t t), IsDomain ((pullback t t).presheaf.stalk p) ∧
      IsIntegrallyClosed ((pullback t t).presheaf.stalk p) := fun p =>
    AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field
      (pullback.fst t t ≫ t) p
  obtain ⟨hP₀open, -⟩ :=
    AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk (X := pullback t t) (fun p =>
      (hPn p).1) q
  set P₀ : (pullback t t).Opens := ⟨irreducibleComponent q, hP₀open⟩ with hP₀_def
  have hqP₀ : q ∈ P₀ := mem_irreducibleComponent
  obtain ⟨hP₀int, hP₀ln, hP₀n⟩ :=
    B.isIntegral_and_isLocallyNoetherian_and_isIntegrallyClosed_of_isIrreducible
      hPn P₀ (isIrreducible_irreducibleComponent (x := q))
  have : IsIntegral (P₀ : Scheme.{u}) := hP₀int
  have : IsLocallyNoetherian (P₀ : Scheme.{u}) := hP₀ln
  obtain ⟨H, hHaff, hHe⟩ :=
    B.exists_isAffineOpen_forall_mem_of_isLocalRing
      (G.one (𝟙 (Spec (CommRingCat.of k)))).1
  have : IsAffine (H : Scheme.{u}) := hHaff
  obtain ⟨u, hu_dom_le_W, hu_diag⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.WeilExtField.C3b.exists_rationalMap_component_affine
      G t V hV1 v W d hVV hrec hmax y P₀ hqP₀ H hHe
  have hq_dom : (⟨q, hqP₀⟩ : ↥P₀) ∉ u.domain := by
    intro h
    have h' := hu_dom_le_W _ h
    rw [GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG.B.ι_base_apply_mk] at h'
    exact hy h'
  obtain ⟨z, hz_dom, hzq, hz_dim⟩ :=
    AlgebraicGeometry.Scheme.RationalMap.exists_specializes_ringKrullDim_le_one_of_not_mem_domain
      hP₀n u ⟨q, hqP₀⟩ hq_dom
  have hηq : P₀.ι.base z ⤳ q := by
    have h :=
      GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG.B.specializes_ι_of_specializes P₀ hzq
    rwa [GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG.B.ι_base_apply_mk] at h
  have hη_dim : ringKrullDim ((pullback t t).presheaf.stalk (P₀.ι.base z)) ≤ 1 := by
    exact (GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG.B.ringKrullDim_stalk_ι
      P₀ z).le.trans hz_dim
  obtain ⟨nA, hA, hCM, hRS⟩ := krull_transfer_inputs k t y
  obtain ⟨ξ, hξy, hξ_dim, hzξ⟩ :=
    exists_specializes_diagonal_of_ringKrullDim_le_one_of_quotient_add_height t y nA hA hCM hRS
      (P₀.ι.base z) hηq hη_dim
  have hξV : ξ ∈ V := hV1 ξ hξ_dim
  obtain ⟨hξP₀, hξ_dom⟩ := hu_diag ξ hξV hξy
  refine hz_dom ?_
  have hzξ' : z ⤳ (⟨(pullback.diagonal t).base ξ, hξP₀⟩ : ↥P₀) := by
    refine GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG.B.specializes_of_specializes_ι
      P₀ ?_
    rw [GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG.B.ι_base_apply_mk]
    exact hzξ
  exact hzξ'.mem_open u.domain.2 hξ_dom

end DIAG
end WeilExtField
end RelativeGroupLaw
end GoodReductionJacobian
end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
section
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open Topology
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
namespace RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
universe u
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
open GoodReductionJacobian

end RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
end Proofs
end Theorems
end AbelianSchemes
end Geometry
end AlgebraicCurves
end
namespace AlgebraicCurves
namespace Geometry
namespace AbelianSchemes
namespace Theorems
namespace Proofs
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
open RelativeGroupLaw_exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one in
open GoodReductionJacobian.RelativeGroupLaw.WeilExtField.DIAG in
theorem exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one
    (k : Type u) [Field k]
    {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f) [IsSeparated f]
    (t : T ⟶ Spec (CommRingCat.of k)) [Smooth t]
    (V : T.Opens) (hV : ∀ x : T, ringKrullDim (T.presheaf.stalk x) ≤ 1 → x ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) f) :
    ∃ (W : (pullback t t).Opens) (d : SchemeHomOver (W.ι ≫ pullback.fst t t ≫ t) f),
      (∀ x : T, (pullback.diagonal t).base x ∈ W) ∧
      (∀ (S : Scheme.{u}) (a : S ⟶ ↑W) (b c : S ⟶ ↑V)
        (hb : a ≫ W.ι ≫ pullback.fst t t = b ≫ V.ι) (hc : a ≫ W.ι ≫ pullback.snd t t = c ≫ V.ι),
        G.mul (a ≫ W.ι ≫ pullback.fst t t ≫ t)
            ⟨a ≫ d.1, by rw [Category.assoc, d.2]⟩
            ⟨c ≫ v.1,
              by rw [Category.assoc, v.2, ← Category.assoc, ← hc, Category.assoc, Category.assoc,
              ← pullback.condition]⟩ =
          ⟨b ≫ v.1,
            by rw [Category.assoc, v.2, ← Category.assoc, ← hb, Category.assoc, Category.assoc]⟩) :=
  diag_assembly k G t V hV v
end RelativeGroupLaw
end GoodReductionJacobian
end ProofImplementation

end Src_DotTwoNeronPort086
