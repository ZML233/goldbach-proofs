import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Connected.CardComponents
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M016
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M036
import Conjectures.Erdos.MerelMaximalWeil.M038
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M065
import Conjectures.Erdos.MerelMaximalWeil.M068
import Conjectures.Erdos.MerelMaximalWeil.M072

section Src_DotTwoNeronPort064

section

namespace NeronModelInfra

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TensorProduct

universe u

namespace DenseSliceLocus

section MaxGen

theorem exists_maximal_specializes {α : Type*} [TopologicalSpace α] [QuasiSober α] [T0Space α]
  (q : α) :
    ∃ θ : α, θ ⤳ q ∧ ∀ y : α, y ⤳ θ → y = θ := by
  obtain ⟨θ, hθ⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := q))
    isClosed_irreducibleComponent
  refine ⟨θ, hθ.specializes mem_irreducibleComponent, fun y hy => ?_⟩
  have hsub : irreducibleComponent q ⊆ closure {y} := by
    rw [← hθ.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hy.mem_closure) isClosed_closure
  have hy' : IsGenericPoint y (irreducibleComponent q) :=
    (eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible hsub)
  exact hy'.eq hθ

theorem exists_fibre_maximal {P Y : Scheme.{u}} (g : P ⟶ Y) (q : P) :
    ∃ θ : P, g.base θ = g.base q ∧ θ ⤳ q ∧ ∀ y : P, g.base y = g.base q → y ⤳ θ → y = θ := by
  let ε := g.fiberHomeo (g.base q)
  obtain ⟨θ, hθq, hθmax⟩ := exists_maximal_specializes (ε.symm ⟨q, rfl⟩)
  refine ⟨(g.fiberι _).base θ, ?_, ?_, ?_⟩
  · have h := (ε θ).2
    exact h
  · have h := hθq.map (g.fiberι _).continuous
    simpa only [ε, Scheme.Hom.fiberι_fiberHomeo_symm] using h
  · intro y hy hyθ
    have hy' : (g.fiberι _).base (ε.symm ⟨y, hy⟩) = y := g.fiberι_fiberHomeo_symm _ ⟨y, hy⟩
    have h : ε.symm ⟨y, hy⟩ ⤳ θ := by
      rw [← (g.fiberι _).isEmbedding.isInducing.specializes_iff, hy']
      exact hyθ
    rw [← hy', hθmax _ h]

end MaxGen

section Chart

variable {R : Type u} [CommRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (A A' : Type u) [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
variable (u : Spec (CommRingCat.of A) ⟶ X) (u' : Spec (CommRingCat.of A') ⟶ X)
variable [IsOpenImmersion u] [IsOpenImmersion u']
variable (hu : u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)))
variable (hu' : u' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A')))

def chart : Spec (CommRingCat.of (A ⊗[R] A')) ⟶ pullback f f :=
  (pullbackSpecIso R A A').inv ≫
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map (CommRingCat.ofHom
      (algebraMap R A')))
      f f u u' (𝟙 _) (by rw [Category.comp_id, hu]) (by rw [Category.comp_id, hu'])

include hu hu' in
theorem isOpenImmersion_chart : IsOpenImmersion (chart f A A' u u' hu hu') := by
  unfold chart
  have := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (f := Spec.map (CommRingCat.ofHom (algebraMap R A))) (g := Spec.map (CommRingCat.ofHom
      (algebraMap R A')))
    (f' := f) (g' := f) (i₁ := u) (i₂ := u') inferInstance inferInstance hu.symm hu'.symm
  infer_instance

omit [IsOpenImmersion u] [IsOpenImmersion u'] in
theorem chart_fst : chart f A A' u u' hu hu' ≫ pullback.fst f f =
    Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] A'))) ≫ u := by
  simp only [chart, Category.assoc, pullback.lift_fst]
  rw [pullbackSpecIso_inv_fst'_assoc]

omit [IsOpenImmersion u] [IsOpenImmersion u'] in
theorem chart_snd : chart f A A' u u' hu hu' ≫ pullback.snd f f =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B :=
      A')).toRingHom) ≫ u' := by
  simp only [chart, Category.assoc, pullback.lift_snd]
  rw [pullbackSpecIso_inv_snd_assoc]
  rfl

omit [IsOpenImmersion u] [IsOpenImmersion u'] in
theorem chart_fst_apply (𝔓 : ↑(Spec (CommRingCat.of (A ⊗[R] A')))) :
    (pullback.fst f f).base ((chart f A A' u u' hu hu').base 𝔓) = u.base ⟨𝔓.asIdeal.under A,
      𝔓.isPrime.comap (algebraMap A (A ⊗[R] A'))⟩ := by
  exact congrArg (fun q : Spec (CommRingCat.of (A ⊗[R] A')) ⟶ X => q 𝔓)
    (chart_fst f A A' u u' hu hu')

omit [IsOpenImmersion u] [IsOpenImmersion u'] in
theorem chart_snd_apply (𝔓 : ↑(Spec (CommRingCat.of (A ⊗[R] A')))) :
    (pullback.snd f f).base ((chart f A A' u u' hu hu').base 𝔓) =
      u'.base ⟨𝔓.asIdeal.comap (Algebra.TensorProduct.includeRight (R := R) (A := A) (B :=
        A')).toRingHom,
        𝔓.isPrime.comap _⟩ := by
  exact congrArg (fun q : Spec (CommRingCat.of (A ⊗[R] A')) ⟶ X => q 𝔓)
    (chart_snd f A A' u u' hu hu')

omit [IsOpenImmersion u] [IsOpenImmersion u'] in
theorem range_chart : Set.range (chart f A A' u u' hu hu').base =
    {q | (pullback.fst f f).base q ∈ Set.range u.base ∧ (pullback.snd f f).base q ∈ Set.range
      u'.base} := by
  have h := Scheme.Pullback.range_map (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (Spec.map (CommRingCat.ofHom (algebraMap R A'))) f f u u' (𝟙 _)
    (by rw [Category.comp_id, hu]) (by rw [Category.comp_id, hu'])
  unfold chart
  have : ∀ {P Q S : Scheme.{u}} (α : P ⟶ Q) (β : Q ⟶ S),
      Set.range (α ≫ β).base = β.base '' Set.range α.base := by
    intro P Q S α β; rw [← Set.range_comp]; rfl
  rw [this, (show Function.Surjective (pullbackSpecIso R A A').inv.base from
      (Scheme.homeoOfIso (pullbackSpecIso R A A').symm).surjective).range_eq, Set.image_univ, h]
  ext q
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]

include hu in
omit [IsOpenImmersion u] [IsOpenImmersion u'] in
theorem f_u_apply (p : ↑(Spec (CommRingCat.of A))) :
    f.base (u.base p) = ⟨p.asIdeal.under R, p.isPrime.comap _⟩ := by
  exact congrArg (fun q : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) => q p) hu

include hu' in
omit [IsOpenImmersion u] [IsOpenImmersion u'] in
theorem f_u'_apply (p : ↑(Spec (CommRingCat.of A'))) :
    f.base (u'.base p) = ⟨p.asIdeal.under R, p.isPrime.comap _⟩ := by
  exact congrArg (fun q : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of R) => q p) hu'

theorem chart_specializes_iff (𝔓 𝔔 : ↑(Spec (CommRingCat.of (A ⊗[R] A')))) :
    (chart f A A' u u' hu hu').base 𝔓 ⤳ (chart f A A' u u' hu hu').base 𝔔 ↔ 𝔓.asIdeal ≤
      𝔔.asIdeal := by
  have : IsOpenImmersion (chart f A A' u u' hu hu') :=
    isOpenImmersion_chart f A A' u u' hu hu'
  rw [(chart f A A' u u' hu hu').isOpenEmbedding.isInducing.specializes_iff]
  exact (PrimeSpectrum.le_iff_specializes 𝔓 𝔔).symm

theorem mem_range_chart_of_specializes {y : ↑(pullback f f)} {𝔓 : ↑(Spec (CommRingCat.of (A ⊗[R]
  A')))}
    (h : y ⤳ (chart f A A' u u' hu hu').base 𝔓) : y ∈ Set.range (chart f A A' u u' hu hu').base
      := by
  have : IsOpenImmersion (chart f A A' u u' hu hu') :=
    isOpenImmersion_chart f A A' u u' hu hu'
  exact h.mem_open (chart f A A' u u' hu hu').isOpenEmbedding.isOpen_range ⟨𝔓, rfl⟩

theorem fibreMax_iff (𝔓 : ↑(Spec (CommRingCat.of (A ⊗[R] A')))) :
    (∀ y : ↑(pullback f f), (pullback.fst f f).base y = (pullback.fst f f).base ((chart f A A' u
      u' hu hu').base 𝔓) →
      y ⤳ (chart f A A' u u' hu hu').base 𝔓 → y = (chart f A A' u u' hu hu').base 𝔓) ↔
    𝔓.asIdeal ∈ ((𝔓.asIdeal.under A).map (algebraMap A (A ⊗[R] A'))).minimalPrimes := by
  have : IsOpenImmersion (chart f A A' u u' hu hu') :=
    isOpenImmersion_chart f A A' u u' hu hu'
  constructor
  · intro hmax
    refine ⟨⟨𝔓.2, Ideal.map_le_iff_le_comap.mpr le_rfl⟩, ?_⟩
    rintro Q ⟨hQ, hIQ⟩ hQ𝔓
    let 𝔔 : ↑(Spec (CommRingCat.of (A ⊗[R] A'))) := ⟨Q, hQ⟩
    have hspec : (chart f A A' u u' hu hu').base 𝔔 ⤳ (chart f A A' u u' hu hu').base 𝔓 :=
      (chart_specializes_iff f A A' u u' hu hu' 𝔔 𝔓).mpr hQ𝔓
    have hunder : Q.under A = 𝔓.asIdeal.under A :=
      le_antisymm (Ideal.comap_mono hQ𝔓) (Ideal.map_le_iff_le_comap.mp hIQ)
    have hfst : (pullback.fst f f).base ((chart f A A' u u' hu hu').base 𝔔) =
        (pullback.fst f f).base ((chart f A A' u u' hu hu').base 𝔓) := by
      rw [chart_fst_apply, chart_fst_apply]
      exact congrArg u.base (PrimeSpectrum.ext hunder)
    have h := hmax _ hfst hspec
    have h' : 𝔔 = 𝔓 := (chart f A A' u u' hu hu').isOpenEmbedding.injective h
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal h').symm
  · rintro ⟨-, hmin⟩ y hy hyθ
    obtain ⟨𝔔, rfl⟩ := mem_range_chart_of_specializes f A A' u u' hu hu' hyθ
    have hle : 𝔔.asIdeal ≤ 𝔓.asIdeal := (chart_specializes_iff f A A' u u' hu hu' 𝔔 𝔓).mp hyθ
    rw [chart_fst_apply, chart_fst_apply] at hy
    have hunder : 𝔔.asIdeal.under A = 𝔓.asIdeal.under A :=
      congrArg PrimeSpectrum.asIdeal (u.isOpenEmbedding.injective hy)
    have hI : (𝔓.asIdeal.under A).map (algebraMap A (A ⊗[R] A')) ≤ 𝔔.asIdeal :=
      Ideal.map_le_iff_le_comap.mpr (le_of_eq hunder.symm)
    have hge := hmin ⟨𝔔.2, hI⟩ hle
    congr 1
    exact PrimeSpectrum.ext (le_antisymm hle hge)

variable [IsLocalRing R]

include hu' in
theorem mem_minimalPrimes_of_spMax (p : ↑(Spec (CommRingCat.of A')))
    (hp : f.base (u'.base p) = IsLocalRing.closedPoint R)
    (hmax : ∀ y : X, y ⤳ u'.base p → f.base y = IsLocalRing.closedPoint R → y = u'.base p) :
    p.asIdeal ∈ ((IsLocalRing.maximalIdeal R).map (algebraMap R A')).minimalPrimes := by
  have hpR : p.asIdeal.under R = IsLocalRing.maximalIdeal R := by
    rw [f_u'_apply f A' u' hu'] at hp
    exact congrArg PrimeSpectrum.asIdeal hp
  refine ⟨⟨p.2, Ideal.map_le_iff_le_comap.mpr (le_of_eq hpR.symm)⟩, ?_⟩
  rintro Q ⟨hQ, hIQ⟩ hQp
  let 𝔔 : ↑(Spec (CommRingCat.of A')) := ⟨Q, hQ⟩
  have hspec : u'.base 𝔔 ⤳ u'.base p :=
    (((PrimeSpectrum.le_iff_specializes 𝔔 p).mp hQp).map u'.continuous)
  have hQR : Q.under R = IsLocalRing.maximalIdeal R := by
    refine ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      ?_).symm
    exact Ideal.map_le_iff_le_comap.mp hIQ
  have hfy : f.base (u'.base 𝔔) = IsLocalRing.closedPoint R := by
    rw [f_u'_apply f A' u' hu']
    exact PrimeSpectrum.ext hQR
  have h := hmax _ hspec hfy
  have h' : 𝔔 = p := u'.isOpenEmbedding.injective h
  exact le_of_eq (congrArg PrimeSpectrum.asIdeal h').symm

omit [IsLocalRing R] in
theorem trdeg_congr_ideal {I J : Ideal A'} [I.IsPrime] [J.IsPrime] (h : I = J) :
    Algebra.trdeg (R ⧸ I.under R) (A' ⧸ I) = Algebra.trdeg (R ⧸ J.under R) (A' ⧸ J) := by
  subst h; rfl

theorem chart_lemma [Algebra.FiniteType R A] [Algebra.FiniteType R A']
    (c : ↑(pullback f f)) (hc : c ∈ Set.range (chart f A A' u u' hu hu').base)
    (hcs : f.base ((pullback.fst f f).base c) = IsLocalRing.closedPoint R) :
    ∃ T : X.Opens, (pullback.fst f f).base c ∈ T ∧
      ∀ θ : ↑(pullback f f), θ ∈ Set.range (chart f A A' u u' hu hu').base → c ⤳ θ →
        (pullback.fst f f).base θ ∈ T →
        (∀ y : ↑(pullback f f), (pullback.fst f f).base y = (pullback.fst f f).base θ → y ⤳ θ →
          y = θ) →
        f.base ((pullback.snd f f).base θ) = IsLocalRing.closedPoint R →
        (∀ y : X, y ⤳ (pullback.snd f f).base θ → f.base y = IsLocalRing.closedPoint R →
          y = (pullback.snd f f).base θ) →
        ∀ y : ↑(pullback f f), (pullback.fst f f).base y = (pullback.fst f f).base c → y ⤳ c → y
          = c := by
  classical
  have : IsOpenImmersion (chart f A A' u u' hu hu') :=
    isOpenImmersion_chart f A A' u u' hu hu'
  obtain ⟨𝔓c, rfl⟩ := hc
  have : 𝔓c.asIdeal.IsPrime := 𝔓c.isPrime
  set χ := chart f A A' u u' hu hu' with hχ
  set B := A ⊗[R] A' with hB
  let inR : A' →+* B := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := A')).toRingHom
  obtain ⟨s, hs, hbound⟩ :=
    Algebra.FiniteType.exists_notMem_under_forall_trdeg_quotient_le (A := A) (B := B) 𝔓c.asIdeal
  let T : X.Opens := u ''ᵁ (PrimeSpectrum.basicOpen s)
  refine ⟨T, ?_, ?_⟩
  · rw [chart_fst_apply]
    exact ⟨⟨𝔓c.asIdeal.under A, inferInstance⟩, hs, rfl⟩
  intro θ hθ hcθ hθT hθmax hζs hζmax
  obtain ⟨𝔓θ, rfl⟩ := hθ
  have : 𝔓θ.asIdeal.IsPrime := 𝔓θ.isPrime
  have hle : 𝔓c.asIdeal ≤ 𝔓θ.asIdeal := (chart_specializes_iff f A A' u u' hu hu' _ _).mp hcθ
  have hsθ : s ∉ 𝔓θ.asIdeal.under A := by
    rw [chart_fst_apply] at hθT
    obtain ⟨p, hp, hpeq⟩ := hθT
    have : p = ⟨𝔓θ.asIdeal.under A, inferInstance⟩ := u.isOpenEmbedding.injective hpeq
    subst this
    exact hp
  have hθR : 𝔓θ.asIdeal.under R = IsLocalRing.maximalIdeal R := by
    have h1 : f.base ((pullback.fst f f).base (χ.base 𝔓θ)) = IsLocalRing.closedPoint R := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]; exact hζs
    let q : PrimeSpectrum (A ⊗[R] A') := 𝔓θ
    let p : Spec (CommRingCat.of A) := ⟨q.asIdeal.under A, q.isPrime.comap _⟩
    have hp : f (u p) = IsLocalRing.closedPoint R :=
      (congrArg f (chart_fst_apply f A A' u u' hu hu' 𝔓θ)).symm.trans h1
    have h2 : (q.asIdeal.under A).under R = IsLocalRing.maximalIdeal R :=
      congrArg (fun z : Spec (CommRingCat.of R) => z.asIdeal)
        ((f_u_apply f A u hu p).symm.trans hp)
    rw [Ideal.under_under] at h2
    exact h2
  have hcR : 𝔓c.asIdeal.under R = IsLocalRing.maximalIdeal R := by
    let q : PrimeSpectrum (A ⊗[R] A') := 𝔓c
    let p : Spec (CommRingCat.of A) := ⟨q.asIdeal.under A, q.isPrime.comap _⟩
    have hp : f (u p) = IsLocalRing.closedPoint R :=
      (congrArg f (chart_fst_apply f A A' u u' hu hu' 𝔓c)).symm.trans hcs
    have h2 : (q.asIdeal.under A).under R = IsLocalRing.maximalIdeal R :=
      congrArg (fun z : Spec (CommRingCat.of R) => z.asIdeal)
        ((f_u_apply f A u hu p).symm.trans hp)
    rw [Ideal.under_under] at h2
    exact h2
  set 𝔭'θ : Ideal A' := 𝔓θ.asIdeal.comap inR with h𝔭'θ
  set 𝔭'c : Ideal A' := 𝔓c.asIdeal.comap inR with h𝔭'c
  have hζ : (pullback.snd f f).base (χ.base 𝔓θ) = u'.base ⟨𝔭'θ, inferInstance⟩ :=
    chart_snd_apply f A A' u u' hu hu' _
  have hmin' : 𝔭'θ ∈ ((IsLocalRing.maximalIdeal R).map (algebraMap R A')).minimalPrimes := by
    apply mem_minimalPrimes_of_spMax f A' u' hu' ⟨𝔭'θ, inferInstance⟩
    · rw [← hζ]; exact hζs
    · rw [← hζ]; exact hζmax
  have h𝔭'cR : 𝔭'c.under R = IsLocalRing.maximalIdeal R := by
    rw [h𝔭'c, Ideal.under, Ideal.comap_comap]
    have : inR.comp (algebraMap R A') = algebraMap R B := by
      ext r
      change (1 : A) ⊗ₜ[R] (algebraMap R A' r) = algebraMap R B r
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    rw [this]; exact hcR
  have heq' : 𝔭'c = 𝔭'θ := by
    have hle' : 𝔭'c ≤ 𝔭'θ := Ideal.comap_mono hle
    refine le_antisymm hle' (hmin'.2 ⟨inferInstance, ?_⟩ hle')
    exact Ideal.map_le_iff_le_comap.mpr (le_of_eq h𝔭'cR.symm)
  have hθunderR : (𝔓θ.asIdeal.under R).map (algebraMap R A') = (IsLocalRing.maximalIdeal R).map
    (algebraMap R A') := by
    rw [hθR]
  have hcunderR : (𝔓c.asIdeal.under R).map (algebraMap R A') = (IsLocalRing.maximalIdeal R).map
    (algebraMap R A') := by
    rw [hcR]
  have Aθ := Algebra.TensorProduct.trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes
    (R := R) (A := A) (A' := A') 𝔓θ.asIdeal (by rw [hθunderR]; exact hmin')
  have Ac := Algebra.TensorProduct.trdeg_quotient_le_and_mem_minimalPrimes_iff_of_mem_minimalPrimes
    (R := R) (A := A) (A' := A') 𝔓c.asIdeal
    (by rw [hcunderR]; change 𝔭'c ∈ _; rw [heq']; exact hmin')
  have hθmin : 𝔓θ.asIdeal ∈ ((𝔓θ.asIdeal.under A).map (algebraMap A B)).minimalPrimes :=
    (fibreMax_iff f A A' u u' hu hu' 𝔓θ).mp hθmax
  have e1 : Algebra.trdeg (A ⧸ 𝔓θ.asIdeal.under A) (B ⧸ 𝔓θ.asIdeal) =
      Algebra.trdeg (R ⧸ 𝔭'θ.under R) (A' ⧸ 𝔭'θ) := Aθ.2.mp hθmin
  have e2 : Algebra.trdeg (A ⧸ 𝔓c.asIdeal.under A) (B ⧸ 𝔓c.asIdeal) ≤
      Algebra.trdeg (R ⧸ 𝔭'c.under R) (A' ⧸ 𝔭'c) := Ac.1
  have e3 : Algebra.trdeg (A ⧸ 𝔓θ.asIdeal.under A) (B ⧸ 𝔓θ.asIdeal) ≤
      Algebra.trdeg (A ⧸ 𝔓c.asIdeal.under A) (B ⧸ 𝔓c.asIdeal) := hbound 𝔓θ.asIdeal hle hsθ
  have e4 : Algebra.trdeg (R ⧸ 𝔭'c.under R) (A' ⧸ 𝔭'c) = Algebra.trdeg (R ⧸ 𝔭'θ.under R) (A' ⧸
    𝔭'θ) :=
    trdeg_congr_ideal (R := R) A' heq'
  have hceq : Algebra.trdeg (A ⧸ 𝔓c.asIdeal.under A) (B ⧸ 𝔓c.asIdeal) =
      Algebra.trdeg (R ⧸ 𝔭'c.under R) (A' ⧸ 𝔭'c) := by
    apply le_antisymm e2
    rw [e4, ← e1]
    exact e3
  have hcmin : 𝔓c.asIdeal ∈ ((𝔓c.asIdeal.under A).map (algebraMap A B)).minimalPrimes :=
    Ac.2.mpr hceq
  exact (fibreMax_iff f A A' u u' hu hu' 𝔓c).mpr hcmin

end Chart

section Main

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

def SpMax {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R)) (x : P) : Prop :=
  p.base x = IsLocalRing.closedPoint R ∧ ∀ y : P, y ⤳ x → p.base y = IsLocalRing.closedPoint R →
    y = x

theorem main {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
  [QuasiCompact f]
    (Z : (pullback f f).Opens)
    (hZ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R
        → y = p) →
      p ∈ Z)
    (ξ : X) (_hξ : f.base ξ = IsLocalRing.closedPoint R)
    (hξmax : ∀ y : X, y ⤳ ξ → f.base y = IsLocalRing.closedPoint R → y = ξ) :
    ∃ N : X.Opens, ξ ∈ N ∧ ∀ a : X, a ∈ N → f.base a = IsLocalRing.closedPoint R →
      Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = a} → ↑(pullback
        f f)) ⁻¹'
        (Z : Set ↑(pullback f f))) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian (pullback f f) := LocallyOfFiniteType.isLocallyNoetherian
    (pullback.fst f f ≫ f)
  have : CompactSpace ↑(pullback f f) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst
    f f ≫ f)
  have : IsNoetherian (pullback f f) := {}
  set g := pullback.fst f f with hg
  set g' := pullback.snd f f with hg'
  have hpf : ∀ q : ↑(pullback f f), (g ≫ f).base q = f.base (g.base q) := fun q =>
    Scheme.Hom.comp_apply _ _ q
  have hcond : ∀ q : ↑(pullback f f), f.base (g.base q) = f.base (g'.base q) :=
    fun q => by rw [← Scheme.Hom.comp_apply, hg, pullback.condition, Scheme.Hom.comp_apply]
  obtain ⟨t, ht⟩ : ∃ t : Finset X.affineOpens, (Set.univ : Set X) ⊆ ⋃ V ∈ t, ((V : X.Opens) :
    Set X) := by
    refine isCompact_univ.elim_finite_subcover (fun V : X.affineOpens => ((V : X.Opens) : Set X))
      (fun V => (V : X.Opens).2) fun x _ => ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  have hcov : ∀ x : X, ∃ V ∈ t, x ∈ (V : X.Opens) := by
    intro x
    have hx := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨V, hV, hxV⟩ := hx
    exact ⟨V, hV, hxV⟩
  let hAff (V : X.affineOpens) : IsAffineOpen (V : X.Opens) := V.2
  have openFiniteType {A B C : Scheme.{u}} (i : A ⟶ B) (j : B ⟶ C)
      [IsOpenImmersion i] [LocallyOfFiniteType j] : LocallyOfFiniteType (i ≫ j) := inferInstance
  let φ : ∀ V : X.affineOpens, CommRingCat.of R ⟶ Γ(X, V) := fun V => Spec.preimage
    ((hAff V).fromSpec ≫ f)
  have HVW : ∀ V W : X.affineOpens, ∀ c : ↑(pullback f f), g.base c ∈ (V : X.Opens) → g'.base c
    ∈ (W : X.Opens) →
      f.base (g.base c) = IsLocalRing.closedPoint R →
      ∃ T : X.Opens, g.base c ∈ T ∧ ∀ θ : ↑(pullback f f), g.base θ ∈ (V : X.Opens) → g'.base θ
        ∈ (W : X.Opens) →
        c ⤳ θ → g.base θ ∈ T →
        (∀ y : ↑(pullback f f), g.base y = g.base θ → y ⤳ θ → y = θ) →
        f.base (g'.base θ) = IsLocalRing.closedPoint R →
        (∀ y : X, y ⤳ g'.base θ → f.base y = IsLocalRing.closedPoint R → y = g'.base θ) →
        ∀ y : ↑(pullback f f), g.base y = g.base c → y ⤳ c → y = c := by
    intro V W c hcV hcW hcs
    have : IsOpenImmersion (hAff V).fromSpec := (hAff V).isOpenImmersion_fromSpec
    have : IsOpenImmersion (hAff W).fromSpec := (hAff W).isOpenImmersion_fromSpec
    have : LocallyOfFiniteType ((hAff V).fromSpec ≫ f) := openFiniteType _ f
    have : LocallyOfFiniteType ((hAff W).fromSpec ≫ f) := openFiniteType _ f
    let algV : Algebra R Γ(X, V) := (φ V).hom.toAlgebra
    let algW : Algebra R Γ(X, W) := (φ W).hom.toAlgebra
    have huV : (hAff V).fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, V))) := by
      rw [show CommRingCat.ofHom (algebraMap R Γ(X, V)) = φ V from rfl, Spec.map_preimage]
    have huW : (hAff W).fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) := by
      rw [show CommRingCat.ofHom (algebraMap R Γ(X, W)) = φ W from rfl, Spec.map_preimage]
    have : Algebra.FiniteType R Γ(X, V) := by
      have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, V)))) := by
        rw [← huV]; infer_instance
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h
      exact RingHom.finiteType_algebraMap.mp h
    have : Algebra.FiniteType R Γ(X, W) := by
      have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W)))) := by
        rw [← huW]; infer_instance
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h
      exact RingHom.finiteType_algebraMap.mp h
    have hrange : ∀ q : ↑(pullback f f), g.base q ∈ (V : X.Opens) → g'.base q ∈ (W : X.Opens) →
        q ∈ Set.range
          (chart f Γ(X, V) Γ(X, W) (hAff V).fromSpec (hAff W).fromSpec huV huW).base := by
      intro q h1 h2
      rw [range_chart]
      exact ⟨by rw [IsAffineOpen.range_fromSpec]; exact h1,
        by rw [IsAffineOpen.range_fromSpec]; exact h2⟩
    obtain ⟨T, hcT, hT⟩ :=
      chart_lemma f Γ(X, V) Γ(X, W) (hAff V).fromSpec (hAff W).fromSpec huV huW c
      (hrange c hcV hcW) hcs
    exact ⟨T, hcT, fun θ hθV hθW => hT θ (hrange θ hθV hθW)⟩
  choose Tof hTof₁ hTof₂ using HVW
  let C : Set ↑(pullback f f) := {q | (g ≫ f).base q = IsLocalRing.closedPoint R} \ (Z : Set
    ↑(pullback f f))
  have hCclosed : IsClosed C :=
    ((IsLocalRing.isClosed_singleton_closedPoint R).preimage (g ≫ f).continuous).sdiff Z.2
  have : TopologicalSpace.NoetherianSpace ↥C := TopologicalSpace.NoetherianSpace.set C
  let comps : Set (Set ↥C) := irreducibleComponents ↥C
  have hcomps : comps.Finite := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hgen : ∀ K ∈ comps, ∃ c : ↑(pullback f f), c ∈ C ∧ IsGenericPoint c (closure (Subtype.val
    '' K)) := by
    intro K hK
    have hirr : IsIrreducible (Subtype.val '' K) := hK.1.image _
      continuous_subtype_val.continuousOn
    obtain ⟨c, hc⟩ := QuasiSober.sober hirr.closure isClosed_closure
    refine ⟨c, ?_, hc⟩
    have : closure (Subtype.val '' K) ⊆ C :=
      closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2) hCclosed
    exact this hc.mem
  choose cgen hcgenC hcgen using hgen
  have hcgen_spec : ∀ θ ∈ C, ∃ (K : Set ↥C) (hK : K ∈ comps), cgen K hK ⤳ θ := by
    intro θ hθ
    refine ⟨irreducibleComponent (⟨θ, hθ⟩ : ↥C), irreducibleComponent_mem_irreducibleComponents
      _, ?_⟩
    exact (hcgen _ _).specializes (subset_closure ⟨⟨θ, hθ⟩, mem_irreducibleComponent, rfl⟩)
  let Bad : ∀ (K : Set ↥C), K ∈ comps → Set X := fun K hK =>
    if g.base (cgen K hK) = ξ then
      ⋃ V ∈ t, ⋃ W ∈ t, if h : g.base (cgen K hK) ∈ (V : X.Opens) ∧ g'.base (cgen K hK) ∈ (W :
        X.Opens) then
        ((Tof V W (cgen K hK) h.1 h.2
          (by rw [← hpf]; exact (hcgenC K hK).1) : X.Opens) : Set X)ᶜ else ∅
    else closure {g.base (cgen K hK)}
  have hBadclosed : ∀ K hK, IsClosed (Bad K hK) := by
    intro K hK
    simp only [Bad]
    split_ifs with h
    · refine Set.Finite.isClosed_biUnion t.finite_toSet fun V _ => ?_
      refine Set.Finite.isClosed_biUnion t.finite_toSet fun W _ => ?_
      split_ifs
      · exact (TopologicalSpace.Opens.isOpen _).isClosed_compl
      · exact isClosed_empty
    · exact isClosed_closure
  have hξBad : ∀ K hK, ξ ∉ Bad K hK := by
    intro K hK hξK
    simp only [Bad] at hξK
    split_ifs at hξK with h
    · simp only [Set.mem_iUnion] at hξK
      obtain ⟨V, hV, W, hW, hξVW⟩ := hξK
      split_ifs at hξVW with h'
      · apply hξVW
        rw [← h]
        exact hTof₁ V W (cgen K hK) h'.1 h'.2 _
      · exact hξVW
    · have hspec : g.base (cgen K hK) ⤳ ξ := by
        rw [specializes_iff_mem_closure]; exact hξK
      exact h (hξmax _ hspec (by rw [← hpf]; exact (hcgenC K hK).1))
  let Nset : Set X := (⋃ K ∈ comps, if hK : K ∈ comps then Bad K hK else ∅)ᶜ
  have hNopen : IsOpen Nset := by
    refine (Set.Finite.isClosed_biUnion hcomps fun K hK => ?_).isOpen_compl
    rw [dite_eq_left hK]; exact hBadclosed K hK
  have hξN : ξ ∈ Nset := by
    simp only [Nset, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro K hK
    rw [dite_eq_left hK]; exact hξBad K hK
  have hNBad : ∀ a ∈ Nset, ∀ K hK, a ∉ Bad K hK := by
    intro a ha K hK haK
    apply ha
    simp only [Set.mem_iUnion]
    exact ⟨K, hK, by rw [dite_eq_left hK]; exact haK⟩
  refine ⟨⟨Nset, hNopen⟩, hξN, ?_⟩
  intro a ha has
  change a ∈ Nset at ha
  suffices key : ∀ θ : ↑(pullback f f), g.base θ = a →
      (∀ y : ↑(pullback f f), g.base y = a → y ⤳ θ → y = θ) → θ ∈ Z by
    have key' : Dense ((Subtype.val : ↥({q : ↑(pullback f f) | g.base q = a} : Set ↑(pullback f
      f)) →
        ↑(pullback f f)) ⁻¹' (Z : Set ↑(pullback f f))) := by
      rw [Subtype.dense_iff]
      rintro q (hq : g.base q = a)
      obtain ⟨θ, hθa, hθq, hθmax⟩ := exists_fibre_maximal g q
      rw [hq] at hθa hθmax
      have hθZ := key θ hθa hθmax
      have : q ∈ closure {θ} := hθq.mem_closure
      refine closure_mono ?_ this
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨⟨θ, hθa⟩, hθZ, rfl⟩
    exact key'
  intro θ hθa hθmax
  by_contra hθZ
  have hθs : (g ≫ f).base θ = IsLocalRing.closedPoint R := by rw [hpf, hθa]; exact has
  have hθC : θ ∈ C := ⟨hθs, hθZ⟩
  obtain ⟨K, hK, hcθ⟩ := hcgen_spec θ hθC
  set c := cgen K hK with hc
  have hζs : f.base (g'.base θ) = IsLocalRing.closedPoint R := by rw [← hcond, hθa]; exact has
  have hζmax : ∀ y : X, y ⤳ g'.base θ → f.base y = IsLocalRing.closedPoint R → y = g'.base θ := by
    intro y hy hys
    obtain ⟨θ', hθ'θ, hθ'a, hθ'y⟩ :=
      NeronModelInfra.exists_specializes_fst_eq_snd_eq_of_specializes_snd f θ
        (by rw [← hg, hθa]; exact has) y hy hys
    rw [← hθ'y, hθmax θ' (hθ'a.trans hθa) hθ'θ]
  obtain ⟨V, hV, hθV⟩ := hcov (g.base θ)
  obtain ⟨W, hW, hθW⟩ := hcov (g'.base θ)
  have hcV : g.base c ∈ (V : X.Opens) := (hcθ.map g.continuous).mem_open (V : X.Opens).2 hθV
  have hcW : g'.base c ∈ (W : X.Opens) := (hcθ.map g'.continuous).mem_open (W : X.Opens).2 hθW
  have hcs : f.base (g.base c) = IsLocalRing.closedPoint R := by rw [← hpf]; exact (hcgenC K hK).1
  have haBad : a ∉ Bad K hK := hNBad a ha K hK
  by_cases hcξ : g.base c = ξ
  · have haT : g.base θ ∈ Tof V W c hcV hcW hcs := by
      by_contra hnot
      apply haBad
      simp only [Bad, ← hc, ite_eq_left hcξ, Set.mem_iUnion]
      refine ⟨V, hV, W, hW, ?_⟩
      rw [dite_eq_left ⟨hcV, hcW⟩]
      rw [← hθa]; exact hnot
    have hcmax := hTof₂ V W c hcV hcW hcs θ hθV hθW hcθ haT
      (by rw [hθa]; exact hθmax) hζs hζmax
    have hcZ : c ∈ Z := by
      refine hZ c (hcgenC K hK).1 fun y hy hys => hcmax y ?_ hy
      have h1 : g.base y ⤳ g.base c := hy.map g.continuous
      rw [hcξ] at h1 ⊢
      exact hξmax _ h1 (by rw [← hpf]; exact hys)
    exact (hcgenC K hK).2 hcZ
  · apply haBad
    simp only [Bad, ← hc, ite_eq_right hcξ]
    rw [← hθa]
    exact (hcθ.map g.continuous).mem_closure

end Main

end DenseSliceLocus

theorem exists_mem_opens_forall_dense_preimage_fst_of_forall_maximal_mem
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f]
    (Z : (pullback f f).Opens)
    (hZ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R
        → y = p) →
      p ∈ Z)
    (ξ : X) (hξ : f.base ξ = IsLocalRing.closedPoint R)
    (hξmax : ∀ y : X, y ⤳ ξ → f.base y = IsLocalRing.closedPoint R → y = ξ) :
    ∃ N : X.Opens, ξ ∈ N ∧ ∀ a : X, a ∈ N → f.base a = IsLocalRing.closedPoint R →
      Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = a} → ↑(pullback
        f f)) ⁻¹'
        (Z : Set ↑(pullback f f))) :=
  DenseSliceLocus.main f Z hZ ξ hξ hξmax

end
end NeronModelInfra
end

end Src_DotTwoNeronPort064

section Src_DotTwoNeronPort118

section

namespace AbelianVarieties.NOSProofs.QuotientTranslationNeighborhoods

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open Topology

universe u

namespace TranslationNeighborhoods

open GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R]
  {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB : RelativeGroupLaw R g)

open AbelianVarieties.NOSProofs.TranslationSpecialization.Specialization
  (rightMul comp_rightMul)

noncomputable def leftMul {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (γ : SchemeHomOver t₀ g) : pullback g t₀ ⟶ B :=
  (LB.mul (pullback.snd g t₀ ≫ t₀) (schemeHomOverComp (pullback.snd g t₀) rfl γ)
      ⟨pullback.fst g t₀, pullback.condition⟩).1

theorem leftMul_comp_base {T₀ : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (γ : SchemeHomOver t₀ g) : leftMul LB t₀ γ ≫ g = pullback.snd g t₀ ≫ t₀ :=
  (LB.mul _ _ _).2

theorem comp_leftMul {T₀ T : Scheme.{u}} (t₀ : T₀ ⟶ Spec (CommRingCat.of R))
    (γ : SchemeHomOver t₀ g) (ψ : T ⟶ pullback g t₀) (t' : T ⟶ Spec (CommRingCat.of R))
    (hψ : ψ ≫ (pullback.snd g t₀ ≫ t₀) = t') :
    ψ ≫ leftMul LB t₀ γ =
      (LB.mul t' ⟨ψ ≫ pullback.snd g t₀ ≫ γ.1, by rw [Category.assoc, Category.assoc, γ.2, ←
        Category.assoc, ← hψ, Category.assoc]⟩
        ⟨ψ ≫ pullback.fst g t₀, by rw [Category.assoc, pullback.condition, ← Category.assoc, ← hψ,
          Category.assoc]⟩).1 := by
  have h := LB.mul_natural (pullback.snd g t₀ ≫ t₀) t' ψ hψ
    (schemeHomOverComp (pullback.snd g t₀) rfl γ) ⟨pullback.fst g t₀, pullback.condition⟩
  have h1 := congrArg Subtype.val h
  simp only [GoodReductionJacobian.schemeHomOverComp_coe] at h1
  unfold leftMul
  rw [h1]
  congr 2

section Main

variable [IsDomain R] [IsDiscreteValuationRing R] [Smooth g] [IsSeparated g] [QuasiCompact g]

noncomputable def badSet (U : B.Opens) (s₀ : B) : Set B :=
  (pullback.fst g (B.fromSpecResidueField s₀ ≫ g)).base ''
    ((rightMul LB (B.fromSpecResidueField s₀ ≫ g) ⟨B.fromSpecResidueField s₀, rfl⟩).base ⁻¹' ((U :
      Set B)ᶜ))

theorem not_mem_closure_badSet (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (s₀ : B) (hs₀ : ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀)
    (η : B) (hηk : g.base η = IsLocalRing.closedPoint R)
    (hηmax : ∀ y : B, y ⤳ η → g.base y = IsLocalRing.closedPoint R → y = η) :
    η ∉ closure (badSet LB U s₀) :=
  not_mem_closure_image_fst_preimage_mul_compl_of_forall_specializes
    LB U hU s₀ hs₀ η hηk hηmax

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth g] [IsSeparated g] [QuasiCompact g] in
theorem specializes_fiberι_iff (y : ↑(Spec (CommRingCat.of R))) (a b : ↑(g.fiber y)) :
    (g.fiberι y).base a ⤳ (g.fiberι y).base b ↔ a ⤳ b :=
  (g.fiberι y).isEmbedding.isInducing.specializes_iff

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth g] [IsSeparated g] [QuasiCompact g] in
theorem mem_range_fiberι_of_eq (y : ↑(Spec (CommRingCat.of R))) (b : B) (hb : g.base b = y) :
    ∃ b' : ↑(g.fiber y), (g.fiberι y).base b' = b := by
  have : b ∈ Set.range (g.fiberι y) := by rw [Scheme.Hom.range_fiberι]; exact hb
  exact this

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth g] [IsSeparated g] [QuasiCompact g] in
theorem base_fiberι (y : ↑(Spec (CommRingCat.of R))) (a : ↑(g.fiber y)) : g.base ((g.fiberι y).base
  a) = y := by
  have : (g.fiberι y).base a ∈ g ⁻¹' {y} := by rw [← Scheme.Hom.range_fiberι]; exact ⟨a, rfl⟩
  exact this

omit [IsDomain R] [IsDiscreteValuationRing R] [IsSeparated g] [QuasiCompact g] in
theorem exists_specializes_closedInFibre (s : B) :
    ∃ s₀ : B, s ⤳ s₀ ∧ ∀ y : B, s₀ ⤳ y → g.base y = g.base s₀ → y = s₀ := by
  let F := g.fiber (g.base s)
  have : LocallyOfFiniteType (g.fiberToSpecResidueField (g s)) :=
    MorphismProperty.of_isPullback
      (P := (@LocallyOfFiniteType : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback g
        ((Spec (CommRingCat.of R)).fromSpecResidueField (g s))) inferInstance
  have : JacobsonSpace F :=
    LocallyOfFiniteType.jacobsonSpace (g.fiberToSpecResidueField (g.base s))
  let s' : ↑F := g.asFiber s
  have hs' : (g.fiberι _).base s' = s := g.fiberι_asFiber s
  obtain ⟨c, hc, hcc⟩ := nonempty_inter_closedPoints (X := ↑F) (Z := closure {s'})
    ⟨s', subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  refine ⟨(g.fiberι _).base c, ?_, ?_⟩
  · have h := (specializes_fiberι_iff (g := g) _ s' c).mpr (specializes_iff_mem_closure.mpr hc)
    rwa [hs'] at h
  · intro y hy hgy
    rw [base_fiberι] at hgy
    obtain ⟨y', rfl⟩ := mem_range_fiberι_of_eq (g := g) _ y hgy
    replace hy : c ⤳ y' := (specializes_fiberι_iff (g := g) (g s) c y').mp hy
    have hc' : IsClosed ({c} : Set ↑F) := hcc
    have : y' ∈ ({c} : Set ↑F) := hy.mem_closed hc' rfl
    rw [Set.mem_singleton_iff.mp this]

include LB in
omit [Smooth g] [IsSeparated g] [QuasiCompact g] in
theorem exists_maximal_specialFibre :
    ∃ η : B, g.base η = IsLocalRing.closedPoint R ∧
      ∀ y : B, y ⤳ η → g.base y = IsLocalRing.closedPoint R → y = η := by
  let e : Spec (CommRingCat.of R) ⟶ B := (LB.one (𝟙 _)).1
  have he : e ≫ g = 𝟙 _ := (LB.one (𝟙 _)).2
  let p : B := e.base (IsLocalRing.closedPoint R)
  have hp : g.base p = IsLocalRing.closedPoint R := by
    change (e ≫ g) (IsLocalRing.closedPoint R) = _
    rw [he]; rfl
  let F := g.fiber (IsLocalRing.closedPoint R)
  obtain ⟨p', hp'⟩ := mem_range_fiberι_of_eq (g := g) _ p hp
  let C : Set ↑F := irreducibleComponent p'
  have hC : IsIrreducible C := isIrreducible_irreducibleComponent
  have hCcl : IsClosed C := isClosed_irreducibleComponent
  let c : ↑F := hC.genericPoint
  have hc : IsGenericPoint c C := hC.isGenericPoint_genericPoint hCcl
  refine ⟨(g.fiberι _).base c, base_fiberι _ _, ?_⟩
  intro y hy hgy
  obtain ⟨y', rfl⟩ := mem_range_fiberι_of_eq (g := g) _ y hgy
  replace hy : y' ⤳ c := (specializes_fiberι_iff (g := g)
    (show Spec (CommRingCat.of R) from IsLocalRing.closedPoint R) y' c).mp hy
  have h1 : C ⊆ closure {y'} := by
    rw [← hc.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hy))
      isClosed_closure
  have h2 : closure {y'} = C := eq_irreducibleComponent
    isIrreducible_singleton.closure.isPreirreducible h1
  have hy' : IsGenericPoint y' C := by rw [← h2]; exact isGenericPoint_closure
  congr 1
  exact hy'.eq hc

theorem main (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ Z : B.Opens, (∃ z : B, z ∈ Z ∧ g.base z = IsLocalRing.closedPoint R) ∧
      ∀ z : B, z ∈ Z → g.base z = IsLocalRing.closedPoint R →
      ∀ (R' : Type u) [CommRing R'] [IsLocalRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
        [Module.Finite R R']
        (γ : Spec (CommRingCat.of R') ⟶ B) (hγ : γ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R
          R'))),
        γ.base (IsLocalRing.closedPoint R') = z →
      ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B)
        (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R'))
        (hx : x ≫ g = t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        x.base (IsLocalRing.closedPoint K) ∈ S →
        (LB.mul (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
            (schemeHomOverComp t rfl (⟨γ, hγ⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom
              (algebraMap R R'))) g))
            ⟨x, hx⟩).1.base (IsLocalRing.closedPoint K) ∈ U := by
  classical
  choose sp hsp₁ hsp₂ using (exists_specializes_closedInFibre (g := g))
  let Zc : Set B := ⋃ s ∈ (S : Set B), closure (badSet LB U (sp s))
  have hZc : IsClosed Zc := S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  refine ⟨⟨Zcᶜ, hZc.isOpen_compl⟩, ?_, ?_⟩
  · obtain ⟨η, hηk, hηmax⟩ := exists_maximal_specialFibre LB
    refine ⟨η, ?_, hηk⟩
    change η ∈ Zcᶜ
    intro hη
    obtain ⟨s, hs, hηs⟩ := Set.mem_iUnion₂.mp hη
    exact not_mem_closure_badSet LB U hU (sp s) (hsp₂ s) η hηk hηmax hηs
  · intro z hz hzk R' _ _ _ _ _ γ hγ hγz K _ x t hx hxS
    replace hz : z ∈ Zcᶜ := hz
    by_contra hbad
    set s' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R R')) with hs'
    let γ' : SchemeHomOver s' g := ⟨γ, hγ⟩
    let τ : pullback g s' ⟶ B := leftMul LB s' γ'
    let κ₁ : Spec (CommRingCat.of K) ⟶ pullback g s' := pullback.lift x t hx
    have e1 : (LB.mul (t ≫ s') (schemeHomOverComp t rfl γ') ⟨x, hx⟩).1 = κ₁ ≫ τ := by
      rw [comp_leftMul LB s' γ' κ₁ (t ≫ s') (by rw [← Category.assoc, pullback.lift_snd])]
      congr 2
      · apply Subtype.ext
        simp only [GoodReductionJacobian.schemeHomOverComp_coe, κ₁, pullback.lift_snd_assoc]
      · apply Subtype.ext
        simp only [κ₁, pullback.lift_fst]
    set b₁ : ↑(pullback g s') := κ₁.base (IsLocalRing.closedPoint K) with hb₁
    have hτb₁ : τ.base b₁ ∉ (U : Set B) := by
      intro h; apply hbad
      rw [e1]
      exact h
    set s : B := x.base (IsLocalRing.closedPoint K) with hsdef
    have hp₁b₁ : (pullback.fst g s').base b₁ = s := by
      exact congrArg (fun a : Spec (CommRingCat.of K) ⟶ B =>
        a (show Spec (CommRingCat.of K) from IsLocalRing.closedPoint K))
        (pullback.lift_fst x t hx)
    obtain ⟨b₀, hb₁b₀, hb₀s⟩ : ∃ b₀ : ↑(pullback g s'), b₁ ⤳ b₀ ∧ (pullback.fst g s').base b₀ = sp s
      := by
      have hfin : IsFinite s' := by
        rw [hs', IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
        infer_instance
      have hcl : IsClosed ((pullback.fst g s').base '' closure {b₁}) :=
        (pullback.fst g s').isClosedMap _ isClosed_closure
      have hmem : sp s ∈ (pullback.fst g s').base '' closure {b₁} := by
        have h1 : closure {s} ⊆ (pullback.fst g s').base '' closure {b₁} :=
          closure_minimal (Set.singleton_subset_iff.mpr ⟨b₁, subset_closure rfl, hp₁b₁⟩) hcl
        exact h1 ((specializes_iff_mem_closure).mp (hsp₁ s))
      obtain ⟨b₀, hb₀, e⟩ := hmem
      exact ⟨b₀, specializes_iff_mem_closure.mpr hb₀, e⟩
    have hτb₀ : τ.base b₀ ∉ (U : Set B) := fun h =>
      hτb₁ ((hb₁b₀.map τ.continuous).mem_open U.isOpen h)
    let κ₀ : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ pullback g s' :=
      (pullback g s').fromSpecResidueField b₀
    let x₀ : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ B := κ₀ ≫ pullback.fst g s'
    let p₀ : Spec (CommRingCat.of ((pullback g s').residueField b₀)) :=
      IsLocalRing.closedPoint ((pullback g s').residueField b₀)
    have hκ₀ : κ₀ p₀ = b₀ := Scheme.fromSpecResidueField_apply b₀ p₀
    have hx₀pt : x₀.base (IsLocalRing.closedPoint ((pullback g s').residueField b₀)) = sp s :=
      (congrArg (fun b => (pullback.fst g s') b) hκ₀).trans hb₀s
    obtain ⟨u, hu⟩ : ∃ u : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ Spec
      (B.residueField (sp s)),
        u ≫ B.fromSpecResidueField (sp s) = x₀ := by
      refine ⟨Spec.map (B.descResidueField (Scheme.stalkClosedPointTo x₀)) ≫
        Spec.map (B.residueFieldCongr hx₀pt.symm).hom, ?_⟩
      rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
      exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ B x₀
    let γ₀ : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ B := κ₀ ≫ pullback.snd g s' ≫
      γ
    have hbase : κ₀ ≫ (pullback.snd g s' ≫ s') = u ≫ (B.fromSpecResidueField (sp s) ≫ g) := by
      rw [← Category.assoc u, hu]; simp only [x₀, Category.assoc, pullback.condition]
    have hγ₀ : γ₀ ≫ g = u ≫ (B.fromSpecResidueField (sp s) ≫ g) := by
      rw [← hbase]; simp only [γ₀, Category.assoc, hγ]
    let q₁ : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ pullback g
      (B.fromSpecResidueField (sp s) ≫ g) :=
      pullback.lift γ₀ u hγ₀
    have key : q₁ ≫ rightMul LB (B.fromSpecResidueField (sp s) ≫ g) ⟨B.fromSpecResidueField (sp s),
      rfl⟩ =
        κ₀ ≫ τ := by
      rw [comp_rightMul LB _ _ q₁ (κ₀ ≫ (pullback.snd g s' ≫ s'))
          (by rw [hbase]; simp only [q₁, pullback.lift_snd_assoc]),
        comp_leftMul LB s' γ' κ₀ (κ₀ ≫ (pullback.snd g s' ≫ s')) rfl]
      congr 2
      · apply Subtype.ext
        simp only [q₁, γ₀, γ', pullback.lift_fst]
      · apply Subtype.ext
        simp only [q₁, pullback.lift_snd_assoc, hu, x₀]
    have hq₁bad : (rightMul LB (B.fromSpecResidueField (sp s) ≫ g) ⟨B.fromSpecResidueField (sp s),
      rfl⟩).base
        (q₁.base (IsLocalRing.closedPoint _)) ∉ (U : Set B) := by
      have he := congrArg
        (fun a : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ B => a p₀) key
      have he' : (rightMul LB (B.fromSpecResidueField (sp s) ≫ g)
          ⟨B.fromSpecResidueField (sp s), rfl⟩) (q₁ p₀) = τ b₀ :=
        he.trans (congrArg τ hκ₀)
      intro hmem
      exact hτb₀ (he' ▸ hmem)
    have hD : γ.base ((pullback.snd g s').base b₀) ∈ badSet LB U (sp s) := by
      refine ⟨q₁.base (IsLocalRing.closedPoint _), hq₁bad, ?_⟩
      have hf := congrArg
        (fun a : Spec (CommRingCat.of ((pullback g s').residueField b₀)) ⟶ B => a p₀)
        (pullback.lift_fst γ₀ u hγ₀)
      exact hf.trans (congrArg (fun b => γ ((pullback.snd g s') b)) hκ₀)
    have hbz : γ.base ((pullback.snd g s').base b₀) ⤳ z := by
      rw [← hγz]; exact (IsLocalRing.specializes_closedPoint _).map γ.continuous
    have hzC : z ∈ closure (badSet LB U (sp s)) := hbz.mem_closed isClosed_closure (subset_closure
      hD)
    exact hz (Set.mem_iUnion₂.mpr ⟨s, hxS, hzC⟩)

end Main

end TranslationNeighborhoods

end AbelianVarieties.NOSProofs.QuotientTranslationNeighborhoods

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open GoodReductionJacobian
universe u

theorem exists_opens_forall_mul_base_mem_of_forall_specializes_mem
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens)
    (hU : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ Z : B.Opens, (∃ z : B, z ∈ Z ∧ g.base z = IsLocalRing.closedPoint R) ∧
      ∀ z : B, z ∈ Z → g.base z = IsLocalRing.closedPoint R →
      ∀ (R' : Type u) [CommRing R'] [IsLocalRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
        [Module.Finite R R']
        (γ : Spec (CommRingCat.of R') ⟶ B) (hγ : γ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R
          R'))),
        γ.base (IsLocalRing.closedPoint R') = z →
      ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B)
        (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R'))
        (hx : x ≫ g = t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))),
        x.base (IsLocalRing.closedPoint K) ∈ S →
        (LB.mul (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
            (schemeHomOverComp t rfl (⟨γ, hγ⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom
              (algebraMap R R'))) g))
            ⟨x, hx⟩).1.base (IsLocalRing.closedPoint K) ∈ U :=
  AbelianVarieties.NOSProofs.QuotientTranslationNeighborhoods.TranslationNeighborhoods.main LB U hU
    S

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace AbelianVarieties.NOSProofs.QuotientEtaleNeighborhoods

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

noncomputable section

namespace EtaleSpread
open GoodReductionJacobian.RelativeGroupLaw

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {N : Scheme.{u}} {i : N ⟶ G} {S' : Scheme.{u}} {j' : S' ⟶ G}

abbrev P (f : G ⟶ Spec (CommRingCat.of k)) (i : N ⟶ G) (j' : S' ⟶ G) : Scheme.{u} :=
  pullback (i ≫ f) (j' ≫ f)

abbrev tP (f : G ⟶ Spec (CommRingCat.of k)) (i : N ⟶ G) (j' : S' ⟶ G) :
    P f i j' ⟶ Spec (CommRingCat.of k) :=
  pullback.snd (i ≫ f) (j' ≫ f) ≫ j' ≫ f

def act (L : RelativeGroupLaw k f) (i : N ⟶ G) (j' : S' ⟶ G) : P f i j' ⟶ G :=
  pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i

def fstPt (f : G ⟶ Spec (CommRingCat.of k)) (i : N ⟶ G) (j' : S' ⟶ G) : SchemeHomOver (tP f i j') (i
  ≫ f) :=
  ⟨pullback.fst (i ≫ f) (j' ≫ f), by rw [pullback.condition]⟩

def constPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) : SchemeHomOver t (i ≫ f) :=
  ⟨t ≫ n, by rw [Category.assoc, hn, Category.comp_id]⟩

def transl (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) : P f i j' ⟶ P f i j' :=
  pullback.lift (LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')).1 (pullback.snd (i ≫
    f) (j' ≫ f))
    ((LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')).2)

def ltrans (L : RelativeGroupLaw k f) (g : Spec (CommRingCat.of k) ⟶ G) (hg : g ≫ f = 𝟙 _) : G ⟶ G
  :=
  (L.mul f ⟨f ≫ g, by rw [Category.assoc, hg, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩).1

def sec (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) : S' ⟶ P f i j' :=
  pullback.lift ((j' ≫ f) ≫ (LN.one (𝟙 _)).1) (𝟙 S')
    (by rw [Category.assoc, (LN.one (𝟙 _)).2, Category.comp_id, Category.id_comp])

@[local simp] theorem transl_fst (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) (n : Spec
  (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) :
    transl LN j' n hn ≫ pullback.fst _ _ = (LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i
      j')).1 :=
  pullback.lift_fst _ _ _

@[local simp] theorem transl_snd (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) (n : Spec
  (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) : transl LN j' n hn ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem transl_tP (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) (n : Spec (CommRingCat.of k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) : transl LN j' n hn ≫ tP f i j' = tP f i j' := by
  rw [← Category.assoc, transl_snd]

theorem ltrans_over (L : RelativeGroupLaw k f) (g : Spec (CommRingCat.of k) ⟶ G) (hg : g ≫ f = 𝟙 _)
  :
    ltrans L g hg ≫ f = f :=
  (L.mul f _ _).2

@[local simp] theorem sec_fst (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) :
    sec LN j' ≫ pullback.fst _ _ = (j' ≫ f) ≫ (LN.one (𝟙 _)).1 := pullback.lift_fst _ _ _

@[local simp] theorem sec_snd (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) :
    sec LN j' ≫ pullback.snd _ _ = 𝟙 S' := pullback.lift_snd _ _ _

end EtaleSpread

end

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

noncomputable section

namespace EtaleSpread
open GoodReductionJacobian.RelativeGroupLaw

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {N : Scheme.{u}} {i : N ⟶ G} {S' : Scheme.{u}} {j' : S' ⟶ G}

theorem map_comp_actionSource (i : N ⟶ G) (j' : S' ⟶ G) :
    pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ actionSource f
          i =
      tP f i j' := by
  change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.snd (i ≫ f) f ≫ f = pullback.snd (i ≫ f) (j' ≫ f)
    ≫ j' ≫ f
  rw [← Category.assoc, pullback.lift_snd, Category.assoc]

theorem act_eq (L : RelativeGroupLaw k f) (i : N ⟶ G) (j' : S' ⟶ G) :
    act L i j' = (L.mul (tP f i j')
      ⟨pullback.fst _ _ ≫ i, by simp only [Category.assoc, pullback.condition]⟩
      ⟨pullback.snd _ _ ≫ j', Category.assoc _ _ _⟩).1 := by
  rw [act, action_def]
  have h := L.mul_natural (actionSource f i) (tP f i j')
    (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _))
    (map_comp_actionSource i j') (L.actionFstPoint i) (L.actionSndPoint i)
  have h1 := congrArg Subtype.val h
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h1
  rw [h1]
  congr 2
  · apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, actionFstPoint_coe, ← Category.assoc,
      pullback.lift_fst, Category.comp_id]
  · apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, actionSndPoint_coe, pullback.lift_snd]

theorem act_over (L : RelativeGroupLaw k f) (i : N ⟶ G) (j' : S' ⟶ G) : act L i j' ≫ f = tP f i j'
  := by
  rw [act_eq]; exact (L.mul _ _ _).2

theorem transl_comp_act (L : RelativeGroupLaw k f) (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G)
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _) :
    transl LN j' n hn ≫ act L i j' = act L i j' ≫ ltrans L (n ≫ i) ((Category.assoc n i f).trans hn)
      := by
  have lhs : transl LN j' n hn ≫ act L i j' =
      (L.mul (tP f i j') ⟨(LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')).1 ≫ i, by
          rw [Category.assoc, (LN.mul _ _ _).2]⟩
        ⟨pullback.snd _ _ ≫ j', Category.assoc _ _ _⟩).1 := by
    rw [act_eq]
    have h := L.mul_natural (tP f i j') (tP f i j') (transl LN j' n hn) (transl_tP LN j' n hn)
      ⟨pullback.fst _ _ ≫ i, by simp only [Category.assoc, pullback.condition]⟩
      ⟨pullback.snd _ _ ≫ j', Category.assoc _ _ _⟩
    have h1 := congrArg Subtype.val h
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h1
    rw [h1]
    congr 2
    · apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, transl_fst]
    · apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, transl_snd]
  have hpush : (⟨(LN.mul (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')).1 ≫ i, by
          rw [Category.assoc, (LN.mul _ _ _).2]⟩ : SchemeHomOver (tP f i j') f) =
      L.mul (tP f i j') ⟨(tP f i j' ≫ n) ≫ i, by simp only [Category.assoc, hn, Category.comp_id]⟩
        ⟨pullback.fst _ _ ≫ i, by simp only [Category.assoc, pullback.condition]⟩ := by
    have h := hi (tP f i j') (constPt (tP f i j') n hn) (fstPt f i j')
    have h1 := congrArg Subtype.val h
    apply Subtype.ext
    exact h1
  have rhs : act L i j' ≫ ltrans L (n ≫ i) ((Category.assoc n i f).trans hn) =
      (L.mul (tP f i j') ⟨tP f i j' ≫ n ≫ i, by simp only [Category.assoc, hn, Category.comp_id]⟩
        ⟨act L i j', act_over L i j'⟩).1 := by
    rw [ltrans]
    have h := L.mul_natural f (tP f i j') (act L i j') (act_over L i j')
      ⟨f ≫ n ≫ i, by simp only [Category.assoc, hn, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩
    have h1 := congrArg Subtype.val h
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h1
    rw [h1]
    congr 2
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, act_over]
  rw [lhs, rhs, hpush]
  have hact : (⟨act L i j', act_over L i j'⟩ : SchemeHomOver (tP f i j') f) =
      L.mul (tP f i j') ⟨pullback.fst _ _ ≫ i, by simp only [Category.assoc, pullback.condition]⟩
        ⟨pullback.snd _ _ ≫ j', Category.assoc _ _ _⟩ := by
    apply Subtype.ext; exact act_eq L i j'
  rw [hact, L.mul_assoc]
  rfl

end EtaleSpread

namespace EtaleSpread
open GoodReductionJacobian.RelativeGroupLaw

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {N : Scheme.{u}} {i : N ⟶ G} {S' : Scheme.{u}} {j' : S' ⟶ G}

theorem constPt_eq_comp {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (n : Spec (CommRingCat.of
  k) ⟶ N)
    (hn : n ≫ i ≫ f = 𝟙 _) :
    constPt t n hn = GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) (⟨n, hn⟩ :
      SchemeHomOver (𝟙 _) (i ≫ f)) := rfl

theorem comp_transl_eq_lift (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G)
    (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _)
    (ζ : Spec (CommRingCat.of k) ⟶ P f i j') (hζ : ζ ≫ tP f i j' = 𝟙 _)
    (h1 : LN.mul (𝟙 _) ⟨n, hn⟩ ⟨ζ ≫ pullback.fst _ _, by
        rw [Category.assoc, pullback.condition]; exact hζ⟩ = LN.one (𝟙 _)) :
    ζ ≫ transl LN j' n hn = pullback.lift (LN.one (𝟙 _)).1 (ζ ≫ pullback.snd _ _)
      (by rw [(LN.one _).2, Category.assoc]; exact hζ.symm) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, transl_fst]
    have h := LN.mul_natural (tP f i j') (𝟙 _) ζ hζ (constPt (tP f i j') n hn) (fstPt f i j')
    have h2 := congrArg Subtype.val h
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h2
    rw [h2, ← h1]
    congr 2
    · apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe]
      change ζ ≫ tP f i j' ≫ n = n
      rw [← Category.assoc, hζ, Category.id_comp]
  · rw [pullback.lift_snd, Category.assoc, transl_snd]

theorem transl_comp_transl (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G)
    (n₁ : Spec (CommRingCat.of k) ⟶ N) (hn₁ : n₁ ≫ i ≫ f = 𝟙 _)
    (n₂ : Spec (CommRingCat.of k) ⟶ N) (hn₂ : n₂ ≫ i ≫ f = 𝟙 _) :
    transl LN j' n₁ hn₁ ≫ transl LN j' n₂ hn₂ =
      transl LN j' (LN.mul (𝟙 _) ⟨n₂, hn₂⟩ ⟨n₁, hn₁⟩).1 (LN.mul (𝟙 _) ⟨n₂, hn₂⟩ ⟨n₁, hn₁⟩).2 := by
  apply pullback.hom_ext
  · rw [Category.assoc, transl_fst, transl_fst]
    have h := LN.mul_natural (tP f i j') (tP f i j') (transl LN j' n₁ hn₁) (transl_tP LN j' n₁ hn₁)
      (constPt (tP f i j') n₂ hn₂) (fstPt f i j')
    have h2 := congrArg Subtype.val h
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h2
    rw [h2]
    have e1 : GoodReductionJacobian.schemeHomOverComp (transl LN j' n₁ hn₁) (transl_tP LN j' n₁ hn₁)
      (constPt (tP f i j') n₂ hn₂) =
        constPt (tP f i j') n₂ hn₂ := by
      apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe]
      change transl LN j' n₁ hn₁ ≫ tP f i j' ≫ n₂ = tP f i j' ≫ n₂
      rw [← Category.assoc, transl_tP]
    have e2 : GoodReductionJacobian.schemeHomOverComp (transl LN j' n₁ hn₁) (transl_tP LN j' n₁ hn₁)
      (fstPt f i j') =
        LN.mul (tP f i j') (constPt (tP f i j') n₁ hn₁) (fstPt f i j') := by
      apply Subtype.ext
      rw [GoodReductionJacobian.schemeHomOverComp_coe]
      exact transl_fst LN j' n₁ hn₁
    rw [e1, e2, ← LN.mul_assoc]
    congr 2
    have h3 := LN.mul_natural (𝟙 _) (tP f i j') (tP f i j') (Category.comp_id _) ⟨n₂, hn₂⟩ ⟨n₁, hn₁⟩
    rw [constPt_eq_comp, constPt_eq_comp, ← h3]
    rfl
  · rw [Category.assoc, transl_snd, transl_snd, transl_snd]

theorem transl_one (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G) :
    transl LN j' (LN.one (𝟙 _)).1 (LN.one (𝟙 _)).2 = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [transl_fst, Category.id_comp]
    have : constPt (tP f i j') (LN.one (𝟙 _)).1 (LN.one (𝟙 _)).2 = LN.one (tP f i j') := by
      rw [constPt_eq_comp]
      exact LN.one_natural (𝟙 _) (tP f i j') (tP f i j') (Category.comp_id _)
    rw [this, LN.one_mul]
    rfl
  · rw [transl_snd, Category.id_comp]

theorem isIso_transl (LN : RelativeGroupLaw k (i ≫ f)) (j' : S' ⟶ G)
    (n : Spec (CommRingCat.of k) ⟶ N) (hn : n ≫ i ≫ f = 𝟙 _) : IsIso (transl LN j' n hn) := by
  refine ⟨⟨transl LN j' (LN.inv (𝟙 _) ⟨n, hn⟩).1 (LN.inv (𝟙 _) ⟨n, hn⟩).2, ?_, ?_⟩⟩
  · rw [transl_comp_transl]
    have h : LN.mul (𝟙 _) ⟨(LN.inv (𝟙 _) ⟨n, hn⟩).1, (LN.inv (𝟙 _) ⟨n, hn⟩).2⟩ ⟨n, hn⟩ = LN.one (𝟙
      _) :=
      LN.inv_mul_cancel (𝟙 _) ⟨n, hn⟩
    have := transl_one LN j'
    revert this
    rw [← h]
    exact id
  · rw [transl_comp_transl]
    have h : LN.mul (𝟙 _) ⟨n, hn⟩ ⟨(LN.inv (𝟙 _) ⟨n, hn⟩).1, (LN.inv (𝟙 _) ⟨n, hn⟩).2⟩ = LN.one (𝟙
      _) :=
      LN.mul_inv_cancel (𝟙 _) ⟨n, hn⟩
    have := transl_one LN j'
    revert this
    rw [← h]
    exact id

theorem ltrans_comp_ltrans (L : RelativeGroupLaw k f) (g₁ : Spec (CommRingCat.of k) ⟶ G) (hg₁ : g₁ ≫
  f = 𝟙 _)
    (g₂ : Spec (CommRingCat.of k) ⟶ G) (hg₂ : g₂ ≫ f = 𝟙 _) :
    ltrans L g₁ hg₁ ≫ ltrans L g₂ hg₂ = ltrans L (L.mul (𝟙 _) ⟨g₂, hg₂⟩ ⟨g₁, hg₁⟩).1 (L.mul (𝟙 _)
      ⟨g₂, hg₂⟩ ⟨g₁, hg₁⟩).2 := by
  change ltrans L g₁ hg₁ ≫ (L.mul f ⟨f ≫ g₂, by rw [Category.assoc, hg₂, Category.comp_id]⟩ ⟨𝟙 G,
    Category.id_comp _⟩).1 =
    (L.mul f ⟨f ≫ (L.mul (𝟙 _) ⟨g₂, hg₂⟩ ⟨g₁, hg₁⟩).1, by rw [Category.assoc, (L.mul _ _ _).2,
      Category.comp_id]⟩
      ⟨𝟙 G, Category.id_comp _⟩).1
  have h := L.mul_natural f f (ltrans L g₁ hg₁) (ltrans_over L g₁ hg₁)
    ⟨f ≫ g₂, by rw [Category.assoc, hg₂, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩
  have h2 := congrArg Subtype.val h
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h2
  rw [h2]
  have e1 : GoodReductionJacobian.schemeHomOverComp (ltrans L g₁ hg₁) (ltrans_over L g₁ hg₁)
      (⟨f ≫ g₂, by rw [Category.assoc, hg₂, Category.comp_id]⟩ : SchemeHomOver f f) =
      ⟨f ≫ g₂, by rw [Category.assoc, hg₂, Category.comp_id]⟩ := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, ltrans_over]
  have e2 : GoodReductionJacobian.schemeHomOverComp (ltrans L g₁ hg₁) (ltrans_over L g₁ hg₁)
      (⟨𝟙 G, Category.id_comp _⟩ : SchemeHomOver f f) =
      L.mul f ⟨f ≫ g₁, by rw [Category.assoc, hg₁, Category.comp_id]⟩ ⟨𝟙 G, Category.id_comp _⟩ :=
        by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, Category.comp_id]
    rfl
  rw [e1, e2, ← L.mul_assoc]
  congr 2
  have h3 := L.mul_natural (𝟙 _) f f (Category.comp_id _) ⟨g₂, hg₂⟩ ⟨g₁, hg₁⟩
  apply Subtype.ext
  exact (congrArg Subtype.val h3).symm

theorem ltrans_one (L : RelativeGroupLaw k f) : ltrans L (L.one (𝟙 _)).1 (L.one (𝟙 _)).2 = 𝟙 G := by
  rw [ltrans]
  have : (⟨f ≫ (L.one (𝟙 _)).1, by rw [Category.assoc, (L.one _).2, Category.comp_id]⟩ :
    SchemeHomOver f f) = L.one f := by
    have := L.one_natural (𝟙 _) f f (Category.comp_id _)
    rw [← this]
    rfl
  rw [this, L.one_mul]

theorem isIso_ltrans (L : RelativeGroupLaw k f) (g : Spec (CommRingCat.of k) ⟶ G) (hg : g ≫ f = 𝟙 _)
  :
    IsIso (ltrans L g hg) := by
  refine ⟨⟨ltrans L (L.inv (𝟙 _) ⟨g, hg⟩).1 (L.inv (𝟙 _) ⟨g, hg⟩).2, ?_, ?_⟩⟩
  · rw [ltrans_comp_ltrans]
    have h : L.mul (𝟙 _) ⟨(L.inv (𝟙 _) ⟨g, hg⟩).1, (L.inv (𝟙 _) ⟨g, hg⟩).2⟩ ⟨g, hg⟩ = L.one (𝟙 _) :=
      L.inv_mul_cancel (𝟙 _) ⟨g, hg⟩
    have := ltrans_one L
    revert this
    rw [← h]
    exact id
  · rw [ltrans_comp_ltrans]
    have h : L.mul (𝟙 _) ⟨g, hg⟩ ⟨(L.inv (𝟙 _) ⟨g, hg⟩).1, (L.inv (𝟙 _) ⟨g, hg⟩).2⟩ = L.one (𝟙 _) :=
      L.mul_inv_cancel (𝟙 _) ⟨g, hg⟩
    have := ltrans_one L
    revert this
    rw [← h]
    exact id

end EtaleSpread

end

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open NeronModelInfra
open GoodReductionJacobian

noncomputable section

namespace EtaleSpread
open GoodReductionJacobian.RelativeGroupLaw

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {N : Scheme.{u}} {i : N ⟶ G} {S' : Scheme.{u}}

theorem main [IsAlgClosed k] (f : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (L :
  RelativeGroupLaw k f)
    (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (j' : S' ⟶ G) [LocallyOfFiniteType (j' ≫ f)]
    (eS : Spec (CommRingCat.of k) ⟶ S') (heS : eS ≫ j' ≫ f = 𝟙 _)
    (W : (P f i j').Opens)
    (hzW : pullback.lift (LN.one (𝟙 _)).1 eS ((LN.one (𝟙 _)).2.trans heS.symm)
      (IsLocalRing.closedPoint k) ∈ W)
    (hW : Etale (W.ι ≫ act L i j')) :
    ∃ S₀ : S'.Opens, eS (IsLocalRing.closedPoint k) ∈ S₀ ∧
      Etale ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι ≫ act L i j') := by
  let KP := {n : Spec (CommRingCat.of k) ⟶ N // n ≫ i ≫ f = 𝟙 _}
  let piece : KP → (P f i j').Opens := fun n => (transl LN j' n.1 n.2) ⁻¹ᵁ W
  have hpiece : ∀ n : KP, Etale ((piece n).ι ≫ act L i j') := by
    intro n
    have : IsIso (transl LN j' n.1 n.2) := isIso_transl LN j' n.1 n.2
    have hn' : (n.1 ≫ i) ≫ f = 𝟙 _ := by rw [Category.assoc]; exact n.2
    have : IsIso (ltrans L (n.1 ≫ i) hn') := isIso_ltrans L (n.1 ≫ i) hn'
    have hTa := transl_comp_act L LN j' hi n.1 n.2
    have ha : act L i j' = transl LN j' n.1 n.2 ≫ act L i j' ≫ CategoryTheory.inv (ltrans L (n.1 ≫
      i) hn') := by
      rw [← Category.assoc, hTa, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have e1 : (piece n).ι ≫ act L i j' =
        ((transl LN j' n.1 n.2) ∣_ W) ≫ (W.ι ≫ act L i j') ≫ CategoryTheory.inv (ltrans L (n.1 ≫ i)
          hn') := by
      change ((transl LN j' n.1 n.2) ⁻¹ᵁ W).ι ≫ act L i j' = _
      conv_lhs => rw [ha]
      rw [← Category.assoc, ← morphismRestrict_ι]
      simp only [Category.assoc]
    rw [e1]
    infer_instance
  let V : (P f i j').Opens := ⨆ n : KP, piece n
  have hV : Etale (V.ι ≫ act L i j') := by
    have localAtSource (P : MorphismProperty Scheme.{u})
        (Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop)
        [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance
    have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
      localAtSource _ RingHom.Etale
    rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale) (fun n : KP => V.ι ⁻¹ᵁ piece n)
      (by rw [← Scheme.Hom.preimage_iSup]; exact V.ι_preimage_self)]
    intro n
    rw [← Category.assoc, ← Scheme.Opens.isoOfLE_hom_ι (le_iSup piece n), Category.assoc]
    infer_instance
  let S₀ : S'.Opens := (sec LN j') ⁻¹ᵁ W
  have hsec : eS ≫ sec LN j' = pullback.lift (LN.one (𝟙 _)).1 eS ((LN.one (𝟙 _)).2.trans heS.symm)
    := by
    apply pullback.hom_ext
    · rw [Category.assoc, sec_fst, pullback.lift_fst, ← Category.assoc, heS, Category.id_comp]
    · rw [Category.assoc, sec_snd, pullback.lift_snd, Category.comp_id]
  refine ⟨S₀, ?_, ?_⟩
  · have he := congrArg (fun a : Spec (CommRingCat.of k) ⟶ P f i j' =>
        a (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint k)) hsec
    have hw : (eS ≫ sec LN j')
        (show Spec (CommRingCat.of k) from IsLocalRing.closedPoint k) ∈ W := he.symm ▸ hzW
    exact hw
  have hle : pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀ ≤ V := by
    have : JacobsonSpace (P f i j') := LocallyOfFiniteType.jacobsonSpace (tP f i j')
    intro z hz
    by_contra hzV
    obtain ⟨z₀, ⟨hz₀, hz₀V⟩, hz₀c⟩ := nonempty_inter_closedPoints (X := P f i j')
      (Z := ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀ : (P f i j').Opens) : Set (P f i j')) ∩ (V : Set
        (P f i j'))ᶜ)
      ⟨z, hz, hzV⟩ ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).2.isLocallyClosed.inter
        V.2.isClosed_compl.isLocallyClosed)
    apply hz₀V
    let ζ := pointOfClosedPoint (tP f i j') z₀ hz₀c
    have hζ : ζ ≫ tP f i j' = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    have hm : (ζ ≫ pullback.fst _ _) ≫ i ≫ f = 𝟙 _ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]; exact hζ
    let mPt : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ f) := ⟨ζ ≫ pullback.fst _ _, hm⟩
    let nPt := LN.inv (𝟙 _) mPt
    have hn : nPt.1 ≫ i ≫ f = 𝟙 _ := nPt.2
    have h1 : LN.mul (𝟙 _) nPt mPt = LN.one (𝟙 _) := LN.inv_mul_cancel _ _
    have hT := comp_transl_eq_lift LN j' nPt.1 hn ζ hζ h1
    change z₀ ∈ ((⨆ n : KP, piece n : (P f i j').Opens) : Set (P f i j'))
    refine SetLike.mem_coe.mpr (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨nPt.1, hn⟩, ?_⟩)
    change (transl LN j' nPt.1 hn) z₀ ∈ W
    have hsec' : ζ ≫ pullback.snd _ _ ≫ sec LN j' = ζ ≫ transl LN j' nPt.1 hn := by
      rw [hT]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, sec_fst, pullback.lift_fst, ← Category.assoc, ←
        Category.assoc,
          show (ζ ≫ pullback.snd (i ≫ f) (j' ≫ f)) ≫ j' ≫ f = 𝟙 _ from hζ, Category.id_comp]
      · rw [Category.assoc, Category.assoc, sec_snd, pullback.lift_snd, Category.comp_id]
    have : (transl LN j' nPt.1 hn) z₀ = (sec LN j') ((pullback.snd (i ≫ f) (j' ≫ f)) z₀) := by
      let p : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
      have hζpt : ζ p = z₀ := pointOfClosedPoint_apply (tP f i j') z₀ hz₀c p
      have he := congrArg (fun a : Spec (CommRingCat.of k) ⟶ P f i j' => a p) hsec'
      exact (congrArg (transl LN j' nPt.1 hn) hζpt.symm).trans
        (he.symm.trans (congrArg (fun z => (sec LN j')
          ((pullback.snd (i ≫ f) (j' ≫ f)) z)) hζpt))
    rw [this]
    exact hz₀
  rw [← Scheme.homOfLE_ι _ hle, Category.assoc]
  infer_instance

end EtaleSpread

end

end AbelianVarieties.NOSProofs.QuotientEtaleNeighborhoods

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open GoodReductionJacobian
universe u

theorem exists_opens_etale_preimage_snd_action_of_etale_nhds
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)
    {N : Scheme.{u}} (i : N ⟶ G) [IsClosedImmersion i] (LN : RelativeGroupLaw k (i ≫ f))
    (hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
      NeronModelInfra.schemeHomOverComp (LN.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
        L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
          (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f)))
    (S' : Scheme.{u}) (j' : S' ⟶ G) [LocallyOfFiniteType (j' ≫ f)]
    (eS : Spec (CommRingCat.of k) ⟶ S') (heS : eS ≫ j' ≫ f = 𝟙 _)
    (W : (pullback (i ≫ f) (j' ≫ f)).Opens)
    (hzW : pullback.lift (LN.one (𝟙 _)).1 eS ((LN.one (𝟙 _)).2.trans heS.symm)
      (IsLocalRing.closedPoint k) ∈ W)
    (hW : Etale (W.ι ≫ (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙 N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action
            i))) :
    ∃ S₀ : S'.Opens, eS (IsLocalRing.closedPoint k) ∈ S₀ ∧
      Etale ((pullback.snd (i ≫ f) (j' ≫ f) ⁻¹ᵁ S₀).ι ≫ (pullback.map (i ≫ f) (j' ≫ f) (i ≫ f) f (𝟙
        N) j' (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _) ≫ L.action i))
            :=
  AbelianVarieties.NOSProofs.QuotientEtaleNeighborhoods.EtaleSpread.main f L i LN hi j' eS heS W hzW
    hW

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace AbelianVarieties.NOSProofs.QuotientAffineNeighborhoods

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace TranslateCoverAux

variable {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB :
  RelativeGroupLaw R g)

theorem mul_coe_congr {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)} (e : t₁ = t₂)
    (P₁ Q₁ : SchemeHomOver t₁ g) (P₂ Q₂ : SchemeHomOver t₂ g) (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1)
      :
    (LB.mul t₁ P₁ Q₁).1 = (LB.mul t₂ P₂ Q₂).1 := by
  subst e
  obtain rfl : P₁ = P₂ := Subtype.ext hP
  obtain rfl : Q₁ = Q₂ := Subtype.ext hQ
  rfl

end TranslateCoverAux

end AbelianVarieties.NOSProofs.QuotientAffineNeighborhoods

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open GoodReductionJacobian
universe u

open AbelianVarieties.NOSProofs.QuotientAffineNeighborhoods.TranslateCoverAux

theorem exists_isAffineOpen_forall_mem_of_forall_mul_mem
    {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} (LB :
      RelativeGroupLaw R g)
    {T : Scheme.{u}} (t₁ : T ⟶ Spec (CommRingCat.of R))
    [IsFinite t₁] [Flat t₁] [LocallyOfFinitePresentation t₁] [Surjective t₁]
    (γ : SchemeHomOver t₁ g) (U : B.Opens) (hU : IsAffineOpen U) (S : Finset B)
    (hS : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ B) (t : Spec (CommRingCat.of K) ⟶
      T)
      (hx : x ≫ g = t ≫ t₁), x.base (IsLocalRing.closedPoint K) ∈ S →
      (LB.mul (t ≫ t₁) (schemeHomOverComp t rfl γ) ⟨x, hx⟩).1.base (IsLocalRing.closedPoint K) ∈ U)
        :
    ∃ V : B.Opens, IsAffineOpen V ∧ ∀ b ∈ S, b ∈ V := by
  classical
  let p : pullback g t₁ ⟶ B := pullback.fst g t₁
  let q : pullback g t₁ ⟶ T := pullback.snd g t₁
  have hpq : p ≫ g = q ≫ t₁ := pullback.condition
  let P₀ : SchemeHomOver (p ≫ g) g := ⟨p, rfl⟩
  let γq : SchemeHomOver (p ≫ g) g := schemeHomOverComp q hpq.symm γ
  let lam : pullback g t₁ ⟶ pullback g t₁ :=
    pullback.lift (LB.mul (p ≫ g) γq P₀).1 q (by rw [(LB.mul (p ≫ g) γq P₀).2, hpq])
  let lam' : pullback g t₁ ⟶ pullback g t₁ :=
    pullback.lift (LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀).1 q
      (by rw [(LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀).2, hpq])
  have lam_fst : lam ≫ p = (LB.mul (p ≫ g) γq P₀).1 := pullback.lift_fst _ _ _
  have lam_snd : lam ≫ q = q := pullback.lift_snd _ _ _
  have lam'_fst : lam' ≫ p = (LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀).1 := pullback.lift_fst _ _ _
  have lam'_snd : lam' ≫ q = q := pullback.lift_snd _ _ _
  have hlam : lam ≫ (p ≫ g) = p ≫ g := by rw [← Category.assoc, lam_fst, (LB.mul (p ≫ g) γq P₀).2]
  have hlam' : lam' ≫ (p ≫ g) = p ≫ g := by
    rw [← Category.assoc, lam'_fst, (LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀).2]
  have comp_γq : ∀ (μ : pullback g t₁ ⟶ pullback g t₁) (hμ : μ ≫ (p ≫ g) = p ≫ g) (hq : μ ≫ q = q),
      schemeHomOverComp μ hμ γq = γq := by
    intro μ hμ hq
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, γq, ← Category.assoc, hq]
  have h1 : lam ≫ lam' = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change lam ≫ lam' ≫ p = p
      rw [lam'_fst]
      have := congrArg Subtype.val
        (LB.mul_natural (p ≫ g) (p ≫ g) lam hlam (LB.inv (p ≫ g) γq) P₀)
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
      rw [this, LB.inv_natural, comp_γq lam hlam lam_snd]
      have hP : schemeHomOverComp lam hlam P₀ = LB.mul (p ≫ g) γq P₀ := Subtype.ext lam_fst
      rw [hP, ← LB.mul_assoc, LB.inv_mul_cancel, LB.one_mul]
    · rw [Category.assoc, Category.id_comp]
      change lam ≫ lam' ≫ q = q
      rw [lam'_snd, lam_snd]
  have h2 : lam' ≫ lam = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change lam' ≫ lam ≫ p = p
      rw [lam_fst]
      have := congrArg Subtype.val (LB.mul_natural (p ≫ g) (p ≫ g) lam' hlam' γq P₀)
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
      rw [this, comp_γq lam' hlam' lam'_snd]
      have hP : schemeHomOverComp lam' hlam' P₀ = LB.mul (p ≫ g) (LB.inv (p ≫ g) γq) P₀ :=
        Subtype.ext lam'_fst
      rw [hP, ← LB.mul_assoc, LB.mul_inv_cancel, LB.one_mul]
    · rw [Category.assoc, Category.id_comp]
      change lam' ≫ lam ≫ q = q
      rw [lam_snd, lam'_snd]
  have : IsIso lam := ⟨⟨lam', h1, h2⟩⟩
  let W : (pullback g t₁).Opens := lam ⁻¹ᵁ (p ⁻¹ᵁ U)
  have hW : IsAffineOpen W := (hU.preimage p).preimage lam
  have hSW : ∀ b₁ : ↥(pullback g t₁), p.base b₁ ∈ S → b₁ ∈ W := by
    intro b₁ hb₁
    change p.base (lam.base b₁) ∈ U
    let β := (pullback g t₁).fromSpecResidueField b₁
    have hx : (β ≫ p) ≫ g = (β ≫ q) ≫ t₁ := by rw [Category.assoc, hpq, Category.assoc]
    let pβ : Spec (CommRingCat.of ((pullback g t₁).residueField b₁)) :=
      IsLocalRing.closedPoint ((pullback g t₁).residueField b₁)
    have hβb : β pβ = b₁ := Scheme.fromSpecResidueField_apply b₁ pβ
    have hxS : (β ≫ p).base (IsLocalRing.closedPoint _) ∈ S :=
      (congrArg p hβb).symm ▸ hb₁
    have key := hS _ (β ≫ p) (β ≫ q) hx hxS
    have hβ : β ≫ (p ≫ g) = β ≫ p ≫ g := rfl
    have hnat := congrArg Subtype.val (LB.mul_natural (p ≫ g) (β ≫ p ≫ g) β hβ γq P₀)
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at hnat
    have hcongr := mul_coe_congr LB (show β ≫ p ≫ g = (β ≫ q) ≫ t₁ by rw [hpq, Category.assoc])
      (schemeHomOverComp β hβ γq) (schemeHomOverComp β hβ P₀)
      (schemeHomOverComp (β ≫ q) rfl γ) ⟨β ≫ p, hx⟩
      (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, γq, Category.assoc]) rfl
    have : p.base (lam.base b₁) = (β ≫ lam ≫ p).base (IsLocalRing.closedPoint _) :=
      congrArg (fun b => p (lam b)) hβb.symm
    rw [this, lam_fst, hnat, hcongr]
    exact key
  exact exists_isAffineOpen_forall_mem_of_forall_preimage_mem_of_isFinite_of_flat_of_surjective
    p S W hW hSW

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

open AlgebraicGeometry.Smooth in
theorem exists_isAffineOpen_forall_mem_of_isAffineOpen_of_forall_specializes_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (U : B.Opens) (hU₁ : IsAffineOpen U)
    (hU₂ : ∀ b : B, (∀ y : B, y ⤳ b → g.base y = g.base b → y = b) → b ∈ U)
    (S : Finset B) :
    ∃ V : B.Opens, IsAffineOpen V ∧ ∀ b ∈ S, b ∈ V := by
  classical
  obtain ⟨Z, ⟨z, hzZ, hz⟩, hZ⟩ :=
    exists_opens_forall_mul_base_mem_of_forall_specializes_mem
      LB U hU₂ S
  obtain ⟨R', _instCR, _instDom, _instDVR, _instAlg, _instFin, _instEt, _instFF, _instLoc,
    _instHens, a,
      _hmap, ha, haZ⟩ :=
    exists_finite_etale_dvr_specMap_comp_eq_apply_closedPoint_mem_of_henselianLocalRing
      g Z z hz hzZ
  have hz' : g.base (a.base (IsLocalRing.closedPoint R')) = IsLocalRing.closedPoint R := by
    have h : g.base (a.base (IsLocalRing.closedPoint R')) =
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))).base (IsLocalRing.closedPoint R') := by
      exact congrArg (fun b : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) =>
        b (show Spec (CommRingCat.of R') from IsLocalRing.closedPoint R')) ha
    rw [h]
    change PrimeSpectrum.comap (algebraMap R R') (IsLocalRing.closedPoint R') =
      IsLocalRing.closedPoint R
    exact IsLocalRing.comap_closedPoint (algebraMap R R')
  have hS := hZ (a.base (IsLocalRing.closedPoint R')) haZ hz' R' a ha rfl
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr ‹Module.Finite R R'›)
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := R')⟩
  exact GoodReductionJacobian.RelativeGroupLaw.exists_isAffineOpen_forall_mem_of_forall_mul_mem LB
    (Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (⟨a, ha⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R R'))) g) U hU₁ S hS

end GoodReductionJacobian.RelativeGroupLaw
end

section

namespace GoodReductionJacobian.RelativeGroupLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem exists_isAffineOpen_forall_mem_of_smooth_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)} [Smooth g] [IsSeparated g] [QuasiCompact g]
    (LB : RelativeGroupLaw R g) (S : Finset B) :
    ∃ U : B.Opens, IsAffineOpen U ∧ ∀ b ∈ S, b ∈ U := by
  obtain ⟨U, hU₁, hU₂⟩ :=
    exists_isAffineOpen_forall_mem_of_forall_specializes_of_smooth_of_isDiscreteValuationRing g
  exact exists_isAffineOpen_forall_mem_of_isAffineOpen_of_forall_specializes_of_henselianLocalRing
    LB U hU₁ hU₂ S

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoNeronPort118

section Src_DotTwoTamePort036

universe u

noncomputable section

open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry

namespace FiniteEtale

variable (X : Scheme.{u})

private lemma finite_primeSpectrum_of_etale_field
    {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    (e : A ≃+* K) (g : A →+* B) (hg : g.Etale) :
    Finite (PrimeSpectrum B) := by
  let a : Algebra K B := (g.comp e.symm.toRingHom).toAlgebra
  have hEtale : Algebra.Etale K B := by
    change (g.comp e.symm.toRingHom).Etale
    exact RingHom.Etale.respectsIso.right g e.symm hg
  have hFinite : Module.Finite K B :=
    Algebra.FormallyUnramified.finite_of_free K B
  have hArtinian : IsArtinianRing B := isArtinian_of_tower K inferInstance
  infer_instance

lemma finite_of_isEtale_of_isAffineHom (X : Scheme.{u}) {Ω : Type u} [Field Ω]
    (f : X ⟶ Spec (.of Ω)) [Etale f] [IsAffineHom f] :
    Finite X := by
  have hAffine : IsAffine X := isAffine_of_isAffineHom f
  have hEtale : Etale f := inferInstance
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)] at hEtale
  have hSpectrum : Finite (PrimeSpectrum Γ(X, ⊤)) :=
    finite_primeSpectrum_of_etale_field
      (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv f.appTop.hom hEtale
  exact Finite.of_equiv (PrimeSpectrum Γ(X, ⊤))
    X.isoSpec.schemeIsoToHomeo.toEquiv.symm

instance {Ω : Type u} [Field Ω] (X : FiniteEtale (Spec (.of Ω))) : Fintype X.left := by
  let f : X.left ⟶ Spec (.of Ω) := X.hom
  let hX : IsFiniteEtale f := X.2
  let : Etale f := hX.toEtale
  let : IsFinite f := hX.toIsFinite
  let : IsAffineHom f := inferInstance
  have : Finite X.left := finite_of_isEtale_of_isAffineHom X.left f
  exact Fintype.ofFinite X.left

def forgetScheme (Ω : Type u) [Field Ω] : FiniteEtale (Spec (.of Ω)) ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of X.left
  map {X Y} f := { hom := TypeCat.ofHom (⇑f.left : ↥X.left → ↥Y.left) }

@[simp]
lemma forgetScheme_obj (Ω : Type u) [Field Ω] (X : FiniteEtale (Spec (.of Ω))) :
    (forgetScheme Ω).obj X = FintypeCat.of X.left := rfl

@[simp]
lemma forgetScheme_map (Ω : Type u) [Field Ω] {X Y : FiniteEtale (Spec (.of Ω))} (f : X ⟶ Y) :
    (forgetScheme Ω).map f = { hom := TypeCat.ofHom (⇑f.left : ↥X.left → ↥Y.left) } := rfl

variable (Ω : Type u) [Field Ω]

end FiniteEtale
end AlgebraicGeometry
end
noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

open AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

lemma AlgebraicGeometry.IsFiniteEtale.SpecMap_iff {R S : CommRingCat.{u}}
    {f : R ⟶ S} :
    IsFiniteEtale (Spec.map f) ↔ f.hom.FiniteEtale := by
  have := RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.FiniteEtale.respectsIso
  simp only [HasAffineProperty.iff_of_isAffine (P := @IsFiniteEtale), affineAnd, and_iff_right]
  exact MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty RingHom.FiniteEtale)
    (arrowIsoΓSpecOfIsAffine f).symm
end

noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

instance {ι : Type u} [Finite ι] (R : Type u) [CommRing R] :
    IsFiniteEtale (Spec.map <| CommRingCat.ofHom <| algebraMap R (ι → R)) := by
  rw [IsFiniteEtale.SpecMap_iff]
  change (algebraMap R (ι → R)).FiniteEtale
  rw [RingHom.finiteEtale_algebraMap_iff]
  constructor

def inventScheme (Ω : Type u) [Field Ω] : FintypeCat.{u} ⥤ FiniteEtale (Spec (.of Ω)) where
  obj S :=
    mk (Spec.map <| CommRingCat.ofHom <| algebraMap Ω (S → Ω))
  map {S T} f :=
    MorphismProperty.Over.homMk
      (Spec.map <| CommRingCat.ofHom <|
        RingHom.pi (fun s ↦ Pi.evalRingHom _ (f s))) <| by
      let a : CommRingCat.of Ω ⟶ CommRingCat.of (T → Ω) :=
        CommRingCat.ofHom (algebraMap Ω (T → Ω))
      let b : CommRingCat.of (T → Ω) ⟶ CommRingCat.of (S → Ω) :=
        CommRingCat.ofHom
          (RingHom.pi (fun s ↦ Pi.evalRingHom (fun _ ↦ Ω) (f s)))
      let c : CommRingCat.of Ω ⟶ CommRingCat.of (S → Ω) :=
        CommRingCat.ofHom (algebraMap Ω (S → Ω))
      change Spec.map b ≫ Spec.map a = Spec.map c
      rw [← Spec.map_comp]
      rfl
  map_id S := by
    apply MorphismProperty.Over.Hom.ext
    change
      Spec.map
          (CommRingCat.ofHom
            (RingHom.pi (fun s ↦
              Pi.evalRingHom (fun _ ↦ Ω)
                ((𝟙 S : S ⟶ S) s)))) =
        𝟙 (Spec (CommRingCat.of (S → Ω)))
    rw [← Spec.map_id]
    congr 2
  map_comp {S T W} f g := by
    apply MorphismProperty.Over.Hom.ext
    let a : CommRingCat.of (W → Ω) ⟶ CommRingCat.of (S → Ω) :=
      CommRingCat.ofHom
        (RingHom.pi (fun s ↦ Pi.evalRingHom (fun _ ↦ Ω) ((f ≫ g) s)))
    let b : CommRingCat.of (T → Ω) ⟶ CommRingCat.of (S → Ω) :=
      CommRingCat.ofHom
        (RingHom.pi (fun s ↦ Pi.evalRingHom (fun _ ↦ Ω) (f s)))
    let c : CommRingCat.of (W → Ω) ⟶ CommRingCat.of (T → Ω) :=
      CommRingCat.ofHom
        (RingHom.pi (fun t ↦ Pi.evalRingHom (fun _ ↦ Ω) (g t)))
    change Spec.map a = Spec.map b ≫ Spec.map c
    rw [← Spec.map_comp]
    congr 2

instance (S : FintypeCat.{u}) :
    Fintype (Spec (CommRingCat.of (S.obj → Ω))).toPresheafedSpace :=
  let f : Spec (CommRingCat.of (S.obj → Ω)) ⟶ Spec (.of Ω) :=
    Spec.map (CommRingCat.ofHom <| algebraMap Ω _)
  have : Etale f := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    simp only [CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
    infer_instance
  have : Finite (Spec (CommRingCat.of (S.obj → Ω))).toPresheafedSpace :=
    finite_of_isEtale_of_isAffineHom _ f
  Fintype.ofFinite _

@[simp]
lemma inventScheme_obj (Ω : Type u) [Field Ω] (S : FintypeCat.{u}) :
    (inventScheme Ω).obj S = mk (Spec.map <| CommRingCat.ofHom <| algebraMap Ω (S → Ω)) := rfl

def specPiEquiv (ι : Type u) [Finite ι] (K : Type u) [Field K] :
    Spec (.of (ι → K)) ≃ ι :=
  ((Equiv.sigmaUnique ι (fun _ : ι ↦ Spec (.of K))).symm.trans
    (PrimeSpectrum.sigmaToPiHomeo (fun _ : ι ↦ K)).toEquiv).symm

@[simp]
lemma specPiEquiv_symm_apply (ι : Type u) [Finite ι] (K : Type u) [Field K]
    (i : ι) : (specPiEquiv ι K).symm i =
      (Spec.map <| CommRingCat.ofHom <| Pi.evalRingHom _ i).base default := by
  rfl

def inventForgetIso : inventScheme Ω ⋙ forgetScheme Ω ≅ 𝟭 FintypeCat :=
  Iso.symm <| NatIso.ofComponents fun S ↦ by
    let e₀ : S.obj ≃ Spec (.of (S.obj → Ω)) := (specPiEquiv S.obj Ω).symm
    let e : ((𝟭 FintypeCat).obj S).obj ≃
        ((inventScheme Ω ⋙ forgetScheme Ω).obj S).obj := {
      toFun s := e₀ s
      invFun x := e₀.symm x
      left_inv s := e₀.left_inv s
      right_inv x := e₀.right_inv x }
    exact FintypeCat.equivEquivIso e

instance (X : Scheme.{u}) (R : Type u) [CommRing R] [X.Over (Spec (.of R))] (U : X.Opens) :
    Algebra R Γ(X, U) :=
  ((((X ↘ Spec (.of R))).appLE ⊤ U (by
      rw [Scheme.Hom.preimage_top]
      exact le_top)).hom.comp
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toRingHom).toAlgebra

lemma appLE_comp_algebraMap {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]
    (U : Y.Opens) (V : X.Opens) (hUV : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V hUV).hom.comp (algebraMap R Γ(Y, U)) = algebraMap R Γ(X, V) := by
  ext r
  simp only [RingHom.algebraMap_toAlgebra, Iso.commRingCatIsoToRingEquiv,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  have hover : f ≫ Y ↘ Spec (.of R) = X ↘ Spec (.of R) :=
    HomIsOver.comp_over
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  rw [hover]

instance (X : Scheme.{u}) (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [Etale (X ↘ Spec (.of R))] [IsAffineHom (X ↘ Spec (.of R))] :
    Algebra.Etale R Γ(X, ⊤) := by
  rw [← RingHom.etale_algebraMap, RingHom.algebraMap_toAlgebra]
  apply RingHom.Etale.respectsIso.2
  let _ : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of R))
  exact HasRingHomProperty.appLE
    (P := (@Etale : MorphismProperty Scheme.{u}))
    (f := X ↘ Spec (.of R)) (show Etale (X ↘ Spec (.of R)) from inferInstance)
    ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ le_rfl

instance (X : Scheme.{u}) (R : Type u) [Field R] [X.Over (Spec (.of R))]
    [Etale (X ↘ Spec (.of R))] [IsAffineHom (X ↘ Spec (.of R))] :
    Module.Finite R Γ(X, ⊤) :=
  Algebra.FormallyUnramified.finite_of_free R Γ(X, ⊤)

@[simp]
lemma appTop_left_comp_algebraMap {X Y : FiniteEtale (Spec <| .of Ω)} (f : X ⟶ Y) :
    f.left.appTop.hom.comp (algebraMap Ω Γ(Y.left, ⊤)) = algebraMap Ω Γ(X.left, ⊤) := by
  let _ : f.left.IsOver (Spec (.of Ω)) := ⟨MorphismProperty.Over.w f⟩
  have hApp : f.left.appTop =
      f.left.appLE (⊤ : Y.left.Opens) (⊤ : X.left.Opens) le_rfl :=
    Scheme.Hom.app_eq_appLE f.left
  have hLE :
      (f.left.appLE (⊤ : Y.left.Opens) (⊤ : X.left.Opens) le_rfl).hom.comp
          (algebraMap Ω Γ(Y.left, ⊤)) = algebraMap Ω Γ(X.left, ⊤) :=
    appLE_comp_algebraMap f.left Ω
      (⊤ : Y.left.Opens) (⊤ : X.left.Opens) le_rfl
  exact (congrArg
    (fun k : Γ(Y.left, ⊤) ⟶ Γ(X.left, ⊤) ↦
      k.hom.comp (algebraMap Ω Γ(Y.left, ⊤))) hApp).trans hLE

@[simp]
lemma appTop_left_algebraMap {X Y : FiniteEtale (Spec <| .of Ω)} (f : X ⟶ Y) (x : Ω) :
    f.left.appTop.hom (algebraMap Ω Γ(Y.left, ⊤) x) = algebraMap Ω Γ(X.left, ⊤) x :=
  DFunLike.congr_fun (appTop_left_comp_algebraMap Ω f) x

instance {S : Scheme.{u}} (X : FiniteEtale S) : IsFiniteEtale (X.left ↘ S) :=
  X.prop

def etaleFunctionsAlgEquiv (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    [Algebra.Etale K A] [IsSepClosed K] {ι : Type u} (e : ι ≃ PrimeSpectrum A) :
    A ≃ₐ[K] (ι → K) :=
  (Algebra.FormallyEtale.equivPiOfIsSepClosed K A).trans
    (AlgEquiv.piCongrLeft K (fun _ : ι ↦ K) e.symm)

end FiniteEtale
end AlgebraicGeometry
end
noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

open AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

def AlgebraicGeometry.IsFiniteEtale.isoSpecFun [IsSepClosed Ω] (X : Scheme.{u})
    [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] :
    X ≅ Spec (.of <| X → Ω) :=
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of Ω))
  let e : X ≃ PrimeSpectrum Γ(X, ⊤) := X.isoSpec.schemeIsoToHomeo.toEquiv
  let o : Γ(X, ⊤) ≃ₐ[Ω] (X → Ω) := etaleFunctionsAlgEquiv Ω Γ(X, ⊤) e
  X.isoSpec ≪≫ Scheme.Spec.mapIso o.toRingEquiv.toCommRingCatIso.symm.op
end

noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

private lemma isoSpec_hom_comp_specMap_algebraMap
    {R : Type u} [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsAffine X] :
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, ⊤))) =
      X ↘ Spec (.of R) := by
  have hApp : (X ↘ Spec (.of R)).appTop =
      (X ↘ Spec (.of R)).appLE ⊤ ⊤ le_rfl :=
    Scheme.Hom.app_eq_appLE (X ↘ Spec (.of R))
  change X.isoSpec.hom ≫ Spec.map
      ((Scheme.ΓSpecIso (.of R)).inv ≫
        (X ↘ Spec (.of R)).appLE ⊤ ⊤ le_rfl) = X ↘ Spec (.of R)
  rw [← hApp, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
    Category.assoc, ← Scheme.isoSpec_Spec_inv, Iso.hom_inv_id, Category.comp_id]

private lemma isoSpec_hom_comp_specMap_algEquiv
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [IsAffine X]
    (e : Γ(X, ⊤) ≃ₐ[R] A) :
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = X ↘ Spec (.of R) := by
  have hScalar : CommRingCat.ofHom (algebraMap R A) ≫
      CommRingCat.ofHom e.symm.toRingEquiv.toRingHom =
        CommRingCat.ofHom (algebraMap R Γ(X, ⊤)) :=
    congrArg CommRingCat.ofHom (AlgHom.comp_algebraMap e.symm.toAlgHom)
  rw [← Spec.map_comp, hScalar]
  exact isoSpec_hom_comp_specMap_algebraMap X

end FiniteEtale
end AlgebraicGeometry
end
noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

open AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

@[simp]
lemma AlgebraicGeometry.IsFiniteEtale.isoSpecFun_hom_SpecMap [IsSepClosed Ω]
    (X : Scheme.{u}) [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] :
    (IsFiniteEtale.isoSpecFun Ω X).hom ≫
      Spec.map (CommRingCat.ofHom <| algebraMap Ω (X → Ω)) = X ↘ Spec (.of Ω) := by
  have hAffine : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of Ω))
  let e : Γ(X, ⊤) ≃ₐ[Ω] (X → Ω) :=
    etaleFunctionsAlgEquiv Ω Γ(X, ⊤) X.isoSpec.schemeIsoToHomeo.toEquiv
  simpa only [e, IsFiniteEtale.isoSpecFun, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
    Scheme.Spec_map, Quiver.Hom.unop_op, Iso.symm_hom, RingEquiv.toCommRingCatIso_inv,
    AlgEquiv.symm_toRingEquiv, RingEquiv.toRingHom_eq_coe, Category.assoc] using
    isoSpec_hom_comp_specMap_algEquiv X e
end

noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

end FiniteEtale
end AlgebraicGeometry
end
noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

open AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

@[simp]
theorem AlgebraicGeometry.IsFiniteEtale.isoSpecFun_hom_SpecMap_assoc [IsSepClosed Ω]
    (X : Scheme.{u}) [X.Over (Spec (.of Ω))] [IsFiniteEtale (X ↘ Spec (.of Ω))] {Z : _} (h : _ ⟶ Z) :
    (IsFiniteEtale.isoSpecFun Ω X).hom ≫
      Spec.map (CommRingCat.ofHom <| algebraMap Ω (X → Ω)) ≫ h = X ↘ Spec (.of Ω) ≫ h := by
  simp only [← Category.assoc]
  apply eq_whisker
  try simp only [Category.assoc]
  apply AlgebraicGeometry.IsFiniteEtale.isoSpecFun_hom_SpecMap
  all_goals assumption
end


noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

instance (priority := 900) [IsAffine X] (Y : FiniteEtale X) : IsAffine Y.left := by
  let f : Y.left ⟶ X := Y.hom
  let hY : IsFiniteEtale f := Y.2
  let : IsFinite f := hY.toIsFinite
  let : IsAffineHom f := inferInstance
  exact isAffine_of_isAffineHom f

def forgetInventIso [IsSepClosed Ω] :
    𝟭 (FiniteEtale (Spec (.of Ω))) ≅ forgetScheme Ω ⋙ inventScheme Ω :=
  NatIso.ofComponents (fun X ↦ by
    let e₀ : X.left ≅ Spec (.of (X.left → Ω)) :=
      IsFiniteEtale.isoSpecFun Ω X.left
    let e : ((𝟭 (FiniteEtale (Spec <| .of Ω))).obj X).left ≅
        ((forgetScheme Ω ⋙ inventScheme Ω).obj X).left := {
      hom := e₀.hom
      inv := e₀.inv
      hom_inv_id := e₀.hom_inv_id
      inv_hom_id := e₀.inv_hom_id }
    exact MorphismProperty.Over.isoMk
      (P := (@IsFiniteEtale : MorphismProperty Scheme.{u}))
      (Q := (⊤ : MorphismProperty Scheme.{u}))
      (X := Spec (.of Ω)) e (by
      exact IsFiniteEtale.isoSpecFun_hom_SpecMap Ω X.left)) <| fun {X Y} f ↦ by
      apply MorphismProperty.Over.Hom.ext
      change f.left ≫ (IsFiniteEtale.isoSpecFun Ω Y.left).hom =
        (IsFiniteEtale.isoSpecFun Ω X.left).hom ≫
          Spec.map (CommRingCat.ofHom <| RingHom.pi fun s ↦
            Pi.evalRingHom (fun _ : Y.left ↦ Ω) (f.left.base s))
      simp only [IsFiniteEtale.isoSpecFun, Iso.trans_hom, Functor.mapIso_hom,
        Iso.op_hom, Iso.symm_hom, RingEquiv.toCommRingCatIso_inv, Scheme.Spec_map,
        Quiver.Hom.unop_op, Category.assoc]
      rw [← Scheme.isoSpec_hom_naturality_assoc]
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 2
      let cX : Γ(X.left, ⊤) ≃ₐ[Ω] (X.left → Ω) :=
        (Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(X.left, ⊤)).trans
          (AlgEquiv.piCongrLeft Ω (fun _ : X.left ↦ Ω)
            X.left.isoSpec.schemeIsoToHomeo.toEquiv.symm)
      let cY : Γ(Y.left, ⊤) ≃ₐ[Ω] (Y.left → Ω) :=
        (Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(Y.left, ⊤)).trans
          (AlgEquiv.piCongrLeft Ω (fun _ : Y.left ↦ Ω)
            Y.left.isoSpec.schemeIsoToHomeo.toEquiv.symm)
      let φ : (Y.left → Ω) →+* (X.left → Ω) :=
        RingHom.pi fun s ↦
          Pi.evalRingHom (fun _ : Y.left ↦ Ω) (f.left.base s)
      let af : Γ(Y.left, ⊤) →ₐ[Ω] Γ(X.left, ⊤) :=
        { __ := f.left.appTop.hom
          commutes' := appTop_left_algebraMap Ω f }
      ext x
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
      change f.left.appTop (cY.symm x) = cX.symm (φ x)
      apply cX.injective
      rw [cX.apply_symm_apply]
      ext s
      simp only [cX]
      refine (congrFun (AlgEquiv.piCongrLeft_apply
        (R := Ω) (A₁ := fun _ : X.left ↦ Ω)
        X.left.isoSpec.schemeIsoToHomeo.toEquiv.symm
        (Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(X.left, ⊤)
          (af (cY.symm x)))) s).trans ?_
      have hp : (X.left.isoSpec.schemeIsoToHomeo s).comap af =
          Y.left.isoSpec.schemeIsoToHomeo (f.left.base s) := by
        change (Spec.map f.left.appTop).base (X.left.isoSpec.hom.base s) = _
        rw [← Scheme.Hom.comp_apply, Scheme.isoSpec_hom_naturality,
          Scheme.Hom.comp_apply]
        rfl
      calc
        _ = Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(X.left, ⊤)
            (af (cY.symm x)) (X.left.isoSpec.schemeIsoToHomeo s) := by
          have hEval :=
            Equiv.piCongrLeft_apply_eq_cast
              (P := fun _ : X.left ↦ Ω)
              (e := X.left.isoSpec.schemeIsoToHomeo.toEquiv.symm)
              (Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(X.left, ⊤)
                (af (cY.symm x)))
              s
          have hs : X.left.isoSpec.schemeIsoToHomeo.toEquiv s =
              X.left.isoSpec.schemeIsoToHomeo s := rfl
          rw [← hs]
          simpa only [cast_eq, Equiv.symm_symm_apply] using hEval
        _ = Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(Y.left, ⊤)
            (cY.symm x) ((X.left.isoSpec.schemeIsoToHomeo s).comap af) := by
          exact (Algebra.FormallyEtale.equivPiOfIsSepClosed_comap af
            (cY.symm x) (X.left.isoSpec.schemeIsoToHomeo s)).symm
        _ = Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(Y.left, ⊤)
            (cY.symm x) (Y.left.isoSpec.schemeIsoToHomeo (f.left.base s)) := by
          rw [hp]
        _ = (Equiv.piCongrLeft (fun _ : Y.left ↦ Ω)
              Y.left.isoSpec.schemeIsoToHomeo.toEquiv.symm)
            (Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(Y.left, ⊤)
              (cY.symm x)) (f.left.base s) := by
          symm
          have hEval :=
            Equiv.piCongrLeft_apply_eq_cast
              (P := fun _ : Y.left ↦ Ω)
              (e := Y.left.isoSpec.schemeIsoToHomeo.toEquiv.symm)
              (Algebra.FormallyEtale.equivPiOfIsSepClosed Ω Γ(Y.left, ⊤)
                (cY.symm x))
              (f.left.base s)
          have hs : Y.left.isoSpec.schemeIsoToHomeo.toEquiv (f.left.base s) =
              Y.left.isoSpec.schemeIsoToHomeo (f.left.base s) := rfl
          rw [← hs]
          simpa only [cast_eq, Equiv.symm_symm_apply] using hEval
        _ = cY (cY.symm x) (f.left.base s) := rfl
        _ = x (f.left.base s) :=
          congrFun (cY.apply_symm_apply x) (f.left.base s)
        _ = φ x s := rfl

def equivFintypeCat [IsSepClosed Ω] : FiniteEtale (Spec <| .of Ω) ≌ FintypeCat.{u} :=
  CategoryTheory.Equivalence.mk (forgetScheme Ω) (inventScheme Ω)
    (forgetInventIso Ω) (inventForgetIso Ω)

instance [IsSepClosed Ω] : (forgetScheme Ω).IsEquivalence :=
  (equivFintypeCat Ω).isEquivalence_functor

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

end FiniteEtale
end AlgebraicGeometry
end
noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

open AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

def AlgebraicGeometry.Scheme.connCompOpen {X : Scheme.{u}}
    [Finite (ConnectedComponents X)]
    (i : ConnectedComponents X) : X.Opens :=
  ⟨ConnectedComponents.mk ⁻¹' {i}, by
    rw [ConnectedComponents.isQuotientMap_coe.isOpen_preimage]
    exact isOpen_discrete {i}⟩
end

noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

end FiniteEtale
end AlgebraicGeometry
end
noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

open AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

def AlgebraicGeometry.Scheme.connectedComponents (X : Scheme.{u})
      [Finite (ConnectedComponents X)] :
    X.OpenCover where
  I₀ := ConnectedComponents X
  X c := X.connCompOpen c
  f c := (X.connCompOpen c).ι
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    · intro x
      refine ⟨.mk x, ?_⟩
      exact ⟨⟨x, rfl⟩, rfl⟩
    · infer_instance
end

noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

instance {X : Scheme.{u}} [Finite (ConnectedComponents X)]
    (i : ConnectedComponents X) :
    ConnectedSpace (X.connectedComponents.X i) := by
  apply isConnected_iff_connectedSpace.mp
  simp only [Scheme.connCompOpen, TopologicalSpace.Opens.coe_mk]
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

instance {X : Scheme.{u}} [Finite (ConnectedComponents X)]
    (i : ConnectedComponents X) :
    IsClosedImmersion (X.connectedComponents.f i) := by
  change IsClosedImmersion (X.connCompOpen i).ι
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Opens.range_ι]
  change IsClosed (ConnectedComponents.mk ⁻¹' {i})
  rw [ConnectedComponents.isQuotientMap_coe.isClosed_preimage]
  exact isClosed_discrete {i}

end FiniteEtale
end AlgebraicGeometry
end
noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

open AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

lemma AlgebraicGeometry.IsFiniteEtale.isIso_of_isIso_snd {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) [IsFiniteEtale f] [PreconnectedSpace Z] [Nonempty Y]
    [IsIso (pullback.snd f g)] : IsIso f := by
  rw [f.isIso_iff_finrank_eq]
  obtain ⟨y⟩ := ‹Nonempty Y›
  ext z
  rw [f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace z (g.base y),
    ← Scheme.Hom.finrank_pullback_snd, Scheme.Hom.finrank_eq_one_of_isIso,
    Pi.one_apply, Pi.one_apply]
end

noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

instance {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsFiniteEtale g] :
    IsFiniteEtale (pullback.fst f g) := by
  have hFiniteBC : MorphismProperty.IsStableUnderBaseChange
      (@IsFinite : MorphismProperty Scheme.{u}) := inferInstance
  have hEtaleBC : MorphismProperty.IsStableUnderBaseChange
      (@Etale : MorphismProperty Scheme.{u}) := Etale.etale_isStableUnderBaseChange
  exact @IsFiniteEtale.mk _ _ _
    (hFiniteBC.of_isPullback (IsPullback.of_hasPullback f g).flip
      (show IsFinite g from inferInstance))
    (hEtaleBC.of_isPullback (IsPullback.of_hasPullback f g).flip
      (show Etale g from inferInstance))

instance {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsFiniteEtale f] :
    IsFiniteEtale (pullback.snd f g) := by
  have hFiniteBC : MorphismProperty.IsStableUnderBaseChange
      (@IsFinite : MorphismProperty Scheme.{u}) := inferInstance
  have hEtaleBC : MorphismProperty.IsStableUnderBaseChange
      (@Etale : MorphismProperty Scheme.{u}) := Etale.etale_isStableUnderBaseChange
  exact @IsFiniteEtale.mk _ _ _
    (hFiniteBC.of_isPullback (IsPullback.of_hasPullback f g)
      (show IsFinite f from inferInstance))
    (hEtaleBC.of_isPullback (IsPullback.of_hasPullback f g)
      (show Etale f from inferInstance))

end FiniteEtale
end AlgebraicGeometry
end
noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

open AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

instance AlgebraicGeometry.IsFiniteEtale.surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [PreconnectedSpace Y] [Nonempty X] [IsFiniteEtale f] :
    Surjective f := by
  rw [← Scheme.Hom.one_le_finrank_iff_surjective]
  obtain ⟨x⟩ := ‹Nonempty X›
  intro y
  rw [f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y (f.base x)]
  apply Scheme.Hom.one_le_finrank_map
end

noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

end FiniteEtale
end AlgebraicGeometry
end
noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

open AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

lemma AlgebraicGeometry.IsFiniteEtale.isIso_of_isIso_snd' {X Y Z : Scheme.{u}} (f : X ⟶ Z)
    (g : Y ⟶ Z) [IsFiniteEtale f]
    [Finite (ConnectedComponents Z)]
    [∀ i : ConnectedComponents Z, Nonempty ↑(Limits.pullback g
      (Z.connectedComponents.f i))]
    [IsIso (pullback.snd f g)] : IsIso f := by
  change MorphismProperty.isomorphisms _ _
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme.{u})
    Z.connectedComponents]
  intro i
  change IsIso (Z.connectedComponents.pullbackHom f i)
  dsimp only [Scheme.Cover.pullbackHom]
  let c : Z.connectedComponents.X i ⟶ Z := Z.connectedComponents.f i
  let f' : Limits.pullback f c ⟶ Z.connectedComponents.X i := pullback.snd f c
  let g' : Limits.pullback g c ⟶ Z.connectedComponents.X i := pullback.snd g c
  have hFiniteBC : MorphismProperty.IsStableUnderBaseChange
      (@IsFinite : MorphismProperty Scheme.{u}) := inferInstance
  have hEtaleBC : MorphismProperty.IsStableUnderBaseChange
      (@Etale : MorphismProperty Scheme.{u}) := Etale.etale_isStableUnderBaseChange
  let _ : IsFiniteEtale f' := @IsFiniteEtale.mk _ _ _
    (hFiniteBC.of_isPullback (IsPullback.of_hasPullback f c)
      (show IsFinite f from inferInstance))
    (hEtaleBC.of_isPullback (IsPullback.of_hasPullback f c)
      (show Etale f from inferInstance))
  let a : Limits.pullback f' g' ⟶ Limits.pullback f (g' ≫ c) :=
    (pullbackLeftPullbackSndIso f c g').hom
  let b : Limits.pullback f (g' ≫ c) ⟶
      Limits.pullback f (pullback.fst g c ≫ g) :=
    (pullback.congrHom rfl pullback.condition.symm).hom
  let d : Limits.pullback f (pullback.fst g c ≫ g) ⟶
      Limits.pullback (pullback.snd f g ≫ g) c :=
    (pullbackAssoc f g g c).inv
  let m : Limits.pullback (pullback.snd f g ≫ g) c ⟶ Limits.pullback g c :=
    pullback.map (pullback.snd f g ≫ g) c g c
      (pullback.snd f g) (𝟙 _) (𝟙 _) rfl rfl
  let _ : IsIso a := (pullbackLeftPullbackSndIso f c g').isIso_hom
  let _ : IsIso b := (pullback.congrHom rfl pullback.condition.symm).isIso_hom
  let _ : IsIso d := (pullbackAssoc f g g c).isIso_inv
  let _ : IsIso m := by
    dsimp only [m]
    exact pullback.map_isIso (pullback.snd f g ≫ g) c g c
      (pullback.snd f g) (𝟙 _) (𝟙 _) rfl rfl
  have heq : pullback.snd f' g' = a ≫ b ≫ d ≫ m := by
    dsimp only [a, b, d, m, c, f', g']
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.map, pullback.lift_fst,
        pullbackAssoc_inv_fst_snd, pullback.congrHom_hom,
        pullback.lift_snd_assoc, pullbackLeftPullbackSndIso_hom_snd_assoc,
        Category.comp_id]
    · simp only [Category.assoc, pullback.map, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.comp_id, pullbackAssoc_inv_snd,
        pullback.congrHom_hom, pullbackLeftPullbackSndIso_hom_snd_assoc]
  let _ : IsIso (pullback.snd f' g') := by
    rw [heq]
    infer_instance
  change IsIso f'
  have hConnected : ConnectedSpace (Z.connectedComponents.X i) := by
    change ConnectedSpace (Z.connCompOpen i)
    apply isConnected_iff_connectedSpace.mp
    simp only [Scheme.connCompOpen, TopologicalSpace.Opens.coe_mk]
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe i
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  let _ : PreconnectedSpace (Z.connectedComponents.X i) :=
    hConnected.toPreconnectedSpace
  have hNonemptyAll : ∀ j : ConnectedComponents Z,
      Nonempty ↑(Limits.pullback (C := Scheme.{u}) g
        (Z.connectedComponents.f j)) := by
    assumption
  let _ : Nonempty ↑(Limits.pullback g c) := by
    change Nonempty ↑(Limits.pullback g (Z.connectedComponents.f i))
    exact hNonemptyAll i
  exact IsFiniteEtale.isIso_of_isIso_snd f' g'
end

noncomputable section
open CategoryTheory hiding ConnectedComponents
open CategoryTheory.Limits

namespace AlgebraicGeometry
namespace FiniteEtale
variable (X : Scheme.{u})

variable (Ω : Type u) [Field Ω]

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
variable {X}

lemma isIso_of_isIso_left {A B : FiniteEtale X} (f : A ⟶ B) [IsIso f.left] : IsIso f := by
  have : IsIso ((forget X ⋙ Over.forget X).map f) := ‹_›
  exact isIso_of_reflects_iso f (forget X ⋙ Over.forget X)

instance [ConnectedSpace X] (Y : FiniteEtale X) :
    Finite (ConnectedComponents Y.left) := by
  have : ConnectedSpace ↑↑((Functor.fromPUnit X).obj Y.right).toPresheafedSpace := by
    exact inferInstanceAs (ConnectedSpace X)
  exact Y.hom.isOpenMap.finite_connectedComponents_of_finite_preimage_singleton Y.hom.isClosedMap
    Y.hom.continuous (fun y ↦ Scheme.Hom.finite_preimage_singleton _ y)

open MorphismProperty

instance {Y : Scheme.{u}} [Nonempty Y] (g : Y ⟶ X) [ConnectedSpace X] :
    (pullback g).ReflectsIsomorphisms := by
  constructor
  intro A B f hf
  let q : (pullback g).obj A ⟶ (pullback g).obj B := (pullback g).map f
  let _ : IsIso q := hf
  let qScheme : Limits.pullback A.hom g ⟶ Limits.pullback B.hom g :=
    (FiniteEtale.forget Y ⋙ CategoryTheory.Over.forget Y).map q
  have hqScheme : IsIso qScheme := by
    change IsIso ((FiniteEtale.forget Y ⋙ CategoryTheory.Over.forget Y).map q)
    infer_instance
  have hfW : f.left ≫ B.hom = A.hom := by
    change (Functor.id Scheme).map f.left ≫ B.hom = A.hom
    exact MorphismProperty.Over.w f
  let qLeft : Limits.pullback A.hom g ⟶ Limits.pullback B.hom g :=
    pullback.lift (pullback.fst A.hom g ≫ f.left) (pullback.snd A.hom g) (by
      calc
        (pullback.fst A.hom g ≫ f.left) ≫ B.hom =
            pullback.fst A.hom g ≫ (f.left ≫ B.hom) := Category.assoc _ _ _
        _ = pullback.fst A.hom g ≫ A.hom :=
          congrArg (fun k ↦ pullback.fst A.hom g ≫ k) hfW
        _ = pullback.snd A.hom g ≫ g := pullback.condition)
  have hqLeft_eq : qScheme = qLeft := rfl
  have hqLeft : IsIso qLeft := hqLeft_eq ▸ hqScheme
  let : IsIso f.left := by
    let e := pullbackRightPullbackFstIso B.hom g f.left
    have heq : e.inv ≫
        pullback.snd f.left (pullback.fst B.hom g) =
          (pullback.congrHom
            hfW rfl).hom ≫ qLeft := by
      change
        (pullbackRightPullbackFstIso B.hom g f.left).inv ≫
            pullback.snd f.left (pullback.fst B.hom g) =
          (pullback.congrHom
            hfW rfl).hom ≫
            pullback.lift
              (pullback.fst A.hom g ≫ f.left)
              (pullback.snd A.hom g) _
      apply pullback.hom_ext
      · simp only [Category.assoc,
          pullbackRightPullbackFstIso_inv_snd_fst,
          pullback.congrHom_hom, pullback.lift_fst_assoc,
          pullback.lift_fst, Category.comp_id]
      · simp only [Category.assoc,
          pullbackRightPullbackFstIso_inv_snd_snd,
          pullback.congrHom_hom,
          pullback.lift_snd, Category.comp_id]
    let : IsIso (e.inv ≫ pullback.snd f.left (pullback.fst B.hom g)) := by
      rw [heq]
      exact (pullback.congrHom
        hfW rfl ≪≫
          @asIso _ _ _ _ qLeft hqLeft).isIso_hom
    have : IsIso (pullback.snd f.left (pullback.fst B.hom g)) :=
      IsIso.of_isIso_comp_left e.inv _
    let hB : IsFiniteEtale B.hom := B.2
    let hpb : ∀ i : ConnectedComponents B.left,
        Nonempty ↑(Limits.pullback (pullback.fst B.hom g)
          (B.left.connectedComponents.f i)) := fun i ↦ by
      let e := pullbackRightPullbackFstIso B.hom g (B.left.connectedComponents.f i)
      let hnonempty : Nonempty ↑(Limits.pullback
          (B.left.connectedComponents.f i ≫ B.hom) g) := by
        obtain ⟨y⟩ := ‹Nonempty Y›
        let : IsFiniteEtale (B.left.connectedComponents.f i ≫ B.hom) := by
          let _ : IsOpenImmersion (B.left.connectedComponents.f i) := by
            dsimp only [Scheme.connectedComponents]
            infer_instance
          have hComponent : IsFiniteEtale (B.left.connectedComponents.f i) :=
            @IsFiniteEtale.mk _ _ _ inferInstance inferInstance
          exact MorphismProperty.comp_mem
            (@IsFiniteEtale : MorphismProperty Scheme.{u}) _ _ hComponent hB
        let : Nonempty (B.left.connectedComponents.X i) := inferInstance
        let : Surjective (B.left.connectedComponents.f i ≫ B.hom) := by
          have : PreconnectedSpace ↑((Functor.fromPUnit X).obj B.right) :=
            inferInstanceAs (PreconnectedSpace X)
          convert IsFiniteEtale.surjective _
          · infer_instance
          · infer_instance
          · infer_instance
        obtain ⟨z, hz⟩ := (B.left.connectedComponents.f i ≫ B.hom).surjective (g.base y)
        obtain ⟨o, _⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hz
        use o
      exact hnonempty.map (((pullbackSymmetry _ _).hom ≫ e.hom).homeomorph.symm)
    exact @IsFiniteEtale.isIso_of_isIso_snd' _ _ _ f.left
      (pullback.fst B.hom g) inferInstance inferInstance hpb inferInstance
  apply isIso_of_isIso_left

end AlgebraicGeometry.FiniteEtale

end

end Src_DotTwoTamePort036
