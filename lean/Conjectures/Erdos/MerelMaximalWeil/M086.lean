import Mathlib.Algebra.BigOperators.Pi
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Choose
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M017
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M023
import Conjectures.Erdos.MerelMaximalWeil.M025
import Conjectures.Erdos.MerelMaximalWeil.M032
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M037
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M055
import Conjectures.Erdos.MerelMaximalWeil.M058
import Conjectures.Erdos.MerelMaximalWeil.M062
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M069
import Conjectures.Erdos.MerelMaximalWeil.M072
import Conjectures.Erdos.MerelMaximalWeil.M078
import Conjectures.Erdos.MerelMaximalWeil.M080
import Conjectures.Erdos.MerelMaximalWeil.M081
import Conjectures.Erdos.MerelMaximalWeil.M083
import Conjectures.Erdos.MerelMaximalWeil.M084

section Src_DotTwoChevalleyPort051

section ProofImplementation

namespace AlgebraicCurves.Geometry.Curves.Proofs
namespace mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem

universe u

open CategoryTheory AlgebraicGeometry

namespace P2mCurveConnectOpen

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))

noncomputable abbrev pt (p : Spec (CommRingCat.of k) ⟶ Y) : Y := p (IsLocalRing.closedPoint k)

theorem isClosed_pt [LocallyOfFiniteType y] (p : Spec (CommRingCat.of k) ⟶ Y) (hp : p ≫ y = 𝟙 _) :
    IsClosed ({pt p} : Set Y) :=
  ((pointEquivClosedPoint y) ⟨p, hp⟩).2

def CurveStable (S : Set (Spec (CommRingCat.of k) ⟶ Y)) : Prop :=
  ∀ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [IsIntegral C] (U : C.Opens) (ψ : (U : Scheme.{u}) ⟶ Y),
    ψ ≫ y = U.ι ≫ c →
    ∀ p q : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}), p ≫ U.ι ≫ c = 𝟙 _ → q ≫ U.ι ≫ c = 𝟙 _ →
      p ≫ ψ ∈ S → q ≫ ψ ∈ S

section Link

variable {U : Y.Opens} (hU : IsAffineOpen U)

omit [IsAlgClosed k] in

noncomputable def algHomK : CommRingCat.of k ⟶ Γ(Y, U) := Spec.preimage (hU.fromSpec ≫ y)
omit [IsAlgClosed k] in
theorem spec_map_algHomK : Spec.map (algHomK y hU) = hU.fromSpec ≫ y := Spec.map_preimage _
omit [IsAlgClosed k] in

noncomputable abbrev algK : Algebra k Γ(Y, U) := (algHomK y hU).hom.toAlgebra
omit [IsAlgClosed k] in
theorem finiteType_algK [LocallyOfFiniteType y] : @Algebra.FiniteType k Γ(Y, U) _ _ (algK y hU) :=
  by
  have h : LocallyOfFiniteType (Spec.map (algHomK y hU)) := by
    rw [spec_map_algHomK]; infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
include hU in
theorem link [IsSeparated y] [LocallyOfFiniteType y] [IsIntegral Y]
    (S : Set (Spec (CommRingCat.of k) ⟶ Y)) (hS : CurveStable y S)
    (p q : Spec (CommRingCat.of k) ⟶ Y) (hp : p ≫ y = 𝟙 _) (hq : q ≫ y = 𝟙 _)
    (hpU : pt p ∈ U) (hqU : pt q ∈ U) (hpS : p ∈ S) : q ∈ S := by
  classical
  by_cases hpq : pt p = pt q
  · have : p = q := ext_of_apply_closedPoint_eq y hp hq hpq
    exact this ▸ hpS
  let : Algebra k Γ(Y, U) := algK y hU
  have : Algebra.FiniteType k Γ(Y, U) := finiteType_algK y hU
  have : Nonempty U := ⟨⟨pt p, hpU⟩⟩
  set 𝔪p : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨pt p, hpU⟩).asIdeal with h𝔪p
  set 𝔪q : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨pt q, hqU⟩).asIdeal with h𝔪q
  have hmp : 𝔪p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨pt p, hpU⟩ (isClosed_pt y p hp)
  have hmq : 𝔪q.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨pt q, hqU⟩ (isClosed_pt y q hq)
  have hne : 𝔪p ≠ 𝔪q := by
    intro h
    apply hpq
    have h' : hU.primeIdealOf ⟨pt p, hpU⟩ = hU.primeIdealOf ⟨pt q, hqU⟩ := PrimeSpectrum.ext h
    have := hU.fromSpec_primeIdealOf ⟨pt p, hpU⟩
    rw [h', hU.fromSpec_primeIdealOf] at this
    exact this.symm
  have hbot : (⊥ : Ideal Γ(Y, U)) ≠ 𝔪p := by
    intro hb
    have hbm : (⊥ : Ideal Γ(Y, U)).IsMaximal := hb ▸ hmp
    have h1 : 𝔪q = ⊥ := (hbm.eq_of_le hmq.ne_top bot_le).symm
    exact hne (hb.symm.trans h1.symm)
  have hdim : 1 ≤ ringKrullDim Γ(Y, U) := by
    rw [ringKrullDim, Order.one_le_krullDim_iff]
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, hU.primeIdealOf ⟨pt p, hpU⟩, ?_⟩
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    exact lt_of_le_of_ne bot_le hbot
  obtain ⟨P, hP, hP0, hP1, hdimP⟩ :=
    Ideal.exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one k hdim 𝔪p 𝔪q
  have := hP
  set B : Type u := Γ(Y, U) ⧸ P with hB
  let mkHom : Γ(Y, U) ⟶ CommRingCat.of B := CommRingCat.ofHom (Ideal.Quotient.mk P)
  let φ : Spec (CommRingCat.of B) ⟶ Y := Spec.map mkHom ≫ hU.fromSpec
  have halg : CommRingCat.ofHom (algebraMap k B) = algHomK y hU ≫ mkHom := by
    ext r; rfl
  have hφ : φ ≫ y = Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    rw [halg, Spec.map_comp]
    simp only [φ, Category.assoc, spec_map_algHomK]
  obtain ⟨C, c, _, _, _, V, ψ, hψ, hpts⟩ :=
    exists_smoothProperCurve_opens_hom_comp_eq_of_ringKrullDim_eq_one y B hdimP φ hφ
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have key : ∀ (r : Spec (CommRingCat.of k) ⟶ Y) (hr : r ≫ y = 𝟙 _) (hrU : pt r ∈ U),
      P ≤ (hU.primeIdealOf ⟨pt r, hrU⟩).asIdeal →
      ∃ a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B),
        a ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)) = 𝟙 _ ∧ a ≫ φ = r := by
    intro r hr hrU hPr
    set 𝔪 : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨pt r, hrU⟩).asIdeal with h𝔪
    have hmr : 𝔪.IsMaximal :=
      hU.primeIdealOf_isMaximal_of_isClosed ⟨pt r, hrU⟩ (isClosed_pt y r hr)
    have hker : RingHom.ker (Ideal.Quotient.mk P) ≤ 𝔪 := by rw [Ideal.mk_ker]; exact hPr
    have hprime : (𝔪.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have hmax : (𝔪.map (Ideal.Quotient.mk P)).IsMaximal := by
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk P)
        Ideal.Quotient.mk_surjective hmr with h | h
      · exact absurd h hprime.ne_top
      · exact h
    let xB : Spec (CommRingCat.of B) := ⟨𝔪.map (Ideal.Quotient.mk P), hprime⟩
    have hxB : IsClosed ({xB} : Set (Spec (CommRingCat.of B))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal xB).mpr hmax
    have hcomap : Spec.map mkHom xB = hU.primeIdealOf ⟨pt r, hrU⟩ := by
      rw [Spec.map_apply]
      apply PrimeSpectrum.ext
      change Ideal.comap (Ideal.Quotient.mk P) (𝔪.map (Ideal.Quotient.mk P)) = 𝔪
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, sup_eq_left]
      rw [← RingHom.ker_eq_comap_bot]; exact hker
    refine ⟨pointOfClosedPoint _ xB hxB, pointOfClosedPoint_comp _ _ _, ?_⟩
    apply ext_of_apply_closedPoint_eq y _ hr
    · let xk : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
      have hpoint :
          pointOfClosedPoint (Spec.map (CommRingCat.ofHom (algebraMap k B))) xB hxB xk = xB :=
        pointOfClosedPoint_apply _ _ _ xk
      have hφpoint : φ xB = pt r :=
        (Scheme.Hom.comp_apply (Spec.map mkHom) hU.fromSpec xB).trans
          ((congrArg (fun z : Spec Γ(Y, U) => hU.fromSpec z) hcomap).trans
            (hU.fromSpec_primeIdealOf ⟨pt r, hrU⟩))
      exact (Scheme.Hom.comp_apply
        (pointOfClosedPoint (Spec.map (CommRingCat.ofHom (algebraMap k B))) xB hxB) φ xk).trans
          ((congrArg (fun z : Spec (CommRingCat.of B) => φ z) hpoint).trans hφpoint)
    · rw [Category.assoc, hφ, pointOfClosedPoint_comp]
  obtain ⟨ap, hap, hapφ⟩ := key p hp hpU hP0
  obtain ⟨aq, haq, haqφ⟩ := key q hq hqU hP1
  obtain ⟨cp, hcp, hcpψ⟩ := hpts ap hap
  obtain ⟨cq, hcq, hcqψ⟩ := hpts aq haq
  have h1 : cp ≫ ψ ∈ S := by rw [hcpψ, hapφ]; exact hpS
  have h2 := hS C c V ψ hψ cp cq hcp hcq h1
  rwa [hcqψ, haqφ] at h2

end Link

theorem main [IsSeparated y] [LocallyOfFiniteType y] [IsIntegral Y]
    (S : Set (Spec (CommRingCat.of k) ⟶ Y))
    (y₀ : Spec (CommRingCat.of k) ⟶ Y) (hy₀ : y₀ ≫ y = 𝟙 _) (h₀ : y₀ ∈ S)
    (hS : CurveStable y S)
    (y₁ : Spec (CommRingCat.of k) ⟶ Y) (hy₁ : y₁ ≫ y = 𝟙 _) : y₁ ∈ S := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace y
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hx₀, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pt y₀)) isOpen_univ
  obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hx₁, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pt y₁)) isOpen_univ
  have hne : ((U₀ : Set Y) ∩ (U₁ : Set Y)).Nonempty :=
    nonempty_preirreducible_inter U₀.isOpen U₁.isOpen ⟨_, hx₀⟩ ⟨_, hx₁⟩
  obtain ⟨w, ⟨hw₀, hw₁⟩, hw⟩ :=
    nonempty_inter_closedPoints hne (U₀.isOpen.inter U₁.isOpen).isLocallyClosed
  set yw : Spec (CommRingCat.of k) ⟶ Y := pointOfClosedPoint y w hw with hyw_def
  have hyw : yw ≫ y = 𝟙 _ := pointOfClosedPoint_comp y w hw
  have hptw : pt yw = w := pointOfClosedPoint_apply y w hw _
  have hwS : yw ∈ S := link y hU₀ S hS y₀ yw hy₀ hyw hx₀ (hptw ▸ hw₀) h₀
  exact link y hU₁ S hS yw y₁ hyw hy₁ (hptw ▸ hw₁) hx₁ hwS

end P2mCurveConnectOpen

end AlgebraicCurves.Geometry.Curves.Proofs.mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem

universe u

open CategoryTheory AlgebraicGeometry

open AlgebraicCurves.Geometry.Curves.Proofs.mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem.P2mCurveConnectOpen in
theorem AlgebraicGeometry.mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [IsSeparated y] [LocallyOfFiniteType y] [IsIntegral Y]
    (S : Set (Spec (CommRingCat.of k) ⟶ Y))
    (y₀ : Spec (CommRingCat.of k) ⟶ Y) (hy₀ : y₀ ≫ y = 𝟙 _) (h₀ : y₀ ∈ S)
    (hS : ∀ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c]
      [SmoothOfRelativeDimension 1 c] [IsIntegral C] (U : C.Opens) (ψ : (U : Scheme.{u}) ⟶ Y),
      ψ ≫ y = U.ι ≫ c →
      ∀ p q : Spec (CommRingCat.of k) ⟶ (U : Scheme.{u}), p ≫ U.ι ≫ c = 𝟙 _ → q ≫ U.ι ≫ c = 𝟙 _ →
        p ≫ ψ ∈ S → q ≫ ψ ∈ S)
    (y₁ : Spec (CommRingCat.of k) ⟶ Y) (hy₁ : y₁ ≫ y = 𝟙 _) : y₁ ∈ S :=
  AlgebraicCurves.Geometry.Curves.Proofs.mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem.P2mCurveConnectOpen.main y S y₀ hy₀ h₀ hS y₁ hy₁
end ProofImplementation

end Src_DotTwoChevalleyPort051

section Src_DotTwoNeronPort124Part1

section

namespace AbelianVarieties.NOSProofs.EtaleTranslationDomains

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian Topology

universe u v

namespace TranslationDomains

open AbelianVarieties.NOSProofs.DensityBaseChange.FibreDensity
  (dense_fibre_iff dense_preimage_of_isPullback dense_fibre_of_isPullback)

section General

scoped instance subsingleton_spec_residueField (Y : Scheme.{u}) (x : Y) :
    Subsingleton ↥(Spec (Y.residueField x)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum (Y.residueField x)))

theorem dense_of_forall_dense_fibre {X Z : Type*} [TopologicalSpace X] (p : X → Z) (S : Set X)
    (h : ∀ z : Z, Dense ((Subtype.val : {x : X // p x = z} → X) ⁻¹' S)) : Dense S := by
  intro x
  have hx : (⟨x, rfl⟩ : {x' : X // p x' = p x}) ∈
      closure ((Subtype.val : {x' : X // p x' = p x} → X) ⁻¹' S) := h (p x) ⟨x, rfl⟩
  rw [closure_subtype] at hx
  exact closure_mono (Set.image_preimage_subset _ _) hx

theorem subset_closure_inter {X : Type*} [TopologicalSpace X] {O A A' : Set X} (hO : IsOpen O)
    (hA : IsOpen A) (h : O ⊆ closure A) (h' : O ⊆ closure A') : O ⊆ closure (A ∩ A') := by
  intro o ho
  rw [mem_closure_iff]
  intro N hN hoN
  obtain ⟨a₁, ⟨ha₁N, ha₁O⟩, ha₁A⟩ : (N ∩ O ∩ A).Nonempty :=
    mem_closure_iff.mp (h ho) (N ∩ O) (hN.inter hO) ⟨hoN, ho⟩
  obtain ⟨a₂, ⟨⟨ha₂N, -⟩, ha₂A⟩, ha₂A'⟩ : (N ∩ O ∩ A ∩ A').Nonempty :=
    mem_closure_iff.mp (h' ha₁O) (N ∩ O ∩ A) ((hN.inter hO).inter hA) ⟨⟨ha₁N, ha₁O⟩, ha₁A⟩
  exact ⟨a₂, ha₂N, ha₂A, ha₂A'⟩

theorem eq_of_comp_ι_eq {X Z S : Scheme.{u}} [IsReduced X] (s : Z ⟶ S) [IsSeparated s]
    {f g : X ⟶ Z} (hs : f ≫ s = g ≫ s) (W : X.Opens) (hW : Dense (W : Set X)) (h : W.ι ≫ f = W.ι
      ≫ g) :
    f = g := by
  have : IsDominant W.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hW⟩
  exact ext_of_isDominant_of_isSeparated s hs W.ι h

theorem exists_glue_of_isOpenImmersion {X Z S : Scheme.{u}} [IsReduced X] (p : X ⟶ S) (s : Z ⟶ S)
    [IsSeparated s] {I : Type v} (F : I → Scheme.{u}) (j : ∀ i, F i ⟶ X) [∀ i, IsOpenImmersion
      (j i)]
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (j i))
    (g : ∀ i, F i ⟶ Z) (hg : ∀ i, g i ≫ s = j i ≫ p)
    (hagree : ∀ i i', ∃ W : Set X, IsOpen W ∧ Set.range (j i) ∩ Set.range (j i') ⊆ closure W ∧
      ∀ {T : Scheme.{u}} (t₁ : T ⟶ F i) (t₂ : T ⟶ F i'), t₁ ≫ j i = t₂ ≫ j i' →
        Set.range (t₁ ≫ j i) ⊆ W → t₁ ≫ g i = t₂ ≫ g i') :
    ∃ G : X ⟶ Z, (∀ i, j i ≫ G = g i) ∧ G ≫ s = p := by
  let 𝒰 : Scheme.OpenCover.{v} X := Scheme.Cover.mkOfCovers I F j
    (fun x => by obtain ⟨i, z, hz⟩ := hcov x; exact ⟨i, z, hz⟩) inferInstance
  have hcompat : ∀ i i', pullback.fst (j i) (j i') ≫ g i =
      pullback.snd (j i) (j i') ≫ g i' := by
    intro i i'
    obtain ⟨W, hWo, hcl, hW⟩ := hagree i i'
    have hi : IsOpenImmersion (j i) := inferInstance
    have hi' : IsOpenImmersion (j i') := inferInstance
    have : IsOpenImmersion (pullback.fst (j i) (j i')) :=
      MorphismProperty.pullback_fst
        (P := (@IsOpenImmersion : MorphismProperty Scheme.{u})) (j i) (j i') hi'
    have : IsReduced (pullback (j i) (j i')) :=
      isReduced_of_isOpenImmersion (pullback.fst (j i) (j i') ≫ j i)
    let e : pullback (j i) (j i') ⟶ X := pullback.fst (j i) (j i') ≫ j i
    let W' : (pullback (j i) (j i')).Opens := ⟨e ⁻¹' W, hWo.preimage e.continuous⟩
    have hmem : ∀ n, e n ∈ Set.range (j i) ∩ Set.range (j i') := fun n =>
      ⟨⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩,
        ⟨pullback.snd (j i) (j i') n, by rw [← Scheme.Hom.comp_apply, ← pullback.condition]⟩⟩
    have hW'd : Dense (W' : Set ↥(pullback (j i) (j i'))) := by
      rw [dense_iff_inter_open]
      rintro N hN ⟨n₀, hn₀⟩
      have he : IsOpenEmbedding e := e.isOpenEmbedding
      obtain ⟨_, ⟨⟨n, hn, rfl⟩, hnW⟩⟩ : (e '' N ∩ W).Nonempty :=
        mem_closure_iff.mp (hcl (hmem n₀)) (e '' N) (he.isOpenMap _ hN) ⟨n₀, hn₀, rfl⟩
      exact ⟨n, hn, hnW⟩
    refine eq_of_comp_ι_eq s ?_ W' hW'd ?_
    · rw [Category.assoc, Category.assoc, hg, hg, pullback.condition_assoc]
    · rw [← Category.assoc, ← Category.assoc]
      refine hW (W'.ι ≫ pullback.fst _ _) (W'.ι ≫ pullback.snd _ _)
        (by rw [Category.assoc, Category.assoc, pullback.condition]) ?_
      rintro _ ⟨w, rfl⟩
      change (W'.ι ≫ e) w ∈ W
      exact w.2
  refine ⟨𝒰.glueMorphisms g hcompat, fun i => 𝒰.ι_glueMorphisms g hcompat i, ?_⟩
  refine Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ s) (𝒰.ι_glueMorphisms g hcompat i)).trans (hg i))

end General

section Setup

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

def lamSnd {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) :
    pullback y c ⟶ pullback y y :=
  pullback.lift (pullback.fst y c) (pullback.snd y c ≫ g) (by rw [Category.assoc, hg,
    pullback.condition])

theorem lamSnd_fst {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y =
  c) :
    lamSnd y c g hg ≫ pullback.fst y y = pullback.fst y c := pullback.lift_fst _ _ _

theorem lamSnd_fst_assoc {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    lamSnd y c g hg ≫ pullback.fst y y ≫ hassoc = pullback.fst y c ≫ hassoc := by
  have hreassoc : lamSnd y c g hg ≫ pullback.fst y y = pullback.fst y c := by first | exact lamSnd_fst .. | (apply lamSnd_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem lamSnd_snd {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y =
  c) :
    lamSnd y c g hg ≫ pullback.snd y y = pullback.snd y c ≫ g := pullback.lift_snd _ _ _

theorem lamSnd_snd_assoc {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    lamSnd y c g hg ≫ pullback.snd y y ≫ hassoc = pullback.snd y c ≫ g ≫ hassoc := by
  have hreassoc : lamSnd y c g hg ≫ pullback.snd y y = pullback.snd y c ≫ g := by first | exact lamSnd_snd .. | (apply lamSnd_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem isPullback_lamSnd {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y)
    (hg : g ≫ y = c) : IsPullback (pullback.snd y c) (lamSnd y c g hg) g (pullback.snd y y) := by
  refine IsPullback.of_bot (v₂₁ := pullback.fst y y) (v₂₂ := y) (h₃₁ := y) ?_ (lamSnd_snd y c g
    hg).symm
    (IsPullback.of_hasPullback y y).flip
  rw [lamSnd_fst, hg]
  exact (IsPullback.of_hasPullback y c).flip

def lamFst {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) :
    pullback y c ⟶ pullback y y :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.lamFst y c g hg

theorem lamFst_fst {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y =
  c) :
    lamFst y c g hg ≫ pullback.fst y y = pullback.snd y c ≫ g :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.lamFst_fst y c g hg

theorem lamFst_fst_assoc {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    lamFst y c g hg ≫ pullback.fst y y ≫ hassoc = pullback.snd y c ≫ g ≫ hassoc := by
  have hreassoc : lamFst y c g hg ≫ pullback.fst y y = pullback.snd y c ≫ g := by first | exact lamFst_fst .. | (apply lamFst_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem lamFst_snd {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y =
  c) :
    lamFst y c g hg ≫ pullback.snd y y = pullback.fst y c :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.lamFst_snd y c g hg

theorem lamFst_snd_assoc {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y) (hg : g ≫ y = c) {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    lamFst y c g hg ≫ pullback.snd y y ≫ hassoc = pullback.fst y c ≫ hassoc := by
  have hreassoc : lamFst y c g hg ≫ pullback.snd y y = pullback.fst y c := by first | exact lamFst_snd .. | (apply lamFst_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem isPullback_lamFst {T : Scheme.{u}} (c : T ⟶ Spec (CommRingCat.of R)) (g : T ⟶ Y)
    (hg : g ≫ y = c) : IsPullback (pullback.snd y c) (lamFst y c g hg) g (pullback.fst y y) :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.isPullback_lamFst y c g hg

end Setup

section Level

abbrev bS (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.bS A B

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (R' : Type u) [CommRing R'] [Algebra R R']

abbrev Y1 : Scheme.{u} :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.Y1 y R'

abbrev y1 : Y1 y R' ⟶ Spec (CommRingCat.of R') :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.y1 y R'

abbrev p1 : Y1 y R' ⟶ Y :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.p1 y R'

abbrev P1 : Scheme.{u} :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.P1 y R'

def pi1 : P1 y R' ⟶ pullback y y :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.pi1 y R'

@[simp]
theorem pi1_fst : pi1 y R' ≫ pullback.fst y y = pullback.fst _ _ ≫ p1 y R' :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.pi1_fst y R'

@[simp] theorem pi1_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    pi1 y R' ≫ pullback.fst y y ≫ hassoc = pullback.fst _ _ ≫ p1 y R' ≫ hassoc := by
  have hreassoc : pi1 y R' ≫ pullback.fst y y = pullback.fst _ _ ≫ p1 y R' := by first | exact pi1_fst .. | (apply pi1_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem pi1_snd : pi1 y R' ≫ pullback.snd y y = pullback.snd _ _ ≫ p1 y R' :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.pi1_snd y R'

@[simp] theorem pi1_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    pi1 y R' ≫ pullback.snd y y ≫ hassoc = pullback.snd _ _ ≫ p1 y R' ≫ hassoc := by
  have hreassoc : pi1 y R' ≫ pullback.snd y y = pullback.snd _ _ ≫ p1 y R' := by first | exact pi1_snd .. | (apply pi1_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem isPullback_pi1_fst :
    IsPullback (pi1 y R') (pullback.fst (y1 y R') (y1 y R')) (pullback.fst y y) (p1 y R') :=
  open AbelianVarieties.NOSProofs in
  EtaleTranslationPieces.TranslationPiece.isPullback_pi1_fst y R'

end Level

structure Cx where

  R : Type u

  [instR : CommRing R]

  [dom : IsDomain R]

  [dvr : IsDiscreteValuationRing R]

  [hens : HenselianLocalRing R]

  Y : Scheme.{u}

  y : Y ⟶ Spec (CommRingCat.of R)

  [smooth : Smooth y]

  U : (pullback y y).Opens

  m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y

  hU₁ : ∀ x : Y,
    Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
      y)) ⁻¹'
        (U : Set ↑(pullback y y)))

  hU₂ : ∀ x : Y,
    Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
      y)) ⁻¹'
        (U : Set ↑(pullback y y)))

  hΦ : IsOpenImmersion (firstMultiplicationChart y U m)

  hΦ₂ : ∀ x : Y,
    Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
      y)) ⁻¹'
        (Set.range (firstMultiplicationChart y U m).base))

  hΨ : IsOpenImmersion (secondMultiplicationChart y U m)

  hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
    u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
    p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫
      pullback.snd y y →
    q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y =
      v.1 ≫ m.1 →
    p.1 ≫ m.1 = q.1 ≫ m.1

  hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q ∈ U

  R' : Type u

  [instR' : CommRing R']

  [dom' : IsDomain R']

  [dvr' : IsDiscreteValuationRing R']

  [alg : Algebra R R']

  [fin : Module.Finite R R']

  [et : Algebra.Etale R R']

  [ff : Module.FaithfullyFlat R R']

  Y' : Scheme.{u}

  y' : Y' ⟶ Spec (CommRingCat.of R')

  [smooth' : Smooth y']

  [sep' : IsSeparated y']

  ι : SchemeHomOver (y1 y R') y'

  [oi : IsOpenImmersion ι.1]

  U' : (pullback y' y').Opens

  m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'

  hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
      (w : SchemeHomOver (t' ≫ bS R R') (U.ι ≫ pullback.fst y y ≫ y))
      (a b c : SchemeHomOver (t' ≫ bS R R') y),
    a.1 = w.1 ≫ U.ι ≫ pullback.fst y y → b.1 = w.1 ≫ U.ι ≫ pullback.snd y y → c.1 = w.1 ≫ m.1 →
    ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
      w'.1 ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (bS R R') a).1
        ≫ ι.1 ∧
      w'.1 ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (bS R R') b).1
        ≫ ι.1 ∧
      w'.1 ≫ m'.1 = (RelativeGroupLaw.baseChangePointOfBase (bS R R') c).1 ≫ ι.1

  hstat : ∀ (R'' : Type u) (_ : CommRing R'') (_ : IsDomain R'') (_ : IsDiscreteValuationRing R'')
      (_ : Algebra R' R'') (_ : Module.Finite R' R'') (_ : Algebra.Etale R' R'') (_ :
        Module.FaithfullyFlat R' R'')
      (a : Spec (CommRingCat.of R'') ⟶ Y),
    a ≫ y = bS R' R'' ≫ bS R R' →
    ∃ τ : pullback y (bS R' R'' ≫ bS R R') ⟶ pullback y' (bS R' R''),
      τ ≫ pullback.snd y' (bS R' R'') = pullback.snd y (bS R' R'' ≫ bS R R') ∧
      ∀ {T : Scheme.{u}} (x : T ⟶ pullback y (bS R' R'' ≫ bS R R')) (w : T ⟶ (U : Scheme.{u}))
        (v : T ⟶ pullback y (bS R R')),
        w ≫ U.ι ≫ pullback.fst y y = x ≫ pullback.snd y (bS R' R'' ≫ bS R R') ≫ a →
        w ≫ U.ι ≫ pullback.snd y y = x ≫ pullback.fst y (bS R' R'' ≫ bS R R') →
        v ≫ pullback.fst y (bS R R') = w ≫ m.1 →
        v ≫ pullback.snd y (bS R R') = x ≫ pullback.snd y (bS R' R'' ≫ bS R R') ≫ bS R' R'' →
        x ≫ τ ≫ pullback.fst y' (bS R' R'') = v ≫ ι.1

local instance Cx.instRLocInst (C : Cx.{u}) : CommRing C.R := C.instR

local instance Cx.domLocInst (C : Cx.{u}) : IsDomain C.R := C.dom

local instance Cx.dvrLocInst (C : Cx.{u}) : IsDiscreteValuationRing C.R := C.dvr

local instance Cx.hensLocInst (C : Cx.{u}) : HenselianLocalRing C.R := C.hens

local instance Cx.smoothLocInst (C : Cx.{u}) : Smooth C.y := C.smooth

local instance Cx.instRPrLocInst (C : Cx.{u}) : CommRing C.R' := C.instR'

local instance Cx.domPrLocInst (C : Cx.{u}) : IsDomain C.R' := C.dom'

local instance Cx.dvrPrLocInst (C : Cx.{u}) : IsDiscreteValuationRing C.R' := C.dvr'

local instance Cx.algLocInst (C : Cx.{u}) : Algebra C.R C.R' := C.alg

local instance Cx.finLocInst (C : Cx.{u}) : Module.Finite C.R C.R' := C.fin

local instance Cx.etLocInst (C : Cx.{u}) : Algebra.Etale C.R C.R' := C.et

local instance Cx.ffLocInst (C : Cx.{u}) : Module.FaithfullyFlat C.R C.R' := C.ff

local instance Cx.smoothPrLocInst (C : Cx.{u}) : Smooth C.y' := C.smooth'

local instance Cx.sepPrLocInst (C : Cx.{u}) : IsSeparated C.y' := C.sep'

local instance Cx.oiLocInst (C : Cx.{u}) : IsOpenImmersion C.ι.1 := C.oi

namespace Cx

variable (C : Cx.{u})

abbrev P : Scheme.{u} := P1 C.y C.R'

abbrev U₁ : C.P.Opens := pi1 C.y C.R' ⁻¹ᵁ C.U

abbrev πU : (C.U₁ : Scheme.{u}) ⟶ C.U := pi1 C.y C.R' ∣_ C.U

theorem πU_ι : C.πU ≫ C.U.ι = C.U₁.ι ≫ pi1 C.y C.R' := morphismRestrict_ι _ _

theorem πU_ι_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    C.πU ≫ C.U.ι ≫ hassoc = C.U₁.ι ≫ pi1 C.y C.R' ≫ hassoc := by
  have hreassoc : C.πU ≫ C.U.ι = C.U₁.ι ≫ pi1 C.y C.R' := by first | exact πU_ι .. | (apply πU_ι <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem πU_fst : C.πU ≫ C.U.ι ≫ pullback.fst C.y C.y = C.U₁.ι ≫ pullback.fst _ _ ≫ p1 C.y C.R'
  := by
  rw [πU_ι_assoc, pi1_fst]

theorem πU_fst_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    C.πU ≫ C.U.ι ≫ pullback.fst C.y C.y ≫ hassoc = C.U₁.ι ≫ pullback.fst _ _ ≫ p1 C.y C.R' ≫ hassoc := by
  have hreassoc : C.πU ≫ C.U.ι ≫ pullback.fst C.y C.y = C.U₁.ι ≫ pullback.fst _ _ ≫ p1 C.y C.R' := by first | exact πU_fst .. | (apply πU_fst <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

theorem πU_snd : C.πU ≫ C.U.ι ≫ pullback.snd C.y C.y = C.U₁.ι ≫ pullback.snd _ _ ≫ p1 C.y C.R'
  := by
  rw [πU_ι_assoc, pi1_snd]

theorem πU_snd_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    C.πU ≫ C.U.ι ≫ pullback.snd C.y C.y ≫ hassoc = C.U₁.ι ≫ pullback.snd _ _ ≫ p1 C.y C.R' ≫ hassoc := by
  have hreassoc : C.πU ≫ C.U.ι ≫ pullback.snd C.y C.y = C.U₁.ι ≫ pullback.snd _ _ ≫ p1 C.y C.R' := by first | exact πU_snd .. | (apply πU_snd <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

def m₁ : (C.U₁ : Scheme.{u}) ⟶ Y1 C.y C.R' :=
  pullback.lift (C.πU ≫ C.m.1) (C.U₁.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R') (by
    rw [Category.assoc, C.m.2, πU_fst_assoc, Category.assoc, Category.assoc, ← pullback.condition])

@[simp]
theorem m₁_p1 : C.m₁ ≫ p1 C.y C.R' = C.πU ≫ C.m.1 := pullback.lift_fst _ _ _

@[simp] theorem m₁_p1_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    C.m₁ ≫ p1 C.y C.R' ≫ hassoc = C.πU ≫ C.m.1 ≫ hassoc := by
  have hreassoc : C.m₁ ≫ p1 C.y C.R' = C.πU ≫ C.m.1 := by first | exact m₁_p1 .. | (apply m₁_p1 <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

@[simp]
theorem m₁_y1 : C.m₁ ≫ y1 C.y C.R' = C.U₁.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R' :=
  pullback.lift_snd _ _ _

@[simp] theorem m₁_y1_assoc {Zassoc : _} (hassoc : _ ⟶ Zassoc) :
    C.m₁ ≫ y1 C.y C.R' ≫ hassoc = C.U₁.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R' ≫ hassoc := by
  have hreassoc : C.m₁ ≫ y1 C.y C.R' = C.U₁.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R' := by first | exact m₁_y1 .. | (apply m₁_y1 <;> assumption)
  simpa only [CategoryTheory.Category.assoc] using CategoryTheory.eq_whisker hreassoc hassoc

def G₀ : (C.U₁ : Scheme.{u}) ⟶ C.Y' := C.m₁ ≫ C.ι.1

theorem G₀_y' : C.G₀ ≫ C.y' = C.U₁.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R' := by
  rw [G₀, Category.assoc, C.ι.2, m₁_y1]

theorem henselian_R' : HenselianLocalRing C.R' :=
  HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := C.R)

scoped instance isReduced_P : IsReduced C.P :=
  AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian
    (pullback.fst (y1 C.y C.R') (y1 C.y C.R') ≫ y1 C.y C.R')

theorem dense_U₁ : Dense (C.U₁ : Set C.P) :=
  dense_of_forall_dense_fibre (fun q => (pullback.fst (y1 C.y C.R') (y1 C.y C.R')).base q) _ fun
    x₁ =>
    dense_fibre_of_isPullback (pullback.fst C.y C.y) (pullback.fst _ _) (pi1 C.y C.R') (p1 C.y
      C.R')
      (isPullback_pi1_fst C.y C.R') x₁ _ (C.hU₁ _)

theorem mem_U₁_of_ne (q : C.P) (hq : (pullback.fst (y1 C.y C.R') (y1 C.y C.R') ≫ y1 C.y C.R') q ≠
    IsLocalRing.closedPoint C.R') : q ∈ C.U₁ := by
  change pi1 C.y C.R' q ∈ C.U
  refine C.hUK _ fun h => hq ?_
  rw [← Scheme.Hom.comp_apply, pi1_fst_assoc, pullback.condition] at h
  set s : Spec (CommRingCat.of C.R') := (pullback.fst (y1 C.y C.R') (y1 C.y C.R') ≫ y1 C.y C.R')
    q with hs
  have h' : (bS C.R C.R') s = IsLocalRing.closedPoint C.R := by
    rw [hs, ← Scheme.Hom.comp_apply]; simpa only [Category.assoc] using h
  have hinj : Function.Injective (algebraMap C.R C.R') := FaithfulSMul.algebraMap_injective C.R
    C.R'
  have hcomap : s.asIdeal.comap (algebraMap C.R C.R') = IsLocalRing.maximalIdeal C.R := by
    exact congrArg PrimeSpectrum.asIdeal h'
  have hne : s.asIdeal ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.comap_bot_of_injective _ hinj] at hcomap
    exact (IsDiscreteValuationRing.not_isField C.R)
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hcomap.symm)
  have hmax : s.asIdeal.IsMaximal := s.isPrime.isMaximal hne
  exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)

theorem exists_datum (t : C.P)
    (ht : (pullback.fst (y1 C.y C.R') (y1 C.y C.R') ≫ y1 C.y C.R') t = IsLocalRing.closedPoint
      C.R') :
    ∃ (R'' : Type u) (_ : CommRing R'') (_ : IsDomain R'') (_ : IsDiscreteValuationRing R'') (_
      : Algebra C.R' R'')
      (_ : Module.Finite C.R' R'') (_ : Algebra.Etale C.R' R'') (_ : Module.FaithfullyFlat C.R'
        R'')
      (a : Spec (CommRingCat.of R'') ⟶ C.Y) (T : Scheme.{u}) (t'' : T ⟶ Spec (CommRingCat.of R''))
      (w₁ w₂ : T ⟶ (C.U : Scheme.{u})) (s : T ⟶ C.P),
      a ≫ C.y = bS C.R' R'' ≫ bS C.R C.R' ∧
      w₁ ≫ C.U.ι ≫ pullback.fst C.y C.y = t'' ≫ a ∧
      w₂ ≫ C.U.ι ≫ pullback.fst C.y C.y = w₁ ≫ C.U.ι ≫ pullback.snd C.y C.y ∧
      s ≫ pullback.fst _ _ ≫ p1 C.y C.R' = w₁ ≫ C.m.1 ∧
      s ≫ pullback.snd _ _ ≫ p1 C.y C.R' = w₂ ≫ C.U.ι ≫ pullback.snd C.y C.y ∧
      s ≫ pullback.fst _ _ ≫ y1 C.y C.R' = t'' ≫ bS C.R' R'' ∧
      t ∈ Set.range s.base := by
  let fst' := pullback.fst (y1 C.y C.R') (y1 C.y C.R'); let snd' := pullback.snd (y1 C.y C.R') (y1
    C.y C.R')
  let K : Type u := C.P.residueField t
  let pt : Spec (CommRingCat.of K) ⟶ C.P := C.P.fromSpecResidueField t
  let x₁ : Spec (CommRingCat.of K) ⟶ Y1 C.y C.R' := pt ≫ fst'
  let v₁ : Spec (CommRingCat.of K) ⟶ Y1 C.y C.R' := pt ≫ snd'
  let xK : Spec (CommRingCat.of K) ⟶ C.Y := x₁ ≫ p1 C.y C.R'
  let vK : Spec (CommRingCat.of K) ⟶ C.Y := v₁ ≫ p1 C.y C.R'
  let c₁ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of C.R') := x₁ ≫ y1 C.y C.R'
  let cK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of C.R) := c₁ ≫ bS C.R C.R'
  have hxK : xK ≫ C.y = cK := by simp only [xK, cK, c₁, Category.assoc, pullback.condition]
  have hv₁c : v₁ ≫ y1 C.y C.R' = c₁ := by simp only [v₁, c₁, x₁, Category.assoc]; rw
    [pullback.condition]
  have hvK : vK ≫ C.y = cK := by
    simp only [vK, cK, Category.assoc, pullback.condition]; have hra1 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hv₁c; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra1); rw [hra1]
  have hxK' : xK = Spec.map ((fst' ≫ p1 C.y C.R').residueFieldMap t) ≫ C.Y.fromSpecResidueField
    ((fst' ≫ p1 C.y C.R') t) := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]; simp only [xK, x₁, pt,
      Category.assoc]
  have hvK' : vK = Spec.map ((snd' ≫ p1 C.y C.R').residueFieldMap t) ≫ C.Y.fromSpecResidueField
    ((snd' ≫ p1 C.y C.R') t) := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]; simp only [vK, v₁, pt,
      Category.assoc]
  let lam := lamSnd C.y cK xK hxK
  let lam' := lamFst C.y cK xK hxK
  let lamv := lamSnd C.y cK vK hvK
  let e₁ := pullback.fst lam (firstMultiplicationChart C.y C.U C.m)
  have : IsOpenImmersion e₁ :=
    MorphismProperty.of_isPullback
      (P := (@IsOpenImmersion : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback lam (firstMultiplicationChart C.y C.U C.m)).flip C.hΦ
  let β := pullback.snd lam (firstMultiplicationChart C.y C.U C.m)
  have hd₁ : Dense (Set.range e₁) := by
    rw [Scheme.Pullback.range_fst]
    exact dense_preimage_of_isPullback (pullback.snd C.y C.y) _ (Spec.map ((fst' ≫ p1 C.y
      C.R').residueFieldMap t))
      xK hxK' (isPullback_lamSnd C.y cK xK hxK) _ (C.hΦ₂ _)
  have hPhi₁ : firstMultiplicationChart C.y C.U C.m ≫ pullback.fst C.y C.y
    = C.U.ι ≫ pullback.fst C.y C.y :=
    pullback.lift_fst _ _ _
  have hPhi₂ : firstMultiplicationChart C.y C.U C.m ≫ pullback.snd C.y C.y = C.m.1 :=
    pullback.lift_snd _ _ _
  have hν₀ : (β ≫ C.U.ι ≫ pullback.snd C.y C.y) ≫ C.y = (e₁ ≫ pullback.snd C.y cK) ≫ cK := by
    calc (β ≫ C.U.ι ≫ pullback.snd C.y C.y) ≫ C.y
      = β ≫ (firstMultiplicationChart C.y C.U C.m ≫ pullback.fst C.y C.y)
      ≫ C.y := by
          rw [hPhi₁]; simp only [Category.assoc, pullback.condition]
      _ = (e₁ ≫ lam) ≫ pullback.fst C.y C.y ≫ C.y := by
          simp only [Category.assoc]; rw [pullback.condition_assoc]
      _ = (e₁ ≫ pullback.snd C.y cK) ≫ cK := by
          simp only [Category.assoc, lam, lamSnd_fst_assoc]
          rw [pullback.condition]
  let ν : pullback lam (firstMultiplicationChart C.y C.U C.m) ⟶ pullback C.y cK :=
    pullback.lift (β ≫ C.U.ι ≫ pullback.snd C.y C.y) (e₁ ≫ pullback.snd C.y cK) hν₀
  have hν₁ : ν ≫ pullback.fst C.y cK = β ≫ C.U.ι ≫ pullback.snd C.y C.y := pullback.lift_fst _ _ _
  have hν₂ : ν ≫ pullback.snd C.y cK = e₁ ≫ pullback.snd C.y cK := pullback.lift_snd _ _ _
  have hνsq : IsPullback ν β lam' (secondMultiplicationChart C.y C.U C.m) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd C.y cK) (v₁₃ := xK) (h₂₂ := pullback.fst C.y
      C.y) ?_ ?_
      (isPullback_lamFst C.y cK xK hxK)
    · rw [hν₂, pullback.lift_fst]
      have h := (IsPullback.of_hasPullback lam (firstMultiplicationChart C.y C.U C.m)).paste_horiz
        (isPullback_lamSnd
        C.y cK xK hxK)
      rwa [hPhi₂] at h
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst]
        change ν ≫ lamFst C.y cK xK hxK ≫ pullback.fst C.y C.y = β ≫ C.m.1
        have hra2 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hν₂; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra2); rw [lamFst_fst, hra2, ← hPhi₂, ← pullback.condition_assoc]
        change e₁ ≫ pullback.snd C.y cK ≫ xK = e₁ ≫ lamSnd C.y cK xK hxK ≫ pullback.snd C.y C.y
        rw [lamSnd_snd]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd]
        change ν ≫ lamFst C.y cK xK hxK ≫ pullback.snd C.y C.y = β ≫ C.U.ι ≫ pullback.snd C.y C.y
        rw [lamFst_snd, hν₁]
  have : IsOpenImmersion ν := MorphismProperty.of_isPullback (P := (@IsOpenImmersion :
    MorphismProperty Scheme.{u})) hνsq.flip C.hΨ
  have hd₂ : Dense ((ν ≫ lamv) ⁻¹' (C.U : Set ↑(pullback C.y C.y))) := by
    have h := dense_preimage_of_isPullback (pullback.snd C.y C.y) _
      (Spec.map ((snd' ≫ p1 C.y C.R').residueFieldMap t)) vK hvK' (isPullback_lamSnd C.y cK vK
        hvK) _ (C.hU₂ _)
    exact h.preimage ν.isOpenMap
  let Zt : (pullback C.y cK).Opens := e₁ ''ᵁ ((ν ≫ lamv) ⁻¹ᵁ C.U)
  have hZt : Dense (Zt : Set ↑(pullback C.y cK)) := DenseRange.dense_image hd₁ e₁.continuous hd₂
  let κ₁ : pullback C.y cK ⟶ Y1 C.y C.R' :=
    pullback.lift (pullback.fst C.y cK) (pullback.snd C.y cK ≫ c₁) (by rw [pullback.condition,
      Category.assoc])
  have hκ₁p : κ₁ ≫ p1 C.y C.R' = pullback.fst C.y cK := pullback.lift_fst _ _ _
  have hκ₁y : κ₁ ≫ y1 C.y C.R' = pullback.snd C.y cK ≫ c₁ := pullback.lift_snd _ _ _
  have hκ₁ : IsPullback κ₁ (pullback.snd C.y cK) (y1 C.y C.R') c₁ := by
    refine IsPullback.of_right (h₁₂ := p1 C.y C.R') (v₁₃ := C.y) (h₂₂ := bS C.R C.R') ?_ hκ₁y
      (IsPullback.of_hasPullback C.y (bS C.R C.R'))
    rw [hκ₁p]
    exact IsPullback.of_hasPullback C.y cK
  let s₀ : Spec (CommRingCat.of C.R') := (fst' ≫ y1 C.y C.R') t
  let k : Spec (CommRingCat.of K) ⟶ Spec ((Spec (CommRingCat.of C.R')).residueField s₀) :=
    Spec.map ((fst' ≫ y1 C.y C.R').residueFieldMap t)
  have hc₁ : c₁ = k ≫ (Spec (CommRingCat.of C.R')).fromSpecResidueField s₀ := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]; simp only [c₁, x₁, pt,
      Category.assoc]
  let fib := (y1 C.y C.R').fiber s₀
  let e : pullback C.y cK ⟶ fib :=
    pullback.lift κ₁ (pullback.snd C.y cK ≫ k) (by rw [hκ₁y, Category.assoc, ← hc₁])
  have heι : e ≫ (y1 C.y C.R').fiberι s₀ = κ₁ := pullback.lift_fst _ _ _
  have he : IsPullback e (pullback.snd C.y cK) ((y1 C.y C.R').fiberToSpecResidueField s₀) k := by
    refine IsPullback.of_right (h₁₂ := (y1 C.y C.R').fiberι s₀) (v₁₃ := y1 C.y C.R')
      (h₂₂ := (Spec (CommRingCat.of C.R')).fromSpecResidueField s₀) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
    rw [heι, ← hc₁]
    exact hκ₁
  have : UniversallyOpen e := MorphismProperty.of_isPullback (P := @UniversallyOpen) he.flip
    inferInstance
  have hV₀ : IsOpen (e.base '' (Zt : Set ↑(pullback C.y cK))) := e.isOpenMap _ Zt.2
  obtain ⟨O, hOo, hOpre⟩ :=
    ((y1 C.y C.R').fiberι s₀).isEmbedding.isInducing.isOpen_iff.mp hV₀
  let OO : (Y1 C.y C.R').Opens := ⟨O, hOo⟩
  have : Nonempty ↑(pullback C.y cK) := ⟨(pullback.lift xK (𝟙 _) (by rw [hxK, Category.id_comp]) :
    Spec (CommRingCat.of K) ⟶ pullback C.y cK) (IsLocalRing.closedPoint K)⟩
  obtain ⟨z₀, hz₀⟩ := hZt.nonempty
  let x : Y1 C.y C.R' := (y1 C.y C.R').fiberι s₀ (e z₀)
  have hx : (y1 C.y C.R') x = IsLocalRing.closedPoint C.R' := by
    have : x ∈ (y1 C.y C.R') ⁻¹' {s₀} := by
      rw [← Scheme.Hom.range_fiberι]; exact ⟨_, rfl⟩
    rw [this]; exact ht
  have hxV : x ∈ OO := by
    change (y1 C.y C.R').fiberι s₀ (e z₀) ∈ O
    rw [← Set.mem_preimage, hOpre]
    exact ⟨z₀, hz₀, rfl⟩
  have : HenselianLocalRing C.R' := C.henselian_R'
  obtain ⟨R'', _, _, _, _, _, _, _, hloc, _, a₁, -, ha₁, hmem⟩ :=
    (open AlgebraicGeometry.Smooth in
      exists_finite_etale_dvr_specMap_comp_eq_apply_closedPoint_mem_of_henselianLocalRing
      (y1 C.y C.R') OO x hx hxV)
  let a₀ : Y1 C.y C.R' := a₁ (IsLocalRing.closedPoint R'')
  have ha₀ : (y1 C.y C.R') a₀ = s₀ := by
    let ptR : Spec (CommRingCat.of R'') := IsLocalRing.closedPoint R''
    change (a₁ ≫ y1 C.y C.R') ptR = s₀
    rw [ha₁]
    have : IsLocalHom (CommRingCat.ofHom (algebraMap C.R' R'')).hom := by rwa
      [CommRingCat.hom_ofHom]
    rw [Spec_closedPoint]
    exact ht.symm
  obtain ⟨f₀, hf₀⟩ : a₀ ∈ Set.range ((y1 C.y C.R').fiberι s₀) := by
    rw [Scheme.Hom.range_fiberι]; exact ha₀
  have hf₀O : f₀ ∈ (y1 C.y C.R').fiberι s₀ ⁻¹' O := by
    rw [Set.mem_preimage, hf₀]; exact hmem
  rw [hOpre] at hf₀O
  obtain ⟨z, hz, hez⟩ := hf₀O
  have hκz : κ₁ z = a₁ (IsLocalRing.closedPoint R'') := by
    rw [← heι, Scheme.Hom.comp_apply, hez, hf₀]
  obtain ⟨μ, hμ₁, hμ₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := κ₁) (g := a₁) z
    (IsLocalRing.closedPoint R'') hκz
  let M := pullback κ₁ a₁
  let L : Type u := M.residueField μ
  let l₀ : Spec (CommRingCat.of L) ⟶ M := M.fromSpecResidueField μ
  let zL : Spec (CommRingCat.of L) ⟶ pullback C.y cK := l₀ ≫ pullback.fst κ₁ a₁
  let lR : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R'') := l₀ ≫ pullback.snd κ₁ a₁
  let lL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) := zL ≫ pullback.snd C.y cK
  have hzL : Set.range zL.base ⊆ (Zt : Set ↑(pullback C.y cK)) := by
    rintro _ ⟨p, rfl⟩
    change (l₀ ≫ pullback.fst κ₁ a₁) p ∈ Zt
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hμ₁]
    exact hz
  have hr : Set.range zL.base ⊆ Set.range e₁.base := hzL.trans (Set.image_subset_range _ _)
  let a₁' := IsOpenImmersion.lift e₁ zL hr
  have ha₁' : a₁' ≫ e₁ = zL := IsOpenImmersion.lift_fac _ _ _
  have hμC.U : ∀ p, (a₁' ≫ ν ≫ lamv) p ∈ C.U := by
    intro p
    obtain ⟨z', hz', hze⟩ := hzL ⟨p, rfl⟩
    rw [← ha₁', Scheme.Hom.comp_apply] at hze
    rw [Scheme.Hom.comp_apply, ← e₁.isOpenEmbedding.injective hze]
    exact hz'
  let μK := a₁' ≫ ν ≫ lamv
  let w₂ : Spec (CommRingCat.of L) ⟶ C.U := IsOpenImmersion.lift C.U.ι μK (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨p, rfl⟩; exact hμC.U p)
  have hw₂ : w₂ ≫ C.U.ι = μK := IsOpenImmersion.lift_fac _ _ _
  let w₁ : Spec (CommRingCat.of L) ⟶ C.U := a₁' ≫ β
  let a : Spec (CommRingCat.of R'') ⟶ C.Y := a₁ ≫ p1 C.y C.R'
  let s : Spec (CommRingCat.of L) ⟶ C.P := lL ≫ pt
  have hβΦ : β ≫ firstMultiplicationChart C.y C.U C.m = e₁ ≫ lam := pullback.condition.symm
  have hMcond : pullback.fst κ₁ a₁ ≫ κ₁ = pullback.snd κ₁ a₁ ≫ a₁ := pullback.condition
  refine ⟨R'', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    a, Spec (CommRingCat.of L), lR, w₁, w₂, s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, Category.assoc]; have hra3 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ ha₁; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra3); rw [pullback.condition, hra3]
  · calc w₁ ≫ C.U.ι ≫ pullback.fst C.y C.y
    = a₁' ≫ β ≫ firstMultiplicationChart C.y C.U C.m ≫ pullback.fst C.y C.y := by
          simp only [w₁, Category.assoc, hPhi₁]
      _ = zL ≫ pullback.fst C.y cK := by have hra4 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hβΦ; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra4); have hra5 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ ha₁'; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra5); rw [hra4, hra5]; simp only [lam,
        lamSnd_fst]
      _ = lR ≫ a := by
          simp only [zL, lR, a, Category.assoc, ← hκ₁p]
          have hra6 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hMcond; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra6); rw [hra6]
  · have hra7 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw₂; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra7); rw [hra7]
    simp only [μK, w₁, Category.assoc, lamv, lamSnd_fst, hν₁]
  · calc s ≫ fst' ≫ p1 C.y C.R' = lL ≫ xK := by simp only [s, lL, xK, x₁, Category.assoc]
      _ = zL ≫ lam ≫ pullback.snd C.y C.y := by simp only [lL, lam, lamSnd_snd, Category.assoc]
      _ = w₁ ≫ C.m.1 := by have hra8 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ ha₁'; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra8); have hra9 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hβΦ; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra9); rw [← hra8, ← hra9, hPhi₂]; simp only [w₁,
        Category.assoc]
  · calc s ≫ snd' ≫ p1 C.y C.R' = lL ≫ vK := by simp only [s, lL, vK, v₁, Category.assoc]
      _ = w₂ ≫ C.U.ι ≫ pullback.snd C.y C.y := by
          have hra10 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw₂; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra10); rw [hra10]
          have hra11 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hν₂; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra11); have hra12 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ ha₁'; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra12); simp only [μK, lL, Category.assoc, lamv, lamSnd_snd, hra11, hra12]
  · calc s ≫ fst' ≫ y1 C.y C.R' = zL ≫ pullback.snd C.y cK ≫ c₁ := by simp only [s, lL, c₁, x₁,
      Category.assoc]
      _ = zL ≫ κ₁ ≫ y1 C.y C.R' := by rw [hκ₁y]
      _ = lR ≫ bS C.R' R'' := by
          simp only [zL, lR, Category.assoc]
          have hra13 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hMcond; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra13); rw [hra13, ha₁]
  · let q : Spec (CommRingCat.of L) := IsLocalRing.closedPoint L
    refine ⟨q, ?_⟩
    change (lL ≫ pt) q = t
    exact (Scheme.Hom.comp_apply lL pt q).trans
      (Scheme.fromSpecResidueField_apply _ _)

def Agree (V : C.P.Opens) (G : (V : Scheme.{u}) ⟶ C.Y') : Prop :=
  ∀ {T : Scheme.{u}} (s : T ⟶ (V : Scheme.{u})) (w : T ⟶ (C.U : Scheme.{u})) (v : T ⟶ Y1 C.y C.R'),
    s ≫ V.ι ≫ pullback.fst _ _ ≫ p1 C.y C.R' = w ≫ C.U.ι ≫ pullback.fst C.y C.y →
    s ≫ V.ι ≫ pullback.snd _ _ ≫ p1 C.y C.R' = w ≫ C.U.ι ≫ pullback.snd C.y C.y →
    v ≫ p1 C.y C.R' = w ≫ C.m.1 →
    v ≫ y1 C.y C.R' = s ≫ V.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R' →
    s ≫ G = v ≫ C.ι.1

theorem G₀_agree : C.Agree C.U₁ C.G₀ := by
  intro T s w v h₁ h₂ h₃ h₄
  rw [G₀, ← Category.assoc]
  congr 1
  have hsw : s ≫ C.πU = w := by
    rw [← cancel_mono C.U.ι]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, πU_fst]; exact h₁
    · rw [Category.assoc, Category.assoc, πU_snd]; exact h₂
  apply pullback.hom_ext
  · have hra14 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hsw; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra14); rw [Category.assoc, m₁_p1, hra14, h₃]
  · rw [Category.assoc, m₁_y1, h₄]

theorem hpiece (t : C.P) : ∃ (V : C.P.Opens) (G : (V : Scheme.{u}) ⟶ C.Y'),
    G ≫ C.y' = V.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R' ∧ C.Agree V G ∧ t ∈ V := by
  by_cases ht : (pullback.fst (y1 C.y C.R') (y1 C.y C.R') ≫ y1 C.y C.R') t =
    IsLocalRing.closedPoint C.R'
  · obtain ⟨R'', _, _, _, _, _, _, _, a, T, t'', w₁, w₂, s, ha, hw₁, hw₂, hs₁, hs₂, hs₃, hts⟩ :=
    C.exists_datum t ht
    obtain ⟨τ, hτ₁, hτ₂⟩ := C.hstat R'' inferInstance inferInstance inferInstance inferInstance
      inferInstance
      inferInstance inferInstance a ha
    obtain ⟨V, G, hagree, hmemV⟩ :=
      NeronModelInfra.exists_opens_forall_range_subset_of_comp_translation_eq_of_etale
        C.y C.U C.m C.hU₁ C.hΦ C.hassoc C.R' C.y' C.ι R'' a ha τ hτ₁ hτ₂
    refine ⟨V, G.1, G.2, fun s w v => hagree s w v, ?_⟩
    obtain ⟨p, rfl⟩ := hts
    exact hmemV t'' w₁ w₂ s hw₁ hw₂ hs₁ hs₂ hs₃ ⟨p, rfl⟩
  · exact ⟨C.U₁, C.G₀, C.G₀_y', C.G₀_agree, C.mem_U₁_of_ne t ht⟩

def PF (V : C.P → C.P.Opens) : Option C.P → Scheme.{u}
  | none => (C.U₁ : Scheme.{u})
  | some t => (V t : Scheme.{u})

def Pj (V : C.P → C.P.Opens) : ∀ o, C.PF V o ⟶ C.P
  | none => C.U₁.ι
  | some t => (V t).ι

def Pg (V : C.P → C.P.Opens) (G : ∀ t, (V t : Scheme.{u}) ⟶ C.Y') : ∀ o, C.PF V o ⟶ C.Y'
  | none => C.G₀
  | some t => G t

scoped instance isOpenImmersion_Pj (V : C.P → C.P.Opens) (o : Option C.P) : IsOpenImmersion
  (C.Pj V o) := by
  cases o with
  | none => exact inferInstanceAs (IsOpenImmersion C.U₁.ι)
  | some t => exact inferInstanceAs (IsOpenImmersion (V t).ι)

theorem exists_G : ∃ G : C.P ⟶ C.Y', C.U₁.ι ≫ G = C.G₀ ∧ G ≫ C.y' = pullback.fst _ _ ≫ y1 C.y
  C.R' := by
  choose V G hGy hGa hmem using C.hpiece
  have hPy : ∀ o, C.Pg V G o ≫ C.y' = C.Pj V o ≫ pullback.fst _ _ ≫ y1 C.y C.R' := by
    rintro (_ | t)
    · exact C.G₀_y'
    · exact hGy t
  have hAg : ∀ o {T : Scheme.{u}} (s : T ⟶ C.PF V o) (w : T ⟶ (C.U : Scheme.{u})) (v : T ⟶ Y1
    C.y C.R'),
      s ≫ C.Pj V o ≫ pullback.fst _ _ ≫ p1 C.y C.R' = w ≫ C.U.ι ≫ pullback.fst C.y C.y →
      s ≫ C.Pj V o ≫ pullback.snd _ _ ≫ p1 C.y C.R' = w ≫ C.U.ι ≫ pullback.snd C.y C.y →
      v ≫ p1 C.y C.R' = w ≫ C.m.1 →
      v ≫ y1 C.y C.R' = s ≫ C.Pj V o ≫ pullback.fst _ _ ≫ y1 C.y C.R' →
      s ≫ C.Pg V G o = v ≫ C.ι.1 := by
    rintro (_ | t)
    · exact fun s w v => C.G₀_agree s w v
    · exact fun s w v => hGa t s w v
  obtain ⟨GG, hGG, hGGy⟩ := exists_glue_of_isOpenImmersion (pullback.fst _ _ ≫ y1 C.y C.R') C.y'
    (C.PF V) (C.Pj V)
    (fun t => ⟨some t, ⟨t, hmem t⟩, Scheme.Opens.ι_apply _ _⟩) (C.Pg V G) hPy
    (fun o o' => by
      refine ⟨(C.U₁ : Set C.P), C.U₁.2, ?_, ?_⟩
      · rw [C.dense_U₁.closure_eq]; exact Set.subset_univ _
      · intro T t₁ t₂ h hW
        have hr : Set.range (t₁ ≫ C.Pj V o ≫ pi1 C.y C.R').base ⊆ Set.range C.U.ι.base := by
          rw [Scheme.Opens.range_ι]
          rintro _ ⟨p, rfl⟩
          rw [← Category.assoc, Scheme.Hom.comp_apply]
          exact hW ⟨p, rfl⟩
        let w := IsOpenImmersion.lift C.U.ι _ hr
        have hw : w ≫ C.U.ι = t₁ ≫ C.Pj V o ≫ pi1 C.y C.R' := IsOpenImmersion.lift_fac _ _ _
        have hv : (w ≫ C.m.1) ≫ C.y = (t₁ ≫ C.Pj V o ≫ pullback.fst _ _ ≫ y1 C.y C.R') ≫ bS C.R
          C.R' := by
          have hra15 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra15); rw [Category.assoc, C.m.2, hra15]
          simp only [Category.assoc, pi1_fst_assoc]
          rw [pullback.condition]
        let v : T ⟶ Y1 C.y C.R' := pullback.lift _ _ hv
        have e₁ := hAg o t₁ w v (by have hra16 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra16); rw [hra16, pi1_fst]) (by have hra17 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra17); rw [hra17, pi1_snd])
          (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
        have e₂ := hAg o' t₂ w v (by have hra18 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra18); have hra19 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra19); rw [hra18, pi1_fst, hra19])
          (by have hra20 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ hw; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra20); have hra21 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra21); rw [hra20, pi1_snd, hra21]) (pullback.lift_fst _ _ _)
          (by have hra22 := @Mathlib.Tactic.Reassoc.eq_whisker' _ _ _ _ _ _ h; (try simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp] at hra22); rw [pullback.lift_snd, hra22])
        rw [e₁, e₂])
  exact ⟨GG, hGG none, hGGy⟩

theorem exists_extension :
    ∃ (D : (pullback C.y' C.y').Opens) (hle : C.U' ≤ D)
      (M : SchemeHomOver (D.ι ≫ pullback.fst C.y' C.y' ≫ C.y') C.y'),
      (pullback C.y' C.y').homOfLE hle ≫ M.1 = C.m'.1 ∧
      ∀ q : ↑(pullback C.y' C.y'), (pullback.fst C.y' C.y').base q ∈ Set.range C.ι.1.base →
        (pullback.snd C.y' C.y').base q ∈ Set.range C.ι.1.base → q ∈ D := by
  obtain ⟨G, hGU, hGy⟩ := C.exists_G
  let ιι : C.P ⟶ pullback C.y' C.y' :=
    pullback.map _ _ _ _ C.ι.1 C.ι.1 (𝟙 _) (by rw [Category.comp_id, C.ι.2]) (by rw
      [Category.comp_id, C.ι.2])
  have hιι₁ : ιι ≫ pullback.fst C.y' C.y' = pullback.fst _ _ ≫ C.ι.1 := pullback.lift_fst _ _ _
  have hιι₂ : ιι ≫ pullback.snd C.y' C.y' = pullback.snd _ _ ≫ C.ι.1 := pullback.lift_snd _ _ _
  have : IsReduced (pullback C.y' C.y') :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (pullback.fst C.y'
      C.y' ≫ C.y')
  let D : (pullback C.y' C.y').Opens := C.U' ⊔ ιι.opensRange
  have hU'D : C.U' ≤ D := le_sup_left
  have : IsReduced (D : Scheme.{u}) := isReduced_of_isOpenImmersion D.ι
  let F : Bool → Scheme.{u} := fun b => bif b then (C.U' : Scheme.{u}) else C.P
  have hr₂ : Set.range ιι.base ⊆ Set.range D.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact fun q hq => Or.inr hq
  let j₂ : C.P ⟶ D := IsOpenImmersion.lift D.ι ιι hr₂
  have hj₂ : j₂ ≫ D.ι = ιι := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion j₂ := by
    have : IsOpenImmersion (j₂ ≫ D.ι) := by rw [hj₂]; infer_instance
    exact IsOpenImmersion.of_comp j₂ D.ι
  let j : ∀ b, F b ⟶ D := fun b =>
    match b with
    | true => (pullback C.y' C.y').homOfLE hU'D
    | false => j₂
  have : ∀ b, IsOpenImmersion (j b) := by
    rintro (_ | _)
    · exact inferInstanceAs (IsOpenImmersion j₂)
    · exact inferInstanceAs (IsOpenImmersion ((pullback C.y' C.y').homOfLE hU'D))
  let g : ∀ b, F b ⟶ C.Y' := fun b =>
    match b with
    | true => C.m'.1
    | false => G
  have hcovt : ∀ x : D, x.1 ∈ C.U' → x ∈ Set.range ((pullback C.y' C.y').homOfLE hU'D).base := by
    intro x hx
    refine ⟨⟨x.1, hx⟩, ?_⟩
    exact Scheme.homOfLE_apply' hU'D x.1 hx
  have hcovf : ∀ x : D, x.1 ∈ Set.range ιι.base → x ∈ Set.range j₂.base := by
    rintro x ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply D.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hj₂, Scheme.Opens.ι_apply, hq]
  have hcov : ∀ x : D, ∃ b, x ∈ Set.range (j b).base := by
    rintro ⟨x, hx | hx⟩
    · exact ⟨true, hcovt _ hx⟩
    · exact ⟨false, hcovf _ hx⟩
  let W : Set D := D.ι.base ⁻¹' (ιι.base '' (C.U₁ : Set C.P))
  have hWo : IsOpen W := (ιι.isOpenMap _ C.U₁.2).preimage D.ι.continuous
  have hWcl : Set.range j₂.base ⊆ closure W := by
    rintro _ ⟨q, rfl⟩
    have h1 : Set.range ιι.base ⊆ closure (ιι.base '' (C.U₁ : Set C.P)) := by
      rw [← Set.image_univ, ← C.dense_U₁.closure_eq]
      exact image_closure_subset_closure_image ιι.continuous
    have h2 : D.ι (j₂ q) ∈ closure (ιι.base '' (C.U₁ : Set C.P)) := by
      rw [← Scheme.Hom.comp_apply, hj₂]
      exact h1 ⟨q, rfl⟩
    change j₂ q ∈ closure (D.ι.base ⁻¹' _)
    rw [← D.ι.isOpenMap.preimage_closure_eq_closure_preimage D.ι.continuous]
    exact h2
  have hagree : ∀ {T : Scheme.{u}} (t₁ : T ⟶ C.U') (t₂ : T ⟶ C.P),
      t₁ ≫ (pullback C.y' C.y').homOfLE hU'D = t₂ ≫ j₂ →
      Set.range (t₁ ≫ (pullback C.y' C.y').homOfLE hU'D).base ⊆ W → t₁ ≫ C.m'.1 = t₂ ≫ G := by
    intro T t₁ t₂ h hW
    have hr : Set.range t₂.base ⊆ Set.range C.U₁.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      have hp : D.ι ((t₁ ≫ (pullback C.y' C.y').homOfLE hU'D) p) ∈ ιι.base '' (C.U₁ : Set C.P) :=
        hW ⟨p, rfl⟩
      rw [h, ← Scheme.Hom.comp_apply, Category.assoc, hj₂, Scheme.Hom.comp_apply] at hp
      obtain ⟨z, hz, hzq⟩ := hp
      rwa [← ιι.isOpenEmbedding.injective hzq]
    let wU := IsOpenImmersion.lift C.U₁.ι t₂ hr
    have hwU : wU ≫ C.U₁.ι = t₂ := IsOpenImmersion.lift_fac _ _ _
    let t' : T ⟶ Spec (CommRingCat.of C.R') := wU ≫ C.U₁.ι ≫ pullback.fst _ _ ≫ y1 C.y C.R'
    have ht' : t' = wU ≫ C.U₁.ι ≫ pullback.snd _ _ ≫ y1 C.y C.R' := by
      simp only [t', pullback.condition]
    let w : SchemeHomOver (t' ≫ bS C.R C.R') (C.U.ι ≫ pullback.fst C.y C.y ≫ C.y) :=
      ⟨wU ≫ C.πU, by
        rw [Category.assoc, πU_fst_assoc, pullback.condition (f := C.y) (g := bS C.R C.R')]
        simp only [t', Category.assoc]⟩
    have ha : (w.1 ≫ C.U.ι ≫ pullback.fst C.y C.y) ≫ C.y = t' ≫ bS C.R C.R' := by
      simpa only [Category.assoc] using w.2
    have hb : (w.1 ≫ C.U.ι ≫ pullback.snd C.y C.y) ≫ C.y = t' ≫ bS C.R C.R' := by
      have e : (w.1 ≫ C.U.ι ≫ pullback.snd C.y C.y) ≫ C.y = (w.1 ≫ C.U.ι ≫ pullback.fst C.y C.y)
        ≫ C.y := by
        simp only [Category.assoc, pullback.condition]
      exact e.trans ha
    have hc : (w.1 ≫ C.m.1) ≫ C.y = t' ≫ bS C.R C.R' := by
      rw [Category.assoc, C.m.2]; exact ha
    obtain ⟨w', hw'₁, hw'₂, hw'₃⟩ := C.hext t' w ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ rfl rfl rfl
    rw [RelativeGroupLaw.baseChangePointOfBase_coe] at hw'₁ hw'₂ hw'₃
    have e₁ : pullback.lift (w.1 ≫ C.U.ι ≫ pullback.fst C.y C.y) t' ha = wU ≫ C.U₁.ι ≫
      pullback.fst _ _ := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        change (wU ≫ C.πU) ≫ C.U.ι ≫ pullback.fst C.y C.y = (wU ≫ C.U₁.ι ≫ pullback.fst _ _) ≫ p1
          C.y C.R'
        simp only [Category.assoc, πU_fst]
      · rw [pullback.lift_snd]; simp only [Category.assoc, t']
    have e₂ : pullback.lift (w.1 ≫ C.U.ι ≫ pullback.snd C.y C.y) t' hb = wU ≫ C.U₁.ι ≫
      pullback.snd _ _ := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        change (wU ≫ C.πU) ≫ C.U.ι ≫ pullback.snd C.y C.y = (wU ≫ C.U₁.ι ≫ pullback.snd _ _) ≫ p1
          C.y C.R'
        simp only [Category.assoc, πU_snd]
      · rw [pullback.lift_snd, ht']; simp only [Category.assoc]
    have e₃ : pullback.lift (w.1 ≫ C.m.1) t' hc = wU ≫ C.m₁ := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        change (wU ≫ C.πU) ≫ C.m.1 = (wU ≫ C.m₁) ≫ p1 C.y C.R'
        simp only [Category.assoc, m₁_p1]
      · rw [pullback.lift_snd, Category.assoc, m₁_y1]
    have ht₁ : t₁ = w'.1 := by
      rw [← cancel_mono C.U'.ι]
      have h' : t₁ ≫ C.U'.ι = t₂ ≫ ιι := by
        rw [← hj₂, ← Category.assoc, ← h, Category.assoc, Scheme.homOfLE_ι]
      rw [h', ← hwU]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hιι₁, Category.assoc, hw'₁, e₁, Category.assoc,
        Category.assoc]
      · rw [Category.assoc, Category.assoc, hιι₂, Category.assoc, hw'₂, e₂, Category.assoc,
        Category.assoc]
    rw [ht₁, hw'₃, e₃, ← hwU, Category.assoc, Category.assoc, hGU, G₀]
  have hdiag : ∀ b, ∃ W : Set D, IsOpen W ∧ Set.range (j b).base ∩ Set.range (j b).base ⊆
    closure W ∧
      ∀ {T : Scheme.{u}} (t₁ t₂ : T ⟶ F b), t₁ ≫ j b = t₂ ≫ j b → Set.range (t₁ ≫ j b).base ⊆ W →
        t₁ ≫ g b = t₂ ≫ g b := by
    intro b
    refine ⟨Set.univ, isOpen_univ, by rw [closure_univ]; exact Set.subset_univ _, ?_⟩
    intro T t₁ t₂ h _
    rw [(cancel_mono (j b)).mp h]
  obtain ⟨M, hM, hMy⟩ := exists_glue_of_isOpenImmersion (D.ι ≫ pullback.fst C.y' C.y' ≫ C.y')
    C.y' F j hcov g
    (by
      rintro (_ | _)
      · change G ≫ C.y' = j₂ ≫ D.ι ≫ pullback.fst C.y' C.y' ≫ C.y'
        rw [hGy, ← Category.assoc j₂, hj₂, ← Category.assoc, hιι₁, Category.assoc, C.ι.2]
      · change C.m'.1 ≫ C.y' = (pullback C.y' C.y').homOfLE hU'D ≫ D.ι ≫ pullback.fst C.y' C.y'
        ≫ C.y'
        rw [C.m'.2, Scheme.homOfLE_ι_assoc])
    (by
      rintro (_ | _) (_ | _)
      · exact hdiag false
      · refine ⟨W, hWo, Set.inter_subset_left.trans hWcl, fun t₁ t₂ h hW => ?_⟩
        have hW' : Set.range (t₂ ≫ j true).base ⊆ W := by rwa [h] at hW
        exact (hagree t₂ t₁ h.symm hW').symm
      · exact ⟨W, hWo, Set.inter_subset_right.trans hWcl, fun t₁ t₂ h hW => hagree t₁ t₂ h hW⟩
      · exact hdiag true)
  refine ⟨D, hU'D, ⟨M, hMy⟩, hM true, ?_⟩
  rintro q ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  refine Or.inr ?_
  change q ∈ Set.range ιι.base
  rw [Scheme.Pullback.range_map]
  exact ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩

end Cx

end TranslationDomains

end

end AbelianVarieties.NOSProofs.EtaleTranslationDomains

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology
open AbelianVarieties.NOSProofs.EtaleTranslationDomains

universe u

theorem exists_opens_forall_mem_of_mem_range_of_forall_exists_translation_of_henselianLocalRing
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
    (_hΦ₁ : ∀ x : Y,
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
    (_hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback
        y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (_hΨ₂ : ∀ x : Y,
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
    (hUK : ∀ q : ↑(pullback y y), (pullback.fst y y ≫ y).base q ≠ IsLocalRing.closedPoint R → q
      ∈ U)
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [Module.Finite R R'] [Algebra.Etale R R'] [Module.FaithfullyFlat R R']
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R'))
    [Smooth y'] [IsSeparated y'] [LocallyOfFiniteType y'] [QuasiCompact y']
    (ι : SchemeHomOver (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R')))) y')
      [IsOpenImmersion ι.1]
    (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')
    (hU'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y'))))
    (hU'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y'))))
    (hΦ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)))
    (hΦ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base)))
    (hΦ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.1
            ((Category.assoc _ _ _).trans m'.2.symm)).base)))
    (hΨ' : IsOpenImmersion
      (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ'₁ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ'₂ : ∀ x : Y',
      Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.1 (U'.ι ≫ pullback.snd y' y')
            (m'.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
        (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
      u.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫ U'.ι ≫ pullback.fst y' y' →
      p.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ m'.1 → p.1 ≫ U'.ι ≫ pullback.snd y' y' = v.1 ≫
        U'.ι ≫ pullback.snd y' y' →
      q.1 ≫ U'.ι ≫ pullback.fst y' y' = u.1 ≫ U'.ι ≫ pullback.fst y' y' → q.1 ≫ U'.ι ≫
        pullback.snd y' y' = v.1 ≫ m'.1 →
      p.1 ≫ m'.1 = q.1 ≫ m'.1)
    (hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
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
          (algebraMap R R'))) c).1 ≫ ι.1)
    (hstat : ∀ (R'' : Type u) (_ : CommRing R'') (_ : IsDomain R'') (_ : IsDiscreteValuationRing
      R'')
        (_ : Algebra R' R'') (_ : Module.Finite R' R'') (_ : Algebra.Etale R' R'') (_ :
          Module.FaithfullyFlat R' R'')
        (a : Spec (CommRingCat.of R'') ⟶ Y),
      a ≫ y = (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap R R'))) →
      ∃ τ : pullback y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map
        (CommRingCat.ofHom (algebraMap R R')))) ⟶ pullback y' (Spec.map (CommRingCat.ofHom
          (algebraMap R' R''))),
        τ ≫ pullback.snd y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = pullback.snd y
          ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom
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
          v ≫ pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap R R'))) = x ≫ pullback.snd
            y ((Spec.map (CommRingCat.ofHom (algebraMap R' R''))) ≫ (Spec.map (CommRingCat.ofHom
              (algebraMap R R')))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) →
          x ≫ τ ≫ pullback.fst y' (Spec.map (CommRingCat.ofHom (algebraMap R' R''))) = v ≫ ι.1) :
    ∃ (U'' : (pullback y' y').Opens) (hle : U' ≤ U'')
      (m'' : SchemeHomOver (U''.ι ≫ pullback.fst y' y' ≫ y') y'),
      (pullback y' y').homOfLE hle ≫ m''.1 = m'.1 ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U'' : Set ↑(pullback y' y')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U'' : Set ↑(pullback y' y')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') (U''.ι ≫ pullback.fst y' y') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U''.ι ≫ pullback.fst y' y') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U''.ι ≫ pullback.fst y' y') m''.1
            ((Category.assoc _ _ _).trans m''.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') m''.1 (U''.ι ≫ pullback.snd y' y')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m''.1 (U''.ι ≫ pullback.snd y' y')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m''.1 (U''.ι ≫ pullback.snd y' y')
            (m''.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
          (u v p q : SchemeHomOver t (U''.ι ≫ pullback.fst y' y' ≫ y')),
        u.1 ≫ U''.ι ≫ pullback.snd y' y' = v.1 ≫ U''.ι ≫ pullback.fst y' y' →
        p.1 ≫ U''.ι ≫ pullback.fst y' y' = u.1 ≫ m''.1 →
        p.1 ≫ U''.ι ≫ pullback.snd y' y' = v.1 ≫ U''.ι ≫ pullback.snd y' y' →
        q.1 ≫ U''.ι ≫ pullback.fst y' y' = u.1 ≫ U''.ι ≫ pullback.fst y' y' →
        q.1 ≫ U''.ι ≫ pullback.snd y' y' = v.1 ≫ m''.1 →
        p.1 ≫ m''.1 = q.1 ≫ m''.1) ∧
      (∀ q : ↑(pullback y' y'), (pullback.fst y' y').base q ∈ Set.range ι.1.base →
        (pullback.snd y' y').base q ∈ Set.range ι.1.base → q ∈ U'') := by
  let C : TranslationDomains.Cx.{u} :=
    { R := R, Y := Y, y := y, U := U, m := m, hU₁ := hU₁, hU₂ := hU₂, hΦ := hΦ, hΦ₂ := hΦ₂, hΨ
      := hΨ,
      hassoc := hassoc, hUK := hUK, R' := R', Y' := Y', y' := y', ι := ι, U' := U', m' := m',
        hext := hext,
      hstat := hstat }
  obtain ⟨D, hle, M, hM, hsq⟩ := C.exists_extension
  have h :=
    isOpenImmersion_lift_and_forall_comp_eq_of_homOfLE_comp_eq_of_forall_dense_preimage_fibre
      y' U' m' hU'₁ hU'₂ hΦ' hΦ'₁ hΦ'₂ hΨ' hΨ'₁ hΨ'₂ hassoc' D hle M hM
  exact ⟨D, hle, M, hM, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, hsq⟩

end NeronModelInfra

namespace AbelianVarieties.NOSProofs.EtaleTranslationDomains
end AbelianVarieties.NOSProofs.EtaleTranslationDomains
end

end Src_DotTwoNeronPort124Part1

section Src_DotTwoNeronPort168

section

namespace AbelianVarieties.NOSProofs.RestrictionFrames

open CategoryTheory
open Opposite
open AlgebraicGeometry

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace Restriction

variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)

lemma bij (W : X.Opens) (hW : W ≤ U) :
    Function.Bijective (fun s : Γ(M, W) => pullbackLocalSection U.ι s) :=
  bijective_unit_app_of_le_opensRange U.ι M W (hW.trans (Scheme.Opens.opensRange_ι U).ge)

lemma app_bij (W : X.Opens) (hW : W ≤ U) : Function.Bijective (fun g : Γ(X, W) => U.ι.app W g) := by
  have : IsIso (U.ι.app W) :=
    Scheme.Hom.isIso_app U.ι W (hW.trans (Scheme.Opens.opensRange_ι U).ge)
  exact ConcreteCategory.bijective_of_isIso (U.ι.app W)

end AlgebraicGeometry.Scheme.Modules.Restriction

end AbelianVarieties.NOSProofs.RestrictionFrames

open CategoryTheory Opposite AlgebraicGeometry
open AbelianVarieties.NOSProofs.RestrictionFrames.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

theorem bijective_pullbackLocalSection_opensInclusion_and_isFrameOn_iff {X : Scheme.{u}} (M :
    X.Modules) (U : X.Opens) :
    Function.Bijective (fun s : Γ(M, U) => Scheme.Modules.pullbackLocalSection U.ι s) ∧
      ∀ s : Γ(M, U), Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection U.ι s) ⊤ ↔
        Scheme.Modules.IsFrameOn s U := by
  refine ⟨Restriction.bij M U U le_rfl, fun s => ⟨fun h => ?_, fun h => ?_⟩⟩
  · intro W hWU _
    have hle : U.ι ⁻¹ᵁ W ≤ U.ι ⁻¹ᵁ U := fun _ hx => hWU hx
    have h1 : Function.Bijective fun g' : Γ(↑U, U.ι ⁻¹ᵁ W) =>
        g' • Scheme.Modules.pullbackLocalSection U.ι (M.presheaf.map (homOfLE hWU).op s) := by
      have h0 := h hle le_top
      rw [Scheme.Modules.map_homOfLE_pullbackLocalSection U.ι hWU s] at h0
      exact h0
    have h2 : (fun g : Γ(X, W) => Scheme.Modules.pullbackLocalSection U.ι (g • M.presheaf.map
        (homOfLE hWU).op s)) =
        (fun g' : Γ(↑U, U.ι ⁻¹ᵁ W) => g' • Scheme.Modules.pullbackLocalSection U.ι (M.presheaf.map
            (homOfLE hWU).op s)) ∘
          (fun g : Γ(X, W) => U.ι.app W g) := by
      funext g
      simp only [Function.comp_apply, Scheme.Modules.pullbackLocalSection_smul]
    have h3 : Function.Bijective
        (fun g : Γ(X, W) => Scheme.Modules.pullbackLocalSection U.ι (g • M.presheaf.map (homOfLE
            hWU).op s)) := by
      rw [h2]; exact h1.comp (Restriction.app_bij U W hWU)
    exact (Function.Bijective.of_comp_iff' (Restriction.bij M U W hWU)
      (fun g : Γ(X, W) => g • M.presheaf.map (homOfLE hWU).op s)).1 h3
  · exact Scheme.Modules.IsFrameOn.of_inf ((h.pullbackLocalSection U.ι).mono inf_le_right)

end AlgebraicGeometry.Scheme.Modules

end

section

namespace AbelianVarieties.NOSProofs.AffineGluing

open CategoryTheory Opposite AlgebraicGeometry

universe u

open TopologicalSpace

namespace AffineSections

theorem map_map {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens} (f : V ⟶ U) (g : W ⟶ V) (k : W ⟶
    U)
    (x : Γ(M, U)) : M.presheaf.map g.op (M.presheaf.map f.op x) = M.presheaf.map k.op x := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  congr 2

theorem sec_ext {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (Wi : ι → X.Opens) (V : X.Opens)
    (hle : ∀ i, Wi i ≤ V) (hcover : ∀ x ∈ V, ∃ i, x ∈ Wi i) (s t : Γ(M, V))
    (h : ∀ i, M.presheaf.map (homOfLE (hle i)).op s = M.presheaf.map (homOfLE (hle i)).op t) : s =
        t :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, Scheme.Modules.isSheaf M⟩ Wi V (fun i => homOfLE (hle
      i))
    (fun x hx => by obtain ⟨i, hi⟩ := hcover x hx; exact Opens.mem_iSup.mpr ⟨i, hi⟩) s t h

theorem sec_ext_affine {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) (s t : Γ(M, V))
    (h : ∀ (U : X.affineOpens) (hU : (U : X.Opens) ≤ V),
      M.presheaf.map (homOfLE hU).op s = M.presheaf.map (homOfLE hU).op t) : s = t := by
  refine sec_ext M (fun i : {U : X.affineOpens // (U : X.Opens) ≤ V} => (i.1 : X.Opens)) V
    (fun i => i.2) ?_ s t (fun i => h i.1 i.2)
  intro x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
  exact ⟨⟨⟨U, hU⟩, hUV⟩, hxU⟩

end AffineSections

end AffineGluing
end NOSProofs
end AbelianVarieties
end

noncomputable section
namespace AbelianVarieties.NOSProofs.AffineGluing
open CategoryTheory Opposite AlgebraicGeometry
universe u
open TopologicalSpace
theorem s4root_AlgebraicGeometry_Scheme_Modules_existsUnique_forall_map_eq_of_forall_affineOpens
    {X : Scheme.{u}} (M : X.Modules) (W : X.Opens)
    (s : ∀ U : X.affineOpens, (U : X.Opens) ≤ W → Γ(M, U))
    (hs : ∀ (U V : X.affineOpens) (hU : (U : X.Opens) ≤ W) (hVU : (V : X.Opens) ≤ U),
      M.presheaf.map (homOfLE hVU).op (s U hU) = s V (hVU.trans hU)) :
    ∃! t : Γ(M, W), ∀ (U : X.affineOpens) (hU : (U : X.Opens) ≤ W),
      M.presheaf.map (homOfLE hU).op t = s U hU := by
  let ι : Type u := {U : X.affineOpens // (U : X.Opens) ≤ W}
  let Ui : ι → X.Opens := fun i => (i.1 : X.Opens)
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, Scheme.Modules.isSheaf M⟩
  have hcover : W ≤ iSup Ui := by
    intro x hx
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
    exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUW⟩, hxU⟩
  let sf : ∀ i : ι, Γ(M, Ui i) := fun i => s i.1 i.2
  have hcompat : TopCat.Presheaf.IsCompatible M.presheaf Ui sf := by
    intro i j
    apply AffineSections.sec_ext_affine
    intro V hV
    rw [AffineSections.map_map M _ _ (homOfLE (hV.trans inf_le_left)),
      AffineSections.map_map M _ _ (homOfLE (hV.trans inf_le_right))]
    change M.presheaf.map (homOfLE _).op (s i.1 i.2) = M.presheaf.map (homOfLE _).op (s j.1 j.2)
    rw [hs i.1 V i.2 (hV.trans inf_le_left), hs j.1 V j.2 (hV.trans inf_le_right)]
  obtain ⟨t, ht, huniq⟩ :=
    F.existsUnique_gluing' Ui W (fun i => homOfLE i.2) hcover sf hcompat
  refine ⟨t, fun U hU => ht ⟨U, hU⟩, fun t' ht' => huniq t' (fun i => ht' i.1 i.2)⟩

end AbelianVarieties.NOSProofs.AffineGluing

alias AlgebraicGeometry.Scheme.Modules.existsUnique_forall_map_eq_of_forall_affineOpens := AbelianVarieties.NOSProofs.AffineGluing.s4root_AlgebraicGeometry_Scheme_Modules_existsUnique_forall_map_eq_of_forall_affineOpens

end

section

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules
  (freeIsoPiPow)

namespace AbelianVarieties.NOSProofs.FreeFrames

universe u

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite
open TopologicalSpace

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
namespace AlgebraicGeometry
namespace Scheme
namespace Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_nonempty_pullback_iso_unit.AlgebraicGeometry.Scheme.Modules

open scoped
  AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsLocallyFreeOfRank_exists_basis.PresheafOfModules

local instance s4TSPM168 {X : Scheme.{u}} (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Modules.tensorSectionsPresheafModule P U

variable {X : Scheme.{u}}

lemma isIso_of_bijective_app (W : X.Opens) {P Q : ((W : X.Opens) : Scheme.{u}).Modules} (ψ : P ⟶ Q)
    (hb : ∀ W' : (((W : X.Opens) : Scheme.{u}).Opens)ᵒᵖ, Function.Bijective (ψ.val.app W')) :
    IsIso ψ := by
  have h₂ : IsIso ((PresheafOfModules.toPresheaf _).map ((SheafOfModules.forget _).map ψ)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro W'
    have : IsIso ((CategoryTheory.forget Ab).map
        (((PresheafOfModules.toPresheaf _).map ((SheafOfModules.forget _).map ψ)).app W')) :=
      (isIso_iff_bijective _).2 (hb W')
    exact isIso_of_reflects_iso _ (CategoryTheory.forget Ab)
  have : IsIso ((SheafOfModules.forget _).map ψ) :=
    isIso_of_reflects_iso ((SheafOfModules.forget _).map ψ) (PresheafOfModules.toPresheaf _)
  exact (SheafOfModules.fullyFaithfulForget _).isIso_of_isIso_map ψ

section sumSmul

variable (N : X.Modules) (W : X.Opens) {n : ℕ} (τ : Fin n → Γ(N, W))

def sumSmulHom : piPow ((W : X.Opens) : Scheme.{u}) n ⟶
    (AlgebraicGeometry.Scheme.Modules.FrameBridge.restrictFunctor' W).obj N :=
  ⟨{ app := fun W' => by
       change ModuleCat.of Γ(X, W.ι ''ᵁ W'.unop) (Fin n → Γ(X, W.ι ''ᵁ W'.unop)) ⟶
         ModuleCat.of Γ(X, W.ι ''ᵁ W'.unop) Γ(N, W.ι ''ᵁ W'.unop)
       exact ModuleCat.ofHom
        { toFun := fun g : (Fin n → Γ((W : X.Opens), W'.unop)) =>
            (∑ i, FrameBridge.secX W W'.unop (g i) • N.presheaf.map (homOfLE (FrameBridge.image_le W
                W'.unop)).op (τ i) :
              Γ(N, W.ι ''ᵁ W'.unop))
          map_add' := fun g g' => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => add_smul (FrameBridge.secX W W'.unop (g i))
              (FrameBridge.secX W W'.unop (g' i)) _
          map_smul' := fun r g => by
            rw [RingHom.id_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_smul (FrameBridge.secX W W'.unop r)
              (FrameBridge.secX W W'.unop (g i)) _ }
     naturality := fun {W' W''} i => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro g
       change (∑ k, FrameBridge.secX W W''.unop (X.presheaf.map (W.ι.opensFunctor.map i.unop).op
              (FrameBridge.secX W W'.unop (g k))) •
           N.presheaf.map (homOfLE (FrameBridge.image_le W W''.unop)).op (τ k)) =
         N.presheaf.map (W.ι.opensFunctor.map i.unop).op
           (∑ k, FrameBridge.secX W W'.unop (g k) • N.presheaf.map (homOfLE (FrameBridge.image_le W
               W'.unop)).op (τ k))
       rw [map_sum]
       refine Finset.sum_congr rfl fun k _ => ?_
       rw [Scheme.Modules.map_smul]
       congr 1
       change _ = (N.presheaf.map _ ≫ N.presheaf.map _) (τ k)
       rw [← N.presheaf.map_comp]
       rfl }⟩

lemma sumSmulHom_app_apply (W' : (((W : X.Opens) : Scheme.{u}).Opens)ᵒᵖ) (g : Fin n → Γ((W :
    X.Opens), W'.unop)) :
    (sumSmulHom N W τ).val.app W' (show (piPow ((W : X.Opens) : Scheme.{u}) n).val.obj W' from g) =
      ∑ i, FrameBridge.secX W W'.unop (g i) • N.presheaf.map (homOfLE (FrameBridge.image_le W
          W'.unop)).op (τ i) := rfl

end sumSmul

theorem nonempty_pullback_iso_free_of_forall_exists_basis'
    {n : ℕ} (M : X.Modules) (U : X.Opens) (e : Fin n → Γ(M, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U),
      ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))) :=
        by
  have : IsIso (sumSmulHom M U e) := by
    apply isIso_of_bijective_app
    intro W'
    obtain ⟨b, hb⟩ := he (U.ι ''ᵁ W'.unop) (FrameBridge.image_le U W'.unop)
    have hfun : (fun g : (Fin n → Γ((U : X.Opens), W'.unop)) =>
        ((sumSmulHom M U e).val.app W' (show (piPow ((U : X.Opens) : Scheme.{u}) n).val.obj W' from
            g) :
          Γ(M, U.ι ''ᵁ W'.unop))) = fun g => b.equivFun.symm g := by
      funext g
      rw [sumSmulHom_app_apply]
      let g' : Fin n → Γ(X, U.ι ''ᵁ W'.unop) := g
      calc
        _ = ∑ i, g' i • b i := Finset.sum_congr rfl fun i _ => by rw [hb i]
        _ = b.equivFun.symm g' := (Module.Basis.equivFun_symm_apply b g').symm
    exact (show Function.Bijective (fun g : (Fin n → Γ((U : X.Opens), W'.unop)) =>
        ((sumSmulHom M U e).val.app W' (show (piPow ((U : X.Opens) : Scheme.{u}) n).val.obj W' from
            g) :
          Γ(M, U.ι ''ᵁ W'.unop))) from hfun ▸ b.equivFun.symm.bijective)
  exact ⟨((AlgebraicGeometry.Scheme.Modules.FrameBridge.restrictFunctor'IsoPullback
      U).symm.app M) ≪≫ (asIso (sumSmulHom M U e)).symm ≪≫
    (freeIsoPiPow ((U : X.Opens) : Scheme.{u}) n).symm⟩

end AlgebraicGeometry.Scheme.Modules

end

end FreeFrames
end NOSProofs
end AbelianVarieties
end

noncomputable section
open AlgebraicGeometry
namespace AbelianVarieties.NOSProofs.FreeFrames
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsLocallyFreeOfRank_exists_basis.AlgebraicGeometry.Scheme.Modules
  (freeIsoPiPow)
universe u
open CategoryTheory
open CategoryTheory.Limits
open Opposite
open TopologicalSpace
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.FreeFrames
theorem s4root_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_iso_free_of_forall_exists_basis
    {X : Scheme.{u}} {n : ℕ} (M : X.Modules) (U : X.Opens) (e : Fin n → Γ(M, U))
    (he : ∀ (W : X.Opens) (hW : W ≤ U),
      ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))) :=
  AlgebraicGeometry.Scheme.Modules.nonempty_pullback_iso_free_of_forall_exists_basis' M U e he

end AbelianVarieties.NOSProofs.FreeFrames

alias AlgebraicGeometry.Scheme.Modules.nonempty_pullback_iso_free_of_forall_exists_basis := AbelianVarieties.NOSProofs.FreeFrames.s4root_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_iso_free_of_forall_exists_basis

end

section

namespace AbelianVarieties.NOSProofs.DifferentialFrames

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v

noncomputable local instance s4KPM168.{s4w} {A : Type s4w} [CommRing A]
    {X : AlgebraicGeometry.Scheme.{s4w}} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) : Module (X.presheaf.obj (Opposite.op U)) (f.kaehlerPresheaf.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U

noncomputable local instance s4TSPM168c {X : Scheme.{u}} (P : X.PresheafOfModules) (U : X.Opens) :
    Module Γ(X, U) (P.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Modules.tensorSectionsPresheafModule P U

namespace WedgeFrame

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

noncomputable abbrev pmap {W W' : X.Opens} (i : W' ≤ W) (w : (f.kaehlerPresheaf.obj (op W) : Type
    u)) :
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
    let _ : Algebra A Γ(X, U) := f.sectionsAlgebra U
    let _ : Algebra A Γ(X, W) := f.sectionsAlgebra W
    algebraMap A Γ(X, W) a = (X.presheaf.map (homOfLE h).op).hom (algebraMap A Γ(X, U) a) := by
  have := congrArg (fun φ => φ.hom a) (f.constToPresheaf.naturality (homOfLE h).op)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, CommRingCat.hom_comp]
      at this
  exact this

end WedgeFrame

end DifferentialFrames
end NOSProofs
end AbelianVarieties
end

noncomputable section
namespace AbelianVarieties.NOSProofs.DifferentialFrames
noncomputable local instance s4KPM168b.{s4w} {A : Type s4w} [CommRing A]
    {X : AlgebraicGeometry.Scheme.{s4w}} (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of A))
    (U : X.Opens) : Module (X.presheaf.obj (Opposite.op U)) (f.kaehlerPresheaf.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Hom.kaehlerPresheafModule f U
noncomputable local instance s4TSPM168d.{s4w} {X : AlgebraicGeometry.Scheme.{s4w}} (P : X.PresheafOfModules) (U : X.Opens) :
    Module (X.presheaf.obj (Opposite.op U)) (P.obj (Opposite.op U)) :=
  AlgebraicGeometry.Scheme.Modules.tensorSectionsPresheafModule P U
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
universe u v
open WedgeFrame in
theorem s4root_AlgebraicGeometry_Scheme_Hom_isFrameOn_topToSections_iotaMulti_of_forall_exists_basis
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ)
    {U : X.Opens} (_hU : IsAffineOpen U) :
    let _ : Algebra A Γ(X, U) := f.sectionsAlgebra U
    ∀ (η : Fin d → Ω[Γ(X, U)⁄A]),
      (∀ (W : X.Opens) (hW : W ≤ U), IsAffineOpen W →
        let _ : Algebra A Γ(X, W) := f.sectionsAlgebra W
        let _ : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hW).op).hom.toAlgebra
        ∀ [IsScalarTower A Γ(X, U) Γ(X, W)],
          ∃ b : Module.Basis (Fin d) Γ(X, W) (Ω[Γ(X, W)⁄A]),
            ∀ i, b i = KaehlerDifferential.map A A Γ(X, U) Γ(X, W) (η i)) →
      Scheme.Modules.IsFrameOn (f.topToSections d U (exteriorPower.ιMulti Γ(X, U) d η)) U := by
  intro algU η hη
  classical
  let e : Fin d → Γ(f.kaehler, U) := fun i =>
    f.kaehlerToSections U (show (f.kaehlerPresheaf.obj (op U) : Type u) from η i)
  have he : ∀ (W : X.Opens) (hW : W ≤ U), IsAffineOpen W →
      ∃ b : Module.Basis (Fin d) Γ(X, W) Γ(f.kaehler, W),
        ∀ i, b i = f.kaehler.presheaf.map (homOfLE hW).op (e i) := by
    intro W hW hWaff
    let algW : Algebra A Γ(X, W) := f.sectionsAlgebra W
    let algUW : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hW).op).hom.toAlgebra
    have : IsScalarTower A Γ(X, U) Γ(X, W) :=
      IsScalarTower.of_algebraMap_eq fun a => algebraMap_sections_eq f hW a
    obtain ⟨b, hb⟩ := hη W hW hWaff
    have hbij := AlgebraicGeometry.Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hWaff
    let τ : (Ω[Γ(X, W)⁄A]) ≃ₗ[Γ(X, W)] (Γ(f.kaehler, W) : Type u) :=
      LinearEquiv.ofBijective (f.kaehlerToSectionsₗ W) hbij
    refine ⟨b.map τ, fun i => ?_⟩
    rw [Module.Basis.map_apply, hb]
    change f.kaehlerToSections W (pmap f hW (show (f.kaehlerPresheaf.obj (op U) : Type u) from η
        i)) = _
    rw [← res_toSh]
    rfl
  have he' := AlgebraicGeometry.Scheme.Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen
      f.kaehler e he
  have h9 := AlgebraicGeometry.Scheme.Modules.isFrameOn_sheafificationAdjunction_unit_iotaMulti
    (M := f.kaehler) (U := U) e he'
  have hts : f.topToSections d U (exteriorPower.ιMulti Γ(X, U) d η) =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          ((Scheme.Modules.presheafExteriorPower X d).obj f.kaehler.val)).app (op U)).hom
        (show ((Scheme.Modules.presheafExteriorPower X d).obj f.kaehler.val).obj (op U) from
          exteriorPower.ιMulti Γ(X, U) d e) := by
    change (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          ((Scheme.Modules.presheafExteriorPower X d).obj f.kaehler.val)).app (op U)).hom
        (exteriorPower.map d (f.kaehlerToSectionsₗ U) (exteriorPower.ιMulti Γ(X, U) d η)) = _
    exact congrArg
      ((((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        ((Scheme.Modules.presheafExteriorPower X d).obj f.kaehler.val)).app (op U)).hom)
      (exteriorPower.map_apply_ιMulti (f.kaehlerToSectionsₗ U) η)
  rw [hts]
  exact h9

end AbelianVarieties.NOSProofs.DifferentialFrames

alias AlgebraicGeometry.Scheme.Hom.isFrameOn_topToSections_iotaMulti_of_forall_exists_basis := AbelianVarieties.NOSProofs.DifferentialFrames.s4root_AlgebraicGeometry_Scheme_Hom_isFrameOn_topToSections_iotaMulti_of_forall_exists_basis

end

end Src_DotTwoNeronPort168

section Src_DotTwoNeronPort272

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.OModulePresheaf
open AlgebraicGeometry.OModulePresheaf.Leray
namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isIntegral_of_ih

universe u

open CategoryTheory
open TopologicalSpace
open Opposite

private noncomputable local instance s5GradedAlgebra1 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

namespace AlgebraicGeometry
namespace OModulePresheaf
namespace Leray

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{u}}
variable (πZ : Z ⟶ Spec (.of R)) [IsProper πZ] [IsIntegral Z]

omit [IsNoetherianRing R] [IsProper πZ] in
theorem chowCompl_lt_top (D : ChowDatumProj πZ) :
    (⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ : Closeds Z) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h
  have hU : (D.U : Set Z) = ∅ := by
    have := congrArg (fun C : Closeds Z => (C : Set Z)) h
    simp only [Closeds.coe_top] at this
    exact Set.compl_univ_iff.mp this
  obtain ⟨x, hx⟩ := D.hU_dense.nonempty
  rw [hU] at hx
  exact hx

theorem cechFinite_relHPresheaf_zero_chow (K : Z.OrderedAffineCover) (D : ChowDatumProj πZ)
    (ih : ∀ F : OModulePresheaf πZ, F.IsCoherent → F.IsQuasicoherent →
      ∀ Y' < (⊤ : Closeds Z), F.SupportedIn Y' → F.CechFinite K) :
    (relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) 0).CechFinite K := by
  have : IsSeparated (D.p ≫ πZ) := inferInstance
  set K' : Scheme.OrderedAffineCover D.V' := ProjSpace.stdCoverPullback D.ιN with hK'
  set LD := LerayDblCpx D.p πZ K K' with hLD
  obtain ⟨conv⟩ := DoubleComplex.boundedSpectralSequence R LD
  have hiva : (OModulePresheaf.unit (D.p ≫ πZ)).CechFinite K' := by
    rw [← D.hoverN]; exact cechFinite_unit_of_isClosedImmersion_proj D.ιN
  rw [OModulePresheaf.cechFinite_iff] at hiva
  have hH : ∀ n, Module.Finite R (DoubleComplex.HTot LD n) := by
    obtain ⟨⟨e0⟩, es⟩ := nonempty_HTot_equiv D.p πZ K K'
    rintro (_ | n)
    · have := hiva.1; exact Module.Finite.equiv e0.symm
    · obtain ⟨e⟩ := es n
      have := hiva.2 n; exact Module.Finite.equiv e.symm
  obtain ⟨e2z, e2s⟩ := nonempty_E2I_equiv D.p πZ K K'
  have hE₂ : ∀ a b, 1 ≤ b → Module.Finite R (DoubleComplex.E₂I LD a b) := by
    intro a b hb
    have haf : (relHPresheaf D.p πZ K' b).CechFinite K :=
      ih _ (isCoherent_relHPresheaf_chow πZ D b) (isQuasicoherent_relHPresheaf_chow πZ D b) _
        (chowCompl_lt_top πZ D) (supportedIn_relHPresheaf_chow πZ D b hb)
    rw [OModulePresheaf.cechFinite_iff] at haf
    rcases a with _ | a'
    · obtain ⟨e⟩ := e2z b
      have := haf.1; exact Module.Finite.equiv e.symm
    · obtain ⟨e⟩ := e2s a' b
      have := haf.2 a'; exact Module.Finite.equiv e.symm
  have hE₂0 : ∀ a, Module.Finite R (DoubleComplex.E₂I LD a 0) := by
    intro a
    rcases le_or_gt a LD.N with hle | hgt
    · exact DoubleComplex.Convergence.finite_E2_q0 conv hH hE₂ a hle
    · have : Subsingleton (LD.C a 0) := LD.hBound a 0 (Or.inl hgt.le)
      have : Subsingleton (DoubleComplex.E₂I LD a 0) := inferInstance
      infer_instance
  rw [OModulePresheaf.cechFinite_iff]
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨e⟩ := e2z 0
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ (hE₂0 0) e
  · obtain ⟨e⟩ := e2s a 0
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ (hE₂0 (a + 1)) e

theorem cechFinite_unit_of_isIntegral_of_ih' (K : Z.OrderedAffineCover)
    (ih : ∀ F : OModulePresheaf πZ, F.IsCoherent → F.IsQuasicoherent →
      ∀ Y' < (⊤ : Closeds Z), F.SupportedIn Y' → F.CechFinite K) :
    (OModulePresheaf.unit πZ).CechFinite K := by
  obtain ⟨D⟩ := ChowDatumProj.nonempty_of πZ (ChowDatum.nonempty πZ)
  have h8 := cechFinite_relHPresheaf_zero_chow πZ K D ih
  obtain ⟨Q, S, hQc, hQq, hQs⟩ := exists_chowSES πZ D
  have hQ : Q.CechFinite K := ih Q hQc hQq _ (chowCompl_lt_top πZ D) hQs
  exact OModulePresheaf.cechFinite_of_affSES_left S.toAffSES K h8 hQ

end AlgebraicGeometry.OModulePresheaf.Leray

end OModulePresheaf_cechFinite_unit_of_isIntegral_of_ih
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicCurves
open AlgebraicCurves.Cohomology
open AlgebraicCurves.Cohomology.Cech
open AlgebraicCurves.Cohomology.Cech.Proofs
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isIntegral_of_ih
universe u

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Opposite

private noncomputable local instance s5GradedAlgebra1_r6 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_unit_of_isIntegral_of_ih
    {R : Type u} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R))
      [IsProper πZ]
    [IsIntegral Z] (K : Z.OrderedAffineCover)
    (ih : ∀ F : OModulePresheaf πZ, F.IsCoherent → F.IsQuasicoherent →
      ∀ Y' < (⊤ : TopologicalSpace.Closeds Z), F.SupportedIn Y' → F.CechFinite K) :
    (OModulePresheaf.unit πZ).CechFinite K :=
  AlgebraicGeometry.OModulePresheaf.Leray.cechFinite_unit_of_isIntegral_of_ih' πZ K ih
end

end Src_DotTwoNeronPort272

section Src_DotTwoRetagResidue

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u
noncomputable section

def specRingEquiv {k k' : Type u} [CommRing k] [CommRing k']
    (e : k ≃+* k') : Spec (CommRingCat.of k) ≅ Spec (CommRingCat.of k') :=
  asIso (Spec.map e.symm.toCommRingCatIso.hom)

abbrev retagOver {B C : Scheme.{u}} (i : B ≅ C) (Y : Over B) : Over C :=
  Over.mk (Y.hom ≫ i.hom)

theorem retagGeometry {B C X : Scheme.{u}} (i : B ≅ C) (f : X ⟶ B)
    [IsProper f] [Smooth f] [GeometricallyConnected f] :
    IsProper (f ≫ i.hom) ∧ Smooth (f ≫ i.hom) ∧ GeometricallyConnected (f ≫ i.hom) := by
  have pb : IsPullback (𝟙 X) (f ≫ i.hom) f i.inv :=
    IsPullback.of_horiz_isIso ⟨by simp [Category.assoc]⟩
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) pb inferInstance,
    MorphismProperty.of_isPullback (P := @Smooth) pb inferInstance,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) pb inferInstance⟩

def retagHomEquiv {B C : Scheme.{u}} (i : B ≅ C) (Y : Over B) (T : Over C) :
    (T ⟶ retagOver i Y) ≃ (retagOver i.symm T ⟶ Y) where
  toFun q := Over.homMk q.left (by
    have hq : q.left ≫ (Y.hom ≫ i.hom) = T.hom := Over.w q
    calc
      q.left ≫ Y.hom = (q.left ≫ (Y.hom ≫ i.hom)) ≫ i.inv := by simp [Category.assoc]
      _ = T.hom ≫ i.inv := by rw [hq])
  invFun q := Over.homMk q.left (by
    have hq : q.left ≫ Y.hom = T.hom ≫ i.inv := Over.w q
    change q.left ≫ (Y.hom ≫ i.hom) = T.hom
    rw [← Category.assoc, hq]
    simp [Category.assoc])
  left_inv _q := Over.OverMorphism.ext rfl
  right_inv _q := Over.OverMorphism.ext rfl

def retagBackMap {B C : Scheme.{u}} (i : B ≅ C) {T U : Over C} (m : T ⟶ U) :
    retagOver i.symm T ⟶ retagOver i.symm U :=
  Over.homMk m.left (by
    change m.left ≫ (U.hom ≫ i.inv) = T.hom ≫ i.inv
    have hm : m.left ≫ U.hom = T.hom := Over.w m
    rw [← Category.assoc, hm])

theorem retagHomEquiv_natural {B C : Scheme.{u}} (i : B ≅ C) (Y : Over B)
    {T U : Over C} (m : T ⟶ U) (p : U ⟶ retagOver i Y) :
    retagHomEquiv i Y T (m ≫ p) = retagBackMap i m ≫ retagHomEquiv i Y U p :=
  Over.OverMorphism.ext rfl

abbrev retagPointGroup {B C : Scheme.{u}} (i : B ≅ C) (Y : Over B)
    (J : ∀ T : Over B, AddCommGroup (T ⟶ Y)) (T : Over C) :
    AddCommGroup (T ⟶ retagOver i Y) := by
  let _ := J (retagOver i.symm T)
  exact (retagHomEquiv i Y T).addCommGroup

def retagPointAddEquiv {B C : Scheme.{u}} (i : B ≅ C) (Y : Over B)
    (J : ∀ T : Over B, AddCommGroup (T ⟶ Y)) (T : Over C) :
    let _ := J (retagOver i.symm T)
    let _ := retagPointGroup i Y J T
    (T ⟶ retagOver i Y) ≃+ (retagOver i.symm T ⟶ Y) := by
  let _ := J (retagOver i.symm T)
  exact (retagHomEquiv i Y T).addEquiv

abbrev PointAdditionNatural {B : Scheme.{u}} (Y : Over B)
    (J : ∀ T : Over B, AddCommGroup (T ⟶ Y)) : Prop :=
  ∀ (T U : Over B) (m : T ⟶ U) (x y : U ⟶ Y),
    m ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (m ≫ x) (m ≫ y)

theorem retagPointAdditionNatural {B C : Scheme.{u}} (i : B ≅ C) (Y : Over B)
    (J : ∀ T : Over B, AddCommGroup (T ⟶ Y)) (h : PointAdditionNatural Y J) :
    PointAdditionNatural (retagOver i Y) (retagPointGroup i Y J) := by
  intro T U m x y
  let _ := J (retagOver i.symm T)
  let _ := J (retagOver i.symm U)
  let _ := retagPointGroup i Y J T
  let _ := retagPointGroup i Y J U
  let eT := retagPointAddEquiv i Y J T
  let eU := retagPointAddEquiv i Y J U
  have hcom (p : U ⟶ retagOver i Y) : eT (m ≫ p) = retagBackMap i m ≫ eU p :=
    retagHomEquiv_natural i Y m p
  apply eT.injective
  calc
    eT (m ≫ (x + y)) = retagBackMap i m ≫ eU (x + y) := hcom _
    _ = retagBackMap i m ≫ (eU x + eU y) := by rw [map_add]
    _ = (retagBackMap i m ≫ eU x) + (retagBackMap i m ≫ eU y) := h _ _ _ _ _
    _ = eT (m ≫ x) + eT (m ≫ y) := by rw [hcom x, hcom y]
    _ = eT ((m ≫ x) + (m ≫ y)) := (map_add eT _ _).symm

def retagTerminalIso {B C : Scheme.{u}} (i : B ≅ C) :
    retagOver i.symm (Over.mk (𝟙 C)) ≅ Over.mk (𝟙 B) :=
  Over.isoMk i.symm (by
    change i.inv ≫ 𝟙 B = (𝟙 C) ≫ i.inv
    simp)

def precompPointAddEquiv {B : Scheme.{u}} (Y : Over B)
    (J : ∀ T : Over B, AddCommGroup (T ⟶ Y)) (h : PointAdditionNatural Y J)
    {T U : Over B} (q : T ≅ U) :
    let _ := J U
    let _ := J T
    (U ⟶ Y) ≃+ (T ⟶ Y) := by
  let _ := J U
  let _ := J T
  exact {
    toFun := fun p => q.hom ≫ p
    invFun := fun p => q.inv ≫ p
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    map_add' := h T U q.hom }

def retagTerminalPointAddEquiv {B C : Scheme.{u}} (i : B ≅ C) (Y : Over B)
    (J : ∀ T : Over B, AddCommGroup (T ⟶ Y)) (h : PointAdditionNatural Y J) :
    let _ := J (Over.mk (𝟙 B))
    let _ := retagPointGroup i Y J (Over.mk (𝟙 C))
    (Over.mk (𝟙 B) ⟶ Y) ≃+ (Over.mk (𝟙 C) ⟶ retagOver i Y) := by
  let _ := J (Over.mk (𝟙 B))
  let _ := retagPointGroup i Y J (Over.mk (𝟙 C))
  exact (precompPointAddEquiv Y J h (retagTerminalIso i)).trans
    (retagPointAddEquiv i Y J (Over.mk (𝟙 C))).symm

theorem retagReceiver {B C : Scheme.{u}} (i : B ≅ C)
    {M : Type u} [AddCommGroup M] (g p : ℕ)
    (Y : Over B) (J : ∀ T : Over B, AddCommGroup (T ⟶ Y))
    [IsProper Y.hom] [Smooth Y.hom] [GeometricallyConnected Y.hom]
    (h : PointAdditionNatural Y J) (hdim : topologicalKrullDim Y.left = g)
    (ρ : let _ := J (Over.mk (𝟙 B)); M →+ (Over.mk (𝟙 B) ⟶ Y))
    (hker : let _ := J (Over.mk (𝟙 B)); ∀ x : M,
      IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ x = 0 → x = 0) :
    ∃ (Y' : Over C) (J' : ∀ T : Over C, AddCommGroup (T ⟶ Y')),
      IsProper Y'.hom ∧ Smooth Y'.hom ∧ GeometricallyConnected Y'.hom ∧
      PointAdditionNatural Y' J' ∧ topologicalKrullDim Y'.left = g ∧
      let _ := J' (Over.mk (𝟙 C))
      ∃ ρ' : M →+ (Over.mk (𝟙 C) ⟶ Y'), ∀ x : M,
        IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ' x = 0 → x = 0 := by
  let _ := J (Over.mk (𝟙 B))
  let _ := retagPointGroup i Y J (Over.mk (𝟙 C))
  obtain ⟨hp, hs, hc⟩ := retagGeometry i Y.hom
  let e := retagTerminalPointAddEquiv i Y J h
  refine ⟨retagOver i Y, retagPointGroup i Y J, hp, hs, hc,
    retagPointAdditionNatural i Y J h, hdim, e.toAddMonoidHom.comp ρ, ?_⟩
  intro x hx hcop hzero
  exact hker x hx hcop (e.injective (hzero.trans (map_zero e).symm))

end
end DotTwoMerel

end Src_DotTwoRetagResidue

section Src_DotTwoTamePort039

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AlgebraicGeometry.FiniteEtale

namespace GoodReductionJacobian.RelativeGroupLaw

section General

variable {K : Type u} [CommRing K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
variable (G : RelativeGroupLaw K f) (hc : G.IsCommutative)

def torsionLevelEquivAlgSchemeKerPoints (T : Type u) [CommRing T] [Algebra K T]
    (n : ℕ+) :
    ProCGroups.torsionLevel (G.AlgPoints hc T) n ≃
      SchemeHomOver (Spec.algebraMap K T) (G.schemeKerStr (n : ℕ)) :=
  ((AlgPoints.equivPoint (L := G) (hc := hc) (T := T)).subtypeEquiv
    (fun x => AlgPoints.nsmul_eq_zero_iff (n : ℕ) x)).trans
      (G.torsionSubsetEquivSchemeKerPoints (Spec.algebraMap K T) (n : ℕ))

theorem torsionLevelEquivAlgSchemeKerPoints_comp_fst
    (T : Type u) [CommRing T] [Algebra K T] (n : ℕ+)
    (x : ProCGroups.torsionLevel (G.AlgPoints hc T) n) :
    (G.torsionLevelEquivAlgSchemeKerPoints hc T n x).1 ≫
        pullback.fst (G.schemeNsmul (n : ℕ))
          (G.one (𝟙 (Spec (CommRingCat.of K)))).1 = (AlgPoints.toPoint x.1).1 :=
  pullback.lift_fst _ _ _

theorem torsionLevelEquivAlgSchemeKerPoints_map
    {T T' : Type u} [CommRing T] [CommRing T'] [Algebra K T] [Algebra K T']
    (a : T →ₐ[K] T') (n : ℕ+)
    (x : ProCGroups.torsionLevel (G.AlgPoints hc T) n)
    (y : ProCGroups.torsionLevel (G.AlgPoints hc T') n)
    (hy : y.1 = AlgPoints.map a x.1) :
    (G.torsionLevelEquivAlgSchemeKerPoints hc T' n y).1 =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫
        (G.torsionLevelEquivAlgSchemeKerPoints hc T n x).1 := by
  apply pullback.hom_ext
  · rw [G.torsionLevelEquivAlgSchemeKerPoints_comp_fst,
      Category.assoc, G.torsionLevelEquivAlgSchemeKerPoints_comp_fst]
    rw [hy, AlgPoints.toPoint_map_coe]
  · change (G.torsionLevelEquivAlgSchemeKerPoints hc T' n y).1 ≫
        G.schemeKerStr (n : ℕ) = _
    rw [(G.torsionLevelEquivAlgSchemeKerPoints hc T' n y).2,
      Category.assoc, (G.torsionLevelEquivAlgSchemeKerPoints hc T n x).2]
    exact (AlgPoints.specMap_comp_algebraMap a).symm

def torsionSubsetChangeBase (n : ℕ)
    (t t' : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) (h : t = t') :
    G.torsionSubset t n ≃ G.torsionSubset t' n where
  toFun x := ⟨⟨x.1.1, x.1.2.trans h⟩, by
    subst t'
    exact x.2⟩
  invFun x := ⟨⟨x.1.1, x.1.2.trans h.symm⟩, by
    subst t'
    exact x.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

def torsionLevelEquivSchemeKerPoints (n : ℕ+) :
    ProCGroups.torsionLevel (G.AlgPoints hc K) n ≃
      SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (G.schemeKerStr (n : ℕ)) := by
  let t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K K))
  let e₁ : ProCGroups.torsionLevel (G.AlgPoints hc K) n ≃ G.torsionSubset t (n : ℕ) :=
    (AlgPoints.equivPoint (L := G) (hc := hc) (T := K)).subtypeEquiv
      (fun x => AlgPoints.nsmul_eq_zero_iff (n : ℕ) x)
  have ht : t = 𝟙 (Spec (CommRingCat.of K)) := by
    change Spec.map (CommRingCat.ofHom (RingHom.id K)) = _
    rw [CommRingCat.ofHom_id]
    exact Spec.map_id (CommRingCat.of K)
  let e₂ : G.torsionSubset t (n : ℕ) ≃
      G.torsionSubset (𝟙 (Spec (CommRingCat.of K))) (n : ℕ) :=
    torsionSubsetChangeBase G (n : ℕ) t (𝟙 (Spec (CommRingCat.of K))) ht
  exact (e₁.trans e₂).trans
    (G.torsionSubsetEquivSchemeKerPoints (𝟙 (Spec (CommRingCat.of K))) (n : ℕ))

theorem torsionLevelEquivSchemeKerPoints_comp_fst (n : ℕ+)
    (x : ProCGroups.torsionLevel (G.AlgPoints hc K) n) :
    (G.torsionLevelEquivSchemeKerPoints hc n x).1 ≫
        pullback.fst (G.schemeNsmul (n : ℕ)) (G.one (𝟙 (Spec (CommRingCat.of K)))).1 =
      (AlgPoints.toPoint x.1).1 := by
  exact G.torsionSubsetEquivSchemeKerPoints_comp_fst
    (𝟙 (Spec (CommRingCat.of K))) (n : ℕ) _

end General

section LocalRingMultiplication

variable {K : Type u} [CommRing K] [IsLocalRing K] {A : Scheme.{u}} {f : A ⟶ Spec (.of K)}
  [IsProper f] [Smooth f] (G : RelativeGroupLaw K f) (hc : G.IsCommutative)

include hc in

theorem isFiniteEtale_schemeNsmul_of_isUnit (n : ℕ) (hn : IsUnit (n : K)) :
    IsFiniteEtale (G.schemeNsmul n) := by
  obtain ⟨d, hd⟩ := G.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have _ : SmoothOfRelativeDimension d f := hd
  have _ : Etale (G.schemeNsmul n) :=
    G.etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension hc d n hn
  have _ : IsProper (G.schemeNsmul n) := by
    have _ : IsProper (G.schemeNsmul n ≫ f) := by
      rw [G.schemeNsmul_over]
      infer_instance
    exact IsProper.of_comp _ f
  have _ : LocallyQuasiFinite (G.schemeNsmul n) :=
    LocallyQuasiFinite.of_formallyUnramified_of_locallyOfFiniteType _
  have _ : IsFinite (G.schemeNsmul n) := IsFinite.of_isProper_of_locallyQuasiFinite _
  exact IsFiniteEtale.mk

end LocalRingMultiplication

section LocalRingKernel

variable {H : Type u} [CommRing H] [IsLocalRing H]
  {A : Scheme.{u}} {f : A ⟶ Spec (.of H)} [IsProper f] [Smooth f]
  (G : RelativeGroupLaw H f) (hc : G.IsCommutative)

include hc in

theorem isFiniteEtale_schemeKerStr_of_isUnit (n : ℕ) (hn : IsUnit (n : H)) :
    IsFiniteEtale (G.schemeKerStr n) := by
  have : IsFiniteEtale (G.schemeNsmul n) :=
    G.isFiniteEtale_schemeNsmul_of_isUnit hc n hn
  have : IsFinite (G.schemeKerStr n) := inferInstance
  have : Etale (G.schemeKerStr n) := inferInstance
  exact IsFiniteEtale.mk

def unitTorsionCover (n : ℕ+) (hn : IsUnit ((n : ℕ) : H)) :
    FiniteEtale (Spec (.of H)) := by
  have : IsFiniteEtale (G.schemeKerStr (n : ℕ)) :=
    G.isFiniteEtale_schemeKerStr_of_isUnit hc (n : ℕ) hn
  exact FiniteEtale.mk (G.schemeKerStr (n : ℕ))

def torsionLevelEquivUnitKernelPoints (T : Type u) [CommRing T] [Algebra H T]
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : H)) :
    ProCGroups.torsionLevel (G.AlgPoints hc T) n ≃
      (Over.mk (Spec.algebraMap H T) ⟶ (G.unitTorsionCover hc n hn).toComma) :=
  (G.torsionLevelEquivAlgSchemeKerPoints hc T n).trans
    (schemeHomOverEquivOverHom (Spec.algebraMap H T) (G.schemeKerStr (n : ℕ)))

def torsionLevelEquivKernelSections (T : Type u) [CommRing T] [Algebra H T]
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : H)) :
    ProCGroups.torsionLevel (G.AlgPoints hc T) n ≃
      (Γ((G.unitTorsionCover hc n hn).left, ⊤) →ₐ[H] T) :=
  (G.torsionLevelEquivUnitKernelPoints hc T n hn).trans
    (pointHomAlgEquiv H T (G.unitTorsionCover hc n hn))

theorem finite_torsionLevel_of_isUnit
    (L : Type u) [Field L] [Algebra H L] (n : ℕ+) (hn : IsUnit ((n : ℕ) : H)) :
    Finite (ProCGroups.torsionLevel (G.AlgPoints hc L) n) := by
  let X := G.unitTorsionCover hc n hn
  have : Module.Finite H Γ(X.left, ⊤) := sections_moduleFinite H X
  have : Module.Free H Γ(X.left, ⊤) := Module.free_of_flat_of_isLocalRing
  exact Finite.of_injective (G.torsionLevelEquivKernelSections hc L n hn)
    (G.torsionLevelEquivKernelSections hc L n hn).injective

end LocalRingKernel

end GoodReductionJacobian.RelativeGroupLaw

end

end Src_DotTwoTamePort039

section Src_DotTwoTorusCoordinateHelpers

open AlgebraicGeometry AlgebraicGeometry.GroupSchemes
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj BigOperators
open PowerSeries

namespace DotTwoMerel
universe u
noncomputable section

def castRelativePointMulEquiv {k : Type u} [CommRing k] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f)
    {s t : T ⟶ Spec (CommRingCat.of k)} (h : s = t) :
    let _ := G.pointGroup s
    let _ := G.pointGroup t
    SchemeHomOver s f ≃* SchemeHomOver t f := by
  subst t
  let _ := G.pointGroup s
  exact MulEquiv.refl _

theorem castRelativePointMulEquiv_left {k : Type u} [CommRing k] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f)
    {s t : T ⟶ Spec (CommRingCat.of k)} (h : s = t) (x : SchemeHomOver s f) :
    (castRelativePointMulEquiv G h x).1 = x.1 := by
  subst t
  rfl

theorem algebraTest_id (k : Type u) [CommRing k] :
    algebraTest (k := k) k = 𝟙 (Spec (CommRingCat.of k)) := by
  change Spec.map (𝟙 (CommRingCat.of k)) = _
  exact Spec.map_id _

theorem map_torusMulSingle {L M : Type u} [CommRing L] [CommRing M]
    (a : L →+* M) {n : ℕ} (i : Fin n) (c : Lˣ) :
    (fun j => Units.map a.toMonoidHom (Pi.mulSingle (M := fun _ : Fin n => Lˣ) i c j)) =
      Pi.mulSingle (M := fun _ : Fin n => Mˣ) i (Units.map a.toMonoidHom c) := by
  funext j
  by_cases hij : j = i
  · subst j
    simp
  · simp [Pi.mulSingle_eq_of_ne hij]

theorem castRelativePoint_eq_precomp_of_left {k : Type u} [CommRing k]
    {X T U : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f)
    {s s' : T ⟶ Spec (CommRingCat.of k)} {t t' : U ⟶ Spec (CommRingCat.of k)}
    (hs : s = s') (ht : t = t') (j : U ⟶ T) (hj : j ≫ s' = t')
    (x : SchemeHomOver s f) (y : SchemeHomOver t f)
    (hy : y.1 = j ≫ x.1) :
    castRelativePointMulEquiv G ht y =
      GoodReductionJacobian.schemeHomOverComp j hj (castRelativePointMulEquiv G hs x) := by
  apply Subtype.ext
  change (castRelativePointMulEquiv G ht y).1 = j ≫ (castRelativePointMulEquiv G hs x).1
  rw [castRelativePointMulEquiv_left, castRelativePointMulEquiv_left]
  exact hy

theorem eq_one_of_castRelativePoint_eq_one {k : Type u} [CommRing k]
    {X T : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} (G : RelativeGroupLaw k f)
    {s t : T ⟶ Spec (CommRingCat.of k)} (h : s = t) (x : SchemeHomOver s f)
    (hx : castRelativePointMulEquiv G h x = G.one t) : x = G.one s := by
  subst t
  exact hx

def splitTorus_coordinateMap {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) {n : ℕ}
    (g : splitTorus k n ⟶ A) (L : Type u) [CommRing L] [Algebra k L] (i : Fin n) :
    let _ := (relativeGroupLawOfBundledCommGrp A).pointGroup (algebraTest (k := k) L)
    Lˣ →* SchemeHomOver (algebraTest (k := k) L) A.X.hom := by
  let _ := (relativeGroupLawOfBundledCommGrp A).pointGroup (algebraTest (k := k) L)
  exact (splitTorus_tupleMap A g L).comp (MonoidHom.mulSingle (fun _ : Fin n => Lˣ) i)

theorem splitTorus_coordinateMap_natural_left {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) {n : ℕ}
    (g : splitTorus k n ⟶ A) (i : Fin n) {L M : Type u}
    [CommRing L] [CommRing M] [Algebra k L] [Algebra k M] (a : L →ₐ[k] M) (c : Lˣ) :
    (splitTorus_coordinateMap A g M i (Units.map a.toRingHom.toMonoidHom c)).1 =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (splitTorus_coordinateMap A g L i c).1 := by
  have h := splitTorus_tupleMap_natural A g a (Pi.mulSingle (M := fun _ : Fin n => Lˣ) i c)
  rw [map_torusMulSingle] at h
  exact congrArg Subtype.val h

def splitTorus_rebasedCoordinateMap {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) {n : ℕ}
    (g : splitTorus k n ⟶ A) (L : Type u) [CommRing L] [Algebra k L] (i : Fin n)
    {t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)}
    (ht : algebraTest (k := k) L = t) :
    let _ := (relativeGroupLawOfBundledCommGrp A).pointGroup t
    Lˣ →* SchemeHomOver t A.X.hom := by
  let G := relativeGroupLawOfBundledCommGrp A
  let _ := G.pointGroup (algebraTest (k := k) L)
  let _ := G.pointGroup t
  exact (castRelativePointMulEquiv G ht).toMonoidHom.comp (splitTorus_coordinateMap A g L i)

theorem splitTorus_rebasedCoordinateMap_natural {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) {n : ℕ}
    (g : splitTorus k n ⟶ A) (i : Fin n) {L M : Type u}
    [CommRing L] [CommRing M] [Algebra k L] [Algebra k M]
    {s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)}
    {t : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of k)}
    (hs : algebraTest (k := k) L = s) (ht : algebraTest (k := k) M = t)
    (j : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of L)) (hj : j ≫ s = t)
    (a : L →ₐ[k] M) (hja : Spec.map (CommRingCat.ofHom a.toRingHom) = j) (c : Lˣ) :
    splitTorus_rebasedCoordinateMap A g M i ht (Units.map a.toRingHom.toMonoidHom c) =
      GoodReductionJacobian.schemeHomOverComp j hj (splitTorus_rebasedCoordinateMap A g L i hs c) := by
  refine castRelativePoint_eq_precomp_of_left (relativeGroupLawOfBundledCommGrp A)
    hs ht j hj (splitTorus_coordinateMap A g L i c)
    (splitTorus_coordinateMap A g M i (Units.map a.toRingHom.toMonoidHom c)) ?_
  exact (splitTorus_coordinateMap_natural_left A g i a c).trans
    (congrArg (fun j' : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of L) =>
      j' ≫ (splitTorus_coordinateMap A g L i c).1) hja)

end
end DotTwoMerel

end Src_DotTwoTorusCoordinateHelpers
