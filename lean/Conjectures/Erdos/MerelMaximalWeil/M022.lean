import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Data.Fintype.Fin
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Algebraize
import Mathlib.Tactic.Ring
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M005
import Conjectures.Erdos.MerelMaximalWeil.M006
import Conjectures.Erdos.MerelMaximalWeil.M007
import Conjectures.Erdos.MerelMaximalWeil.M008
import Conjectures.Erdos.MerelMaximalWeil.M009
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M119

section Src_DotTwoAlpogeGenericInertiaDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
namespace DotTwoMerel

theorem alpoge_goodModel_fixes_torsion
    {K : Type} [Field K] [NumberField K]
    {A : Grp (Over (Spec (.of K)))} (M : AbelianBadPlaces.GoodModelGeneric K A)
    {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (κΩ : K →+* Ω)
    (φ : Localization.Away M.a →+* O)
    (hκ : (algebraMap O Ω).comp φ = κΩ.comp M.κ)
    (τ : O →+* O) (σ : Ω →+* Ω)
    (hτφ : τ.comp φ = φ)
    (hσO : (algebraMap O Ω).comp τ = σ.comp (algebraMap O Ω))
    (hσK : Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom κΩ) =
      Spec.map (CommRingCat.ofHom κΩ))
    (hres : ∀ x : O, τ x - x ∈ maximalIdeal O)
    (n : ℕ) (hn : IsUnit (n : O))
    (P : Over.mk (Spec.map (CommRingCat.ofHom κΩ)) ⟶ A.X) (hP : P ^ n = 1) :
    Over.homMk (Spec.map (CommRingCat.ofHom σ)) hσK ≫ P = P := by
  letI := M.grp
  letI := M.comm
  letI := M.sep
  letI := M.lft
  let gen := Spec.map (CommRingCat.ofHom (algebraMap O Ω))
  let u := Spec.map (CommRingCat.ofHom φ)
  have hsq : gen ≫ u = Spec.map (CommRingCat.ofHom κΩ) ≫
      Spec.map (CommRingCat.ofHom M.κ) := by
    simp only [gen, u, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hκ]
  obtain ⟨l, hl1, hl2⟩ := M.hext O κΩ P.left (Over.w P) φ hκ
  let Pt : Over.mk u ⟶ M.G := Over.homMk l hl2
  let T₀ := Over.mk (gen ≫ u)
  have hΦ : ∀ x : Over.mk (Spec.map (CommRingCat.ofHom κΩ)) ⟶ A.X,
      (x.left ≫ M.j) ≫ M.G.hom = T₀.hom := fun x => by
    rw [Category.assoc, M.hj, ← Category.assoc, Over.w x]; exact hsq.symm
  let Φ := fun x => (Over.homMk (U := T₀) (x.left ≫ M.j) (hΦ x) : T₀ ⟶ M.G)
  have Φmul : ∀ x y, Φ (x * y) = Φ x * Φ y := by
    intro x y
    ext
    rw [AbelianBadPlaces.over_mul_left]
    exact M.hmul x y _
  have Φone : Φ 1 = 1 := by
    ext
    rw [AbelianBadPlaces.over_one_left]
    refine (M.hone (T := Over.mk (Spec.map (CommRingCat.ofHom κΩ)))).trans ?_
    rw [← Category.assoc]
    change (Spec.map _ ≫ Spec.map _) ≫ _ = (gen ≫ u) ≫ _
    rw [hsq]
  have Φpow : ∀ (x : Over.mk (Spec.map (CommRingCat.ofHom κΩ)) ⟶ A.X) (k : ℕ),
      Φ (x ^ k) = Φ x ^ k := by
    intro x k
    induction k with
    | zero => rw [pow_zero, pow_zero, Φone]
    | succ k ih => rw [pow_succ, pow_succ, Φmul, ih]
  let r : T₀ ⟶ Over.mk u := Over.homMk gen rfl
  have hrP : r ≫ Pt = Φ P := by
    ext
    exact hl1
  have hPt : Pt ^ n = 1 := by
    apply Over.OverMorphism.ext
    apply AbelianBadPlaces.val_unique M.G.hom (L := Ω)
    · have e1 : r ≫ Pt ^ n = 1 := by
        rw [MonObj.comp_pow, hrP, ← Φpow, hP, Φone]
      have e2 := congrArg Over.Hom.left e1
      rw [AbelianBadPlaces.over_one_left] at e2
      rw [AbelianBadPlaces.over_one_left]
      change gen ≫ (Pt ^ n).left = gen ≫ u ≫ η[M.G].left
      rw [← Category.assoc]
      exact e2
    · rw [Over.w, Over.w]
  have hτu : Spec.map (CommRingCat.ofHom τ) ≫ u = u := by
    simp only [u, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hτφ]
  have key := AbelianBadPlaces.inertia_fixes_torsion M.G u τ hτu hres n hn Pt hPt
  have hkey : Spec.map (CommRingCat.ofHom τ) ≫ l = l := congrArg Over.Hom.left key
  have hgen : gen ≫ Spec.map (CommRingCat.ofHom τ) =
      Spec.map (CommRingCat.ofHom σ) ≫ gen := by
    simp only [gen, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hσO]
  have hfin : Spec.map (CommRingCat.ofHom σ) ≫ P.left ≫ M.j = P.left ≫ M.j := by
    rw [← hl1, ← Category.assoc, ← hgen, Category.assoc, hkey]
  ext
  apply M.hinj
  · exact (Over.w (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom κΩ)))
      (V := Over.mk (Spec.map (CommRingCat.ofHom κΩ))) _ hσK ≫ P)).trans (Over.w P).symm
  · simpa using hfin

end DotTwoMerel

end Src_DotTwoAlpogeGenericInertiaDraft

section Src_DotTwoCharZeroPolarizationSeedDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization MerelFD.Cube
open TopologicalSpace

namespace DotTwoMerel.CharZeroRank
universe u
noncomputable section

theorem principal_colon_of_ufd {A : Type u} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (a b : A) :
    ((Ideal.span {a}).colon (Ideal.span {b})).IsPrincipal := by
  by_cases hb : b = 0
  · subst b
    refine ⟨⟨1, ?_⟩⟩
    ext r
    simp [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton]
  · letI : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
    obtain ⟨d, hd⟩ := dvd_lcm_right a b
    refine ⟨⟨d, ?_⟩⟩
    ext r
    rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    have he : lcm a b ∣ r * b ↔ d ∣ r := by
      rw [hd, mul_comm r b, mul_dvd_mul_iff_left hb]
    exact ⟨fun h => he.mp (lcm_dvd h (dvd_mul_left b r)),
      fun h => (dvd_lcm_left a b).trans (he.mpr h)⟩

section Divisors
variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
variable (hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))

include hUFD in
theorem pole_ideal_of_ufd (a : X.functionField) :
    ∃ H : X.IdealSheafData, PrincipalStalks H ∧ ∀ x : X, stalkIdeal H x = denomAt a x := by
  obtain ⟨H, he⟩ := exists_ideal_of_charts _ (denomAt_locally a)
  refine ⟨H, ?_, he⟩
  intro x
  letI := hUFD x
  obtain ⟨b, c, hc, ha⟩ := exists_stalk_fraction a x
  rw [he, denomAt_eq_colon a x b c hc ha]
  exact (principal_colon_of_ufd c b).principal

include hUFD in
theorem affine_boundary_of_ufd [X.IsSeparated] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    ∃ D : Movable X, D.val.support.compl = U := by
  have hPiece (x : X) (hx : x ∈ (U : Set X)ᶜ) :
      ∃ D : Movable X, x ∈ D.val.support ∧ (D.val.support : Set X) ⊆ (U : Set X)ᶜ := by
    obtain ⟨z, hz⟩ := not_forall.mp (mt (mem_affine_iff hU x).mpr hx)
    obtain ⟨H, hp, he⟩ := pole_ideal_of_ufd hUFD (X.germToFunctionField U z)
    have hu (y : X) (hy : y ∈ U) : y ∉ H.support := by
      rw [← stalkIdeal_eq_top_iff_notMem_support, he, denomAt_eq_top_iff]
      exact (mem_affine_iff hU y).mp hy z
    have hn : (H.support : Set X) ≠ Set.univ := by
      obtain ⟨y, hy⟩ := (show Nonempty U from inferInstance).some
      exact Set.nonempty_compl.mp ⟨y, hu y hy⟩
    refine ⟨⟨H, hp, hn⟩, ?_, fun y hy h => hu y h hy⟩
    change x ∈ H.support
    by_contra h
    have htop := (stalkIdeal_eq_top_iff_notMem_support H x).mpr h
    rw [he, denomAt_eq_top_iff] at htop
    exact hz htop
  obtain ⟨D, hD⟩ := realize_support (U : Set X)ᶜ U.isOpen.isClosed_compl hPiece
  refine ⟨D, TopologicalSpace.Opens.ext ?_⟩
  change (D.val.support : Set X)ᶜ = _
  rw [hD, compl_compl]
end Divisors

theorem symmetric_seed_of_ufd {k : Type u} [Field k] [IsAlgClosed k]
    {A : Over (Spec (.of k))} [IsProper A.hom] [GeometricallyConnected A.hom]
    [GeometricallyReduced A.hom] [IsIntegral A.left] (G : PointLaw A)
    (hUFD : ∀ x : A.left, UniqueFactorizationMonoid (A.left.presheaf.stalk x)) :
    ∃ (D : Movable A.left) (L : GermLine A.left), SymmetricPair G L D.val ∧
      (∀ x : A.left, ∃ b : Coeff A.left, IsSection L b ∧ IsUnit (b x)) := by
  let _ : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  let _ : AlgebraicGeometry.IsNoetherian A.left := ⟨⟩
  have : A.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from A.hom]
    infer_instance
  let x : A.left := Classical.arbitrary _
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : A.left.Opens) from trivial)
  let _ : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨D, hD⟩ := affine_boundary_of_ufd hUFD hU
  obtain ⟨L, a, ha, hstalk⟩ := exists_cartier_line D
  obtain ⟨E, M, hS⟩ := symmetrize G D (hD.symm ▸ hU) L ⟨a, ha, hstalk⟩
  have hm (a b c : A ⟶ A) : Trivial (mixedLine G M a b c) := cube_symmetric G M E hS a b c
  exact ⟨E * E, M * M, hS.square, free_square_of_mixed G E M hS (fun b z => hm _ _ _)⟩
end
end DotTwoMerel.CharZeroRank

end Src_DotTwoCharZeroPolarizationSeedDraft

section Src_DotTwoChevalleyPort004

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace

universe u

namespace R1NeronObjE7

open AlgebraicGeometry CategoryTheory RingHom

section descend

variable {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}

theorem appLE_basicOpen_basicOpen
    (hPa : StableUnderCompositionWithLocalizationAwayTarget P) (hPl : LocalizationAwayPreserves P)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.affineOpens) (V : X.affineOpens)
    (e : V.1 ≤ f ⁻¹ᵁ U.1) (h : P (f.appLE U V e).hom)
    (r : Γ(Y, U)) (s : Γ(X, X.basicOpen (f.appLE U V e r)))
    (e' : X.basicOpen s ≤ f ⁻¹ᵁ Y.basicOpen r) :
    P (f.appLE (Y.basicOpen r) (X.basicOpen s) e').hom :=
  AlgebraicGeometry.SmoothDimensionCharts.appLE_basicOpen_basicOpen
    (P := P) hPa hPl f U V e h r s e'

end descend

theorem eq_of_isStandardSmoothOfRelativeDimension_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    {n n' : ℕ}
    (U : Y.affineOpens) (V : X.affineOpens) (hx : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U.1)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n)
    (U' : Y.affineOpens) (V' : X.affineOpens) (hx' : x ∈ V'.1) (e' : V'.1 ≤ f ⁻¹ᵁ U'.1)
    (h' : (f.appLE U' V' e').hom.IsStandardSmoothOfRelativeDimension n') : n = n' :=
  AlgebraicGeometry.SmoothDimensionCharts.eq_of_isStandardSmoothOfRelativeDimension_appLE
    f x U V hx e h U' V' hx' e' h'

theorem exists_chart {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
    ∃ (n : ℕ) (U : Y.affineOpens) (V : X.affineOpens) (_ : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U.1),
      (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n :=
  AlgebraicGeometry.SmoothDimensionCharts.exists_chart f x

theorem exists_smoothOfRelativeDimension_of_preconnectedSpace {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Smooth f] [PreconnectedSpace X] : ∃ n : ℕ, SmoothOfRelativeDimension n f := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, ⟨fun x => (IsEmpty.false x).elim⟩⟩
  obtain ⟨n₀, U₀, V₀, hx₀, e₀, h₀⟩ := exists_chart f x₀
  let S : Set X := {x | ∃ (U : Y.affineOpens) (V : X.affineOpens) (_ : x ∈ V.1)
    (e : V.1 ≤ f ⁻¹ᵁ U.1), (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n₀}
  have hSopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U, V, hxV, e, h⟩
    exact ⟨V.1, fun y hy => ⟨U, V, hy, e, h⟩, V.1.isOpen, hxV⟩
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hxS
    obtain ⟨m, U, V, hxV, e, h⟩ := exists_chart f x
    refine ⟨V.1, fun y hy hyS => ?_, V.1.isOpen, hxV⟩
    obtain ⟨U', V', hyV', e', h'⟩ := hyS
    have hm : m = n₀ :=
      eq_of_isStandardSmoothOfRelativeDimension_appLE f y U V hy e h U' V' hyV' e' h'
    subst hm
    exact hxS ⟨U, V, hxV, e, h⟩
  have hS : S = Set.univ := IsClopen.eq_univ ⟨hSclosed, hSopen⟩ ⟨x₀, U₀, V₀, hx₀, e₀, h₀⟩
  refine ⟨n₀, ⟨fun x => ?_⟩⟩
  have hxS : x ∈ S := hS ▸ Set.mem_univ x
  obtain ⟨U, V, hxV, e, h⟩ := hxS
  exact ⟨U.1, U.2, V.1, V.2, hxV, e, h⟩

end R1NeronObjE7

end Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace
universe u
open AlgebraicGeometry CategoryTheory in
theorem AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [PreconnectedSpace X] :
    ∃ n : ℕ, SmoothOfRelativeDimension n f :=
  R1NeronObjE7.exists_smoothOfRelativeDimension_of_preconnectedSpace f
end
end ProofImplementation

end Src_DotTwoChevalleyPort004

section Src_DotTwoChevalleyPort009

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

omit [IsIntegral X] in
private theorem eqToHom_stalk_eq_stalkCongr'
    {x x' : X} (h : x = x') :
    eqToHom (congrArg (fun z => X.presheaf.stalk z) h) =
      (X.presheaf.stalkCongr (.of_eq h)).hom := by
  subst x'
  simp only [eqToHom_refl, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl]

theorem functionFieldMap_comp_germToFunctionField
    (f : Y ⟶ X) (hf : DenseRange f) (U : X.Opens)
    [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    (f.functionFieldMap hf).comp (X.germToFunctionField U).hom =
      (Y.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom := by
  let h : genericPoint X = f (genericPoint Y) := (f.map_genericPoint_of_denseRange hf).symm
  have hEq : eqToHom (show X.presheaf.stalk (genericPoint X) =
      X.presheaf.stalk (f (genericPoint Y)) by
        rw [f.map_genericPoint_of_denseRange hf]) =
      (X.presheaf.stalkCongr (.of_eq h)).hom :=
    eqToHom_stalk_eq_stalkCongr' h
  unfold functionFieldMap
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  apply congrArg CommRingCat.Hom.hom
  rw [hEq]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  rw [← Category.assoc]
  erw [TopCat.Presheaf.germ_stalkSpecializes]
  exact f.germ_stalkMap U (genericPoint Y)
    (((genericPoint_spec Y).mem_open_set_iff (f ⁻¹ᵁ U).isOpen).mpr
      (by
        obtain ⟨y⟩ := (inferInstance : Nonempty (f ⁻¹ᵁ U))
        exact ⟨y.val, Set.mem_univ y.val, y.property⟩))

theorem functionFieldMap_algebraMap_stalk
    (f : Y ⟶ X) (hf : DenseRange f) (y : Y) (a : X.presheaf.stalk (f y)) :
    f.functionFieldMap hf (algebraMap (X.presheaf.stalk (f y)) X.functionField a) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (f.stalkMap y a) := by
  obtain ⟨U, hy, aU, haU⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  rw [← haU, X.algebraMap_germ_eq_germToFunctionField hy aU]
  have hgeneric := congrArg
    (fun q : Γ(X, U) →+* Y.functionField => q aU)
    (f.functionFieldMap_comp_germToFunctionField hf U)
  have hstalk := ConcreteCategory.congr_hom (f.germ_stalkMap U y hy) aU
  change f.stalkMap y (X.presheaf.germ U (f y) hy aU) =
    Y.presheaf.germ (f ⁻¹ᵁ U) y hy (f.app U aU) at hstalk
  rw [hstalk, Y.algebraMap_germ_eq_germToFunctionField hy (f.app U aU)]
  exact hgeneric

theorem functionFieldMap_mem_stalk_range_iff_of_isOpenImmersion
    (f : Y ⟶ X) [IsOpenImmersion f] (hf : DenseRange f) (y : Y)
    (a : X.functionField) :
    f.functionFieldMap hf a ∈ (algebraMap (Y.presheaf.stalk y) Y.functionField).range ↔
      a ∈ (algebraMap (X.presheaf.stalk (f y)) X.functionField).range := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (f.stalkMap y)).2 b
    refine ⟨c, (f.functionFieldMap hf).injective ?_⟩
    rw [f.functionFieldMap_algebraMap_stalk hf y c, hc]
    exact hb
  · rintro ⟨b, hb⟩
    refine ⟨f.stalkMap y b, ?_⟩
    rw [← f.functionFieldMap_algebraMap_stalk hf y b, hb]

end AlgebraicGeometry.Scheme.Hom

end

end Src_DotTwoChevalleyPort009

section Src_DotTwoChevalleyPort022

section ProofImplementation

namespace AlgebraicCurves.Foundations.FieldTheory.Proofs
namespace Algebra_TensorProduct_nilradical_isPrime_of_isAlgebraic_of_forall_isSeparable_mem_range

open scoped TensorProduct

namespace P2mGeomIrred

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]

theorem main [Algebra.IsAlgebraic K Ω]
    (hsc : ∀ y : L, IsSeparable K y → y ∈ (algebraMap K L).range) :
    (nilradical (L ⊗[K] Ω)).IsPrime := by
  classical
  obtain ⟨q, hq⟩ := ExpChar.exists K
  set Ωs : IntermediateField K Ω := separableClosure K Ω with hΩs
  have hF : IsField (L ⊗[K] Ωs) :=
    Algebra.TensorProduct.isField_of_isSeparable_of_forall_isSeparable_mem_range K L Ωs hsc
  let : Field (L ⊗[K] Ωs) := hF.toField
  let ι : L ⊗[K] Ωs →ₐ[K] L ⊗[K] Ω := Algebra.TensorProduct.map (AlgHom.id K L) Ωs.val
  have hι : Function.Injective ι := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := L)
      (Ωs.val.toLinearMap) Subtype.val_injective
    intro a b hab
    apply h
    change ι a = ι b
    exact hab
  have : Nontrivial (L ⊗[K] Ω) :=
    (Algebra.TensorProduct.includeLeft_injective (R := K) (A := L) (B := Ω) (S := K)
      (algebraMap K Ω).injective).nontrivial
  have : ExpChar (L ⊗[K] Ω) q :=
    expChar_of_injective_algebraMap (algebraMap K (L ⊗[K] Ω)).injective q
  have hmono : ∀ (t : L ⊗[K] Ω) (n m : ℕ), t ^ q ^ n ∈ ι.range → t ^ q ^ (n + m) ∈ ι.range := by
    intro t n m ht
    have : t ^ q ^ (n + m) = (t ^ q ^ n) ^ q ^ m := by rw [← pow_mul, ← pow_add]
    rw [this]
    exact pow_mem ht _
  have hpow : ∀ t : L ⊗[K] Ω, ∃ n : ℕ, t ^ q ^ n ∈ ι.range := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul l ω =>
      obtain ⟨n, y, hy⟩ := (isPurelyInseparable_iff_pow_mem Ωs q).mp inferInstance ω
      refine ⟨n, (l ^ q ^ n) ⊗ₜ[K] y, ?_⟩
      change ι ((l ^ q ^ n) ⊗ₜ[K] y) = _
      rw [Algebra.TensorProduct.tmul_pow]
      simp only [ι, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      congr 1
    | add a b ha hb =>
      obtain ⟨n, ha⟩ := ha
      obtain ⟨m, hb⟩ := hb
      refine ⟨n + m, ?_⟩
      rw [add_pow_expChar_pow]
      refine add_mem (hmono a n m ha) ?_
      rw [add_comm n m]
      exact hmono b m n hb
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : L ⊗[K] Ω) ∈ nilradical (L ⊗[K] Ω) := htop ▸ Submodule.mem_top
    rw [mem_nilradical] at h1
    obtain ⟨N, hN⟩ := h1
    rw [one_pow] at hN
    exact one_ne_zero hN
  · intro a b hab
    rw [mem_nilradical] at hab
    obtain ⟨N, hN⟩ := hab
    obtain ⟨n, α, hα⟩ := hpow a
    obtain ⟨m, β, hβ⟩ := hpow b
    replace hα : ι α = a ^ q ^ n := hα
    replace hβ : ι β = b ^ q ^ m := hβ
    have hα' : ι (α ^ q ^ m) = a ^ q ^ (n + m) := by
      rw [map_pow, hα, ← pow_mul, ← pow_add]
    have hβ' : ι (β ^ q ^ n) = b ^ q ^ (n + m) := by
      rw [map_pow, hβ, ← pow_mul, ← pow_add, add_comm]
    have h0 : (α ^ q ^ m * β ^ q ^ n) ^ N = 0 := by
      apply hι
      rw [map_pow, map_mul, hα', hβ', ← mul_pow, ← pow_mul, mul_comm (q ^ (n + m)) N, pow_mul,
        hN, zero_pow (pow_ne_zero _ (expChar_pos K q).ne'), map_zero]
    have h1 : α ^ q ^ m * β ^ q ^ n = 0 := pow_eq_zero_iff'.mp h0 |>.1
    rcases mul_eq_zero.mp h1 with h | h
    · left
      rw [mem_nilradical]
      refine ⟨q ^ (n + m), ?_⟩
      rw [← hα', h, map_zero]
    · right
      rw [mem_nilradical]
      refine ⟨q ^ (n + m), ?_⟩
      rw [← hβ', h, map_zero]

end P2mGeomIrred

universe u v w

end Algebra_TensorProduct_nilradical_isPrime_of_isAlgebraic_of_forall_isSeparable_mem_range
end Proofs
end FieldTheory
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.FieldTheory AlgebraicCurves.Foundations.FieldTheory.Proofs AlgebraicCurves.Foundations.FieldTheory.Proofs.Algebra_TensorProduct_nilradical_isPrime_of_isAlgebraic_of_forall_isSeparable_mem_range
open scoped TensorProduct
universe u v w
theorem
  Algebra.TensorProduct.nilradical_isPrime_of_isAlgebraic_of_forall_isSeparable_mem_range
    (K : Type u) (L : Type v) (Ω : Type w) [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (hsc : ∀ y : L, IsSeparable K y → y ∈ (algebraMap K L).range) :
    (nilradical (L ⊗[K] Ω)).IsPrime :=
  P2mGeomIrred.main hsc
end
end ProofImplementation

end Src_DotTwoChevalleyPort022

section Src_DotTwoChevalleyPort038

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

end SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing
theorem AlgebraicGeometry.SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [SmoothOfRelativeDimension 1 f]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  classical
  obtain ⟨U, hU, V, hV, hxV, hle, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have hfxU : f.base x ∈ U := hle hxV
  obtain rfl : U = ⊤ := top_le_iff.mp fun y _ => by
    rw [Subsingleton.elim y (f.base x)]; exact hfxU
  let e : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  let ψ : k →+* Γ(X, V) := (f.appLE ⊤ V hle).hom.comp e.toRingHom
  have hψ : ψ.IsStandardSmoothOfRelativeDimension 1 :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ e hstd
  let halgebra : Algebra k Γ(X, V) := ψ.toAlgebra
  have hsmooth : Algebra.IsStandardSmoothOfRelativeDimension 1 k Γ(X, V) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp hψ
  have hmax : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.IsMaximal :=
    hV.primeIdealOf_isMaximal_of_isClosed ⟨x, hxV⟩ hx
  obtain ⟨hdom, hdvr⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.isDiscreteValuationRing_localization_atPrime
      (k := k) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let halgebraStalk : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    (X.presheaf.germ V x hxV).hom.toAlgebra
  have hlocalization := hV.isLocalization_stalk ⟨x, hxV⟩
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (IsLocalization.algEquiv (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
      (Localization.AtPrime (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) (X.presheaf.stalk x)).toRingEquiv
end
end ProofImplementation

end Src_DotTwoChevalleyPort038

section Src_DotTwoChevalleyPort049

universe u v

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
open Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType

theorem RingHom.ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (hint : f.IsIntegral) (hinj : Function.Injective f) :
    ringKrullDim R = ringKrullDim S := by
  algebraize [f]
  exact P2mDimFormula.ringKrullDim_eq_of_isIntegral_of_injective hinj

theorem FractionRing.exists_transcendental_finiteDimensional
    (k : Type u) (A : Type v) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (hA : ringKrullDim A = 1) :
    ∃ x : FractionRing A, Transcendental k x ∧
      FiniteDimensional (IntermediateField.adjoin k ({x} : Set (FractionRing A)))
        (FractionRing A) := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  have hs : s = 1 := by
    have h := RingHom.ringKrullDim_eq_of_isIntegral_of_injective g.toRingHom
      (RingHom.Finite.to_isIntegral hfin) hinj
    rw [P2mDimFormula.ringKrullDim_mvPolynomial_fin, hA] at h
    have h' : ((s : ℕ∞) : WithBot ℕ∞) = ((1 : ℕ) : ℕ∞) := h
    have h'' : (s : ℕ∞) = ((1 : ℕ) : ℕ∞) := WithBot.coe_injective h'
    exact_mod_cast h''
  subst hs
  set L := FractionRing A
  let R := MvPolynomial (Fin 1) k
  let x₀ : A := g (MvPolynomial.X 0)
  let x : L := algebraMap A L x₀
  have haeval : MvPolynomial.aeval (fun i : Fin 1 => g (MvPolynomial.X i)) = g :=
    (MvPolynomial.aeval_unique g).symm
  have hind : AlgebraicIndependent k (fun i : Fin 1 => g (MvPolynomial.X i)) := by
    rw [algebraicIndependent_iff_injective_aeval, haeval]
    exact hinj
  have hx₀ : Transcendental k x₀ := hind.transcendental 0
  have hx : Transcendental k x :=
    (transcendental_algebraMap_iff (IsFractionRing.injective A L)).mpr hx₀
  refine ⟨x, hx, ?_⟩
  set E := IntermediateField.adjoin k ({x} : Set L)
  let : Algebra R A := g.toRingHom.toAlgebra
  have : Module.Finite R A := hfin
  have hxE : x ∈ E := IntermediateField.mem_adjoin_simple_self k x
  have hgen : (IsScalarTower.toAlgHom k A L).comp g = MvPolynomial.aeval (fun _ : Fin 1 => x) := by
    apply MvPolynomial.algHom_ext
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (MvPolynomial.aeval_X (R := k) (fun _ : Fin 1 => x) 0).symm
  have hrange : ∀ r : R, algebraMap A L (algebraMap R A r) ∈ (algebraMap E L).range := by
    intro r
    have h1 : algebraMap A L (algebraMap R A r) = MvPolynomial.aeval (fun _ : Fin 1 => x) r := by
      rw [← hgen]; rfl
    have h2 : MvPolynomial.aeval (fun _ : Fin 1 => x) r ∈ E.toSubalgebra := by
      have hr : MvPolynomial.aeval (fun _ : Fin 1 => x) r ∈
          (MvPolynomial.aeval (R := k) (fun _ : Fin 1 => x)).range := ⟨r, rfl⟩
      rw [← Algebra.adjoin_range_eq_range_aeval] at hr
      exact (Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact hxE) : _ ≤ E.toSubalgebra) hr
    rw [h1]
    exact ⟨⟨_, h2⟩, rfl⟩
  have hfd := RingHom.finiteDimensional_adjoin_range_of_finite_of_forall_mem_range
    (R := R) (S := A) (E := E) (K := L) (algebraMap A L) hrange
  have htop : IntermediateField.adjoin E (Set.range (algebraMap A L)) = ⊤ := by
    rw [eq_top_iff]
    intro l _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) l
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
  rw [htop] at hfd
  exact LinearEquiv.finiteDimensional
    (IntermediateField.topEquiv (F := E) (E := L)).toLinearEquiv

end Src_DotTwoChevalleyPort049

section Src_DotTwoCoalgebraFiniteSetDraft

open scoped TensorProduct

namespace DotTwoMerel
universe u v
variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C]

private def coalgebraTensorSpan (D : Submodule k C) : Submodule k (C ⊗[k] C) :=
  Submodule.span k {t : C ⊗[k] C | ∃ a ∈ D, ∃ b ∈ D, t = a ⊗ₜ[k] b}

private theorem coalgebraTensorSpan_mono {D E : Submodule k C} (h : D ≤ E) :
    coalgebraTensorSpan D ≤ coalgebraTensorSpan E := by
  apply Submodule.span_mono
  rintro t ⟨a, ha, b, hb, ht⟩
  exact ⟨a, h ha, b, h hb, ht⟩

private theorem mem_coalgebraTensorSpan_top (t : C ⊗[k] C) :
    t ∈ coalgebraTensorSpan (⊤ : Submodule k C) := by
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul a b => exact Submodule.subset_span ⟨a, Submodule.mem_top, b, Submodule.mem_top, rfl⟩
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb

theorem exists_finiteSubcoalgebra_containing_finset [Coalgebra k C] (s : Finset C) :
    ∃ D : Submodule k C, FiniteDimensional k D ∧
      (∀ x ∈ s, x ∈ D) ∧
      ∀ x ∈ D, Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : C ⊗[k] C | ∃ a ∈ D, ∃ b ∈ D, t = a ⊗ₜ[k] b} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨⊥, inferInstance, by simp, ?_⟩
      intro x hx
      rw [(Submodule.mem_bot k).mp hx, map_zero]
      exact Submodule.zero_mem _
  | insert a s ha ih =>
      obtain ⟨D, hDfin, hsD, hD⟩ := ih
      obtain ⟨E, _, hEfin, haE, hE⟩ :=
        Coalgebra.exists_finiteDimensional_le_comul_mem_span (⊤ : Submodule k C)
          (fun x _ => mem_coalgebraTensorSpan_top (Coalgebra.comul (R := k) x))
          a Submodule.mem_top
      letI : FiniteDimensional k D := hDfin
      letI : FiniteDimensional k E := hEfin
      refine ⟨E ⊔ D, inferInstance, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (le_sup_left : E ≤ E ⊔ D) haE
        · exact (le_sup_right : D ≤ E ⊔ D) (hsD x hx)
      · intro x hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
        rw [map_add]
        exact Submodule.add_mem _
          (coalgebraTensorSpan_mono (le_sup_left : E ≤ E ⊔ D) (hE y hy))
          (coalgebraTensorSpan_mono (le_sup_right : D ≤ E ⊔ D) (hD z hz))

end DotTwoMerel

end Src_DotTwoCoalgebraFiniteSetDraft

section Src_DotTwoFiniteFieldSchemeFrobeniusCoreDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel

noncomputable section

private theorem exists_finiteFieldSchemeFrobenius_affineCharts
    {k : Type} [Field k] [Fintype k] (X : Over (Spec (CommRingCat.of k))) :
    ∃ F : X ⟶ X, ∀ i : X.left.affineOpenCover.I₀,
      X.left.affineOpenCover.f i ≫ F.left =
        FiniteFieldAffineFrobenius.act X (X.left.affineOpenCover.f i) := by
  let U := X.left.affineOpenCover
  let localF (i : U.I₀) : U.openCover.X i ⟶ X.left := FiniteFieldAffineFrobenius.act X (U.f i)
  have hlocal (i j : U.I₀) :
      pullback.fst (U.f i) (U.f j) ≫ localF i =
        pullback.snd (U.f i) (U.f j) ≫ localF j := by
    let W := (pullback (U.f i) (U.f j)).affineOpenCover
    apply W.openCover.hom_ext
    intro l
    let a := W.f l ≫ pullback.fst (U.f i) (U.f j)
    let b := W.f l ≫ pullback.snd (U.f i) (U.f j)
    have hab : a ≫ U.f i = b ≫ U.f j := by
      simp only [a, b, Category.assoc, pullback.condition]
    calc
      W.f l ≫ (pullback.fst (U.f i) (U.f j) ≫ localF i) =
          FiniteFieldAffineFrobenius.act X (a ≫ U.f i) :=
        (Category.assoc _ _ _).symm.trans (FiniteFieldAffineFrobenius.act_nat X a (U.f i))
      _ = FiniteFieldAffineFrobenius.act X (b ≫ U.f j) := congrArg (FiniteFieldAffineFrobenius.act X) hab
      _ = W.f l ≫ (pullback.snd (U.f i) (U.f j) ≫ localF j) :=
        ((Category.assoc _ _ _).symm.trans (FiniteFieldAffineFrobenius.act_nat X b (U.f j))).symm
  let f := U.openCover.glueMorphisms localF hlocal
  have hf (i : U.I₀) : U.f i ≫ f = FiniteFieldAffineFrobenius.act X (U.f i) :=
    U.openCover.ι_glueMorphisms localF hlocal i
  have hfS : f ≫ X.hom = X.hom := by
    apply U.openCover.hom_ext
    change ∀ i : U.I₀, U.f i ≫ (f ≫ X.hom) = U.f i ≫ X.hom
    intro i
    calc
      U.f i ≫ (f ≫ X.hom) = (U.f i ≫ f) ≫ X.hom := (Category.assoc _ _ _).symm
      _ = FiniteFieldAffineFrobenius.act X (U.f i) ≫ X.hom :=
        congrArg (fun t => t ≫ X.hom) (hf i)
      _ = U.f i ≫ X.hom :=
        (Category.assoc _ _ _).trans (FiniteFieldAffineFrobenius.base _)
  let F : X ⟶ X := Over.homMk f hfS
  exact ⟨F, hf⟩

theorem exists_finiteFieldSchemeFrobenius
    {k : Type} [Field k] [Fintype k] (X : Over (Spec (CommRingCat.of k))) :
    ∃ F : X ⟶ X, ∀ (A : CommRingCat) (x : Spec A ⟶ X.left),
      x ≫ F.left = FiniteFieldAffineFrobenius.act X x := by
  obtain ⟨F, hf⟩ := exists_finiteFieldSchemeFrobenius_affineCharts X
  refine ⟨F, fun R x => ?_⟩
  let U := X.left.affineOpenCover
  let f := F.left
  change x ≫ f = FiniteFieldAffineFrobenius.act X x
  apply Scheme.hom_ext_of_forall
  intro z
  let i := U.idx (x z)
  let j := U.f i
  let S := x ⁻¹ᵁ j.opensRange
  refine ⟨S, U.covers (x z), ?_⟩
  let V := (S : Scheme).affineOpenCover
  have e (l : V.I₀) : V.f l ≫ S.ι ≫ x ≫ f = V.f l ≫ S.ι ≫ FiniteFieldAffineFrobenius.act X x := by
    let a := V.f l ≫ S.ι
    have hs : Set.range (a ≫ x) ⊆ Set.range j := by
      rintro _ ⟨v, rfl⟩
      exact (V.f l v).2
    let b := IsOpenImmersion.lift j (a ≫ x) hs
    have hb : b ≫ j = a ≫ x := IsOpenImmersion.lift_fac _ _ _
    have hfj : j ≫ f = FiniteFieldAffineFrobenius.act X j := hf i
    rw [← Category.assoc, ← Category.assoc (V.f l) S.ι, ← Category.assoc,
      FiniteFieldAffineFrobenius.act_nat, ← hb, Category.assoc, hfj, FiniteFieldAffineFrobenius.act_nat]
  exact V.openCover.hom_ext _ _ e

end

end DotTwoMerel

end Src_DotTwoFiniteFieldSchemeFrobeniusCoreDraft

section Src_DotTwoFlatImagePropertiesDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel.FlatImagePropertiesDraft
noncomputable section
universe u

open ProperImageFactorizationDraft

theorem geometric_properties_of_dominant
    {k : Type u} [Field k] {X P : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (g : P ⟶ Spec (CommRingCat.of k))
    (a : X ⟶ P) (ha : a ≫ g = f)
    [GeometricallyConnected f] [GeometricallyReduced f]
    [IsSchemeTheoreticallyDominant a] [QuasiCompact a] :
    GeometricallyConnected g ∧ GeometricallyReduced g := by
  constructor
  · constructor
    intro K _ y Z zP zK sq
    let _ : Flat y := inferInstance
    let _ : Flat zP := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    let a' := pullback.snd a zP
    have sq' : IsPullback (pullback.fst a zP) (a' ≫ zK) f y := by
      rw [← ha]
      exact (IsPullback.of_hasPullback a zP).paste_vert sq
    let _ : ConnectedSpace ↥(pullback a zP : Scheme.{u}) :=
      GeometricallyConnected.geometrically_connectedSpace (f := f) y _ _ sq'
    have hc := (isConnected_range a'.continuous).closure
    rw [a'.denseRange.closure_range] at hc
    exact connectedSpace_iff_univ.mpr hc
  · constructor
    intro K _ y Z zP zK sq
    let _ : Flat y := inferInstance
    let _ : Flat zP := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    let a' := pullback.snd a zP
    have sq' : IsPullback (pullback.fst a zP) (a' ≫ zK) f y := by
      rw [← ha]
      exact (IsPullback.of_hasPullback a zP).paste_vert sq
    let _ : IsReduced (pullback a zP) :=
      GeometricallyReduced.geometrically_isReduced (f := f) y _ _ sq'
    exact IsSchemeTheoreticallyDominant.isReduced a'

def fibreMap {X Y S U : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (q : U ⟶ S)
    (a : X ⟶ Y) (ha : a ≫ g = f) : pullback f q ⟶ pullback g q :=
  pullback.lift (pullback.fst f q ≫ a) (pullback.snd f q)
    (by rw [Category.assoc, ha, pullback.condition])

@[simp]
theorem fibreMap_fst {X Y S U : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (q : U ⟶ S)
    (a : X ⟶ Y) (ha : a ≫ g = f) :
    fibreMap f g q a ha ≫ pullback.fst g q = pullback.fst f q ≫ a :=
  pullback.lift_fst _ _ _

@[simp]
theorem fibreMap_fst_assoc {X Y S U : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (q : U ⟶ S)
    (a : X ⟶ Y) (ha : a ≫ g = f) {W : Scheme.{u}} (h : Y ⟶ W) :
    fibreMap f g q a ha ≫ pullback.fst g q ≫ h = pullback.fst f q ≫ a ≫ h := by
  simpa only [Category.assoc] using eq_whisker (fibreMap_fst f g q a ha) h

@[simp]
theorem fibreMap_snd {X Y S U : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (q : U ⟶ S)
    (a : X ⟶ Y) (ha : a ≫ g = f) :
    fibreMap f g q a ha ≫ pullback.snd g q = pullback.snd f q :=
  pullback.lift_snd _ _ _

@[simp]
theorem fibreMap_snd_assoc {X Y S U : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (q : U ⟶ S)
    (a : X ⟶ Y) (ha : a ≫ g = f) {W : Scheme.{u}} (h : U ⟶ W) :
    fibreMap f g q a ha ≫ pullback.snd g q ≫ h = pullback.snd f q ≫ h := by
  simpa only [Category.assoc] using eq_whisker (fibreMap_snd f g q a ha) h

theorem proper_of_geometric_dominant_factor
    {X P H B S U : Scheme.{u}} (f : X ⟶ S) (g : P ⟶ S) (h : H ⟶ S) (t : U ⟶ S)
    (a : X ⟶ P) (i : P ⟶ H) (ha : a ≫ g = f) (hi : i ≫ h = g)
    [IsSchemeTheoreticallyDominant a] [QuasiCompact a]
    [IsClosedImmersion i] [IsSeparated h] [LocallyOfFiniteType h]
    [Surjective t] [Flat t] [QuasiCompact t]
    (b : pullback f t ⟶ B) (j : B ⟶ pullback h t)
    [IsSchemeTheoreticallyDominant b] [IsProper (j ≫ pullback.snd h t)]
    (e : fibreMap f g t a ha ≫ fibreMap g h t i hi = b ≫ j) :
    IsProper g := by
  let a' := fibreMap f g t a ha
  let i' := fibreMap g h t i hi
  let _ : Flat (pullback.fst g t) := inferInstance
  let _ : IsSchemeTheoreticallyDominant a' :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_baseChangeMap f g t a ha).flip
  let _ : IsClosedImmersion i' := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) (isPullback_baseChangeMap g h t i hi).flip inferInstance
  have hp := proper_of_two_dominant_factorizations a' i' b j (pullback.snd h t) e
  have hp' : IsProper (pullback.snd g t) := by
    rw [← fibreMap_snd g h t i hi]
    exact hp
  let _ : IsProper (pullback.snd g t) := hp'
  let Q : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have ht : Q t := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hp₀ := MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @UniversallyClosed) (Q := Q) ht (inferInstance : UniversallyClosed (pullback.snd g t))
  have hs : IsSeparated g := by rw [← hi]; infer_instance
  have hf : LocallyOfFiniteType g := by rw [← hi]; infer_instance
  exact (isProper_iff g).2 ⟨hs, hp₀, hf⟩

end
end DotTwoMerel.FlatImagePropertiesDraft

end Src_DotTwoFlatImagePropertiesDraft

section Src_DotTwoImageNYLL07

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.GeometricallyReduced_of_isReduced_of_perfectField
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v w

namespace F2aux

scoped instance isReduced_isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (IsReduced : ObjectProperty Scheme.{u}) where
  of_iso e _ := isReduced_of_isOpenImmersion e.inv

lemma isReduced_pullback_Spec {k : Type u} [Field k] [PerfectField k]
    {R : CommRingCat.{u}} (g : Spec R ⟶ Spec (CommRingCat.of k)) (hred : IsReduced (Spec R))
    (hft : LocallyOfFiniteType g) (K : Type u) [Field K] [Algebra k K] :
    IsReduced (pullback g (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  algebraize [φ.hom]
  have hft' : Algebra.FiniteType k R := by
    rw [← RingHom.finiteType_algebraMap]
    exact HasRingHomProperty.Spec_iff.mp hft
  have hred' : IsReduced R := (affine_isReduced_iff R).mp hred
  have hKR : IsReduced (K ⊗[k] R) :=
    Algebra.TensorProduct.isReduced_of_perfectField_of_isReduced k R K
  have hRK : IsReduced (R ⊗[k] K) :=
    isReduced_of_injective (Algebra.TensorProduct.comm k R K).toRingHom
      (Algebra.TensorProduct.comm k R K).injective
  have : IsReduced (Spec (CommRingCat.of (R ⊗[k] K))) := (affine_isReduced_iff _).mpr hRK
  let e : pullback (Spec.map φ) (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≅
      Spec (CommRingCat.of (R ⊗[k] K)) :=
    pullbackSpecIso k R K
  exact isReduced_of_isOpenImmersion e.hom

end F2aux

end AlgebraicCurves.Geometry.Schemes.Proofs.GeometricallyReduced_of_isReduced_of_perfectField

universe u

open scoped TensorProduct in
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurves.Geometry.Schemes.Proofs.GeometricallyReduced_of_isReduced_of_perfectField in
open scoped AlgebraicCurves.Geometry.Schemes.Proofs.GeometricallyReduced_of_isReduced_of_perfectField.F2aux in
theorem AlgebraicGeometry.GeometricallyReduced.of_isReduced_of_perfectField {k : Type u}
  [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [IsReduced X] :
    GeometricallyReduced f := by
  refine ⟨(geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms (P := IsReduced)).mpr ?_⟩
  intro K _ _
  apply +allowSynthFailures @IsReduced.of_openCover
    (𝒰 := Scheme.Pullback.openCoverOfLeft X.affineCover f
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  change ∀ i : X.affineCover.I₀, IsReduced
    ((Scheme.Pullback.openCoverOfLeft X.affineCover f
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))).X i)
  intro i
  rw [Scheme.Pullback.openCoverOfLeft_X]
  have hred : IsReduced (X.affineCover.X i) := isReduced_of_isOpenImmersion (X.affineCover.f i)
  have hft : LocallyOfFiniteType (X.affineCover.f i ≫ f) := inferInstance
  exact F2aux.isReduced_pullback_Spec (X.affineCover.f i ≫ f) hred hft K
end ProofImplementation

end Src_DotTwoImageNYLL07

section Src_DotTwoNYLLUFD03

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace RingTheory_Sequence_isWeaklyRegular_of_free_aux

open scoped Pointwise TensorProduct

end RingTheory_Sequence_isWeaklyRegular_of_free_aux
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.RingTheory_Sequence_isWeaklyRegular_of_free_aux
open scoped Pointwise TensorProduct
theorem RingTheory.Sequence.isWeaklyRegular_of_free_aux.{u, v}
    {R : Type u} {M : Type max u v} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Nontrivial M] {s : List R} :
    RingTheory.Sequence.IsWeaklyRegular M s ↔ RingTheory.Sequence.IsWeaklyRegular R s := by
  generalize hn : s.length = n
  induction n generalizing R M with
  | zero =>
      obtain rfl : s = [] := List.length_eq_zero_iff.mp hn
      exact ⟨fun _ => RingTheory.Sequence.IsWeaklyRegular.nil R R,
        fun _ => RingTheory.Sequence.IsWeaklyRegular.nil R M⟩
  | succ n IH =>
    cases s with
    | nil => exact (Nat.succ_ne_zero n hn.symm).elim
    | cons x xs =>
    let e : QuotSMulTop x R ≃ₗ[R] R ⧸ Ideal.span {x} := Submodule.quotEquivOfEq _ _
      (by rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
    let e' := QuotSMulTop.equivQuotTensor x M
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff,
      e.isWeaklyRegular_congr, e'.isWeaklyRegular_congr,
      ← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.span {x}),
      ← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R := R) (R ⧸ Ideal.span {x})]
    refine and_congr isSMulRegular_iff_of_free ?_
    cases subsingleton_or_nontrivial (R ⧸ Ideal.span {x})
    · have : Subsingleton ((R ⧸ Ideal.span {x}) ⊗[R] M) :=
        Module.subsingleton (R ⧸ Ideal.span {x}) _
      exact iff_of_true
        ((RingTheory.Sequence.isWeaklyRegular_iff_Fin ..).mpr fun _ _ _ _ ↦ Subsingleton.elim _ _)
        ((RingTheory.Sequence.isWeaklyRegular_iff_Fin ..).mpr fun _ _ _ _ ↦ Subsingleton.elim _ _)
    exact IH (by simp_all)
end
end ProofImplementation

end Src_DotTwoNYLLUFD03

section Src_DotTwoNaturalFamilyRank

open CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel
universe v u

def naturalPrecompAddHom {C : Type u} [Category.{v} C] (X : C)
    (J : ∀ T : C, AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : C) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    {T U : C} (a : T ⟶ U) :
    let _ := J U
    let _ := J T
    (U ⟶ X) →+ (T ⟶ X) := by
  let _ := J U
  let _ := J T
  exact AddMonoidHom.mk' (fun x => a ≫ x) (hn T U a)

theorem natural_point_family_relation_iff_universal {C : Type u} [Category.{v} C]
    (B X : C) [HasBinaryProduct B X]
    (J : ∀ T : C, AddCommGroup (T ⟶ X))
    (hn : ∀ (T U : C) (a : T ⟶ U) (x y : U ⟶ X),
      a ≫ @Add.add _ (J U).toAdd x y = @Add.add _ (J T).toAdd (a ≫ x) (a ≫ y))
    {n : ℕ} (F : Fin n → NaturalPointFamily B X) (c : Fin n → ℤ) :
    (∀ T : C, ∀ (p : T ⟶ B) (x : T ⟶ X), let _ := J T
      (∑ i, c i • (F i).1 T p x) = 0) ↔
    (let _ := J (B ⨯ X)
     (∑ i, c i • naturalPointFamilyEquiv B X (F i)) = 0) := by
  constructor
  · intro h
    exact h (B ⨯ X) prod.fst prod.snd
  · intro h T p x
    let _ := J T
    let _ := J (B ⨯ X)
    let a := prod.lift p x
    let A := naturalPrecompAddHom X J hn a
    have hmap := congrArg A h
    rw [map_sum, map_zero] at hmap
    simp only [map_zsmul] at hmap
    have h1 (i : Fin n) : A (naturalPointFamilyEquiv B X (F i)) = (F i).1 T p x := by
      change a ≫ (F i).1 (B ⨯ X) prod.fst prod.snd = (F i).1 T p x
      simpa [a] using (F i).2 T (B ⨯ X) a prod.fst prod.snd
    simpa only [h1] using hmap

end DotTwoMerel

end Src_DotTwoNaturalFamilyRank

section Src_DotTwoNeronPort030

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
universe u

end Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
universe u
theorem Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
    (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (S : Type u) [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (p : Ideal S) [p.IsPrime] (Sₚ : Type u) [CommRing Sₚ] [Algebra S Sₚ] [IsLocalization.AtPrime Sₚ
      p] :
    IsDomain Sₚ ∧ IsIntegrallyClosed Sₚ := by
  classical
  have hp : p.IsPrime := inferInstance
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R p
  set Sf := Localization.Away f with hSf
  have : Algebra.IsStandardSmooth R Sf := hstd
  obtain ⟨ι, σ, hσ, hι, ⟨Pr⟩⟩ := (inferInstance : Algebra.IsStandardSmooth R Sf).out
  have : Algebra.IsStandardSmoothOfRelativeDimension Pr.dimension R Sf := ⟨ι, σ, hσ, hι, Pr, rfl⟩
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial Pr.dimension R Sf
  let : Algebra (MvPolynomial (Fin Pr.dimension) R) Sf := g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin Pr.dimension) R) Sf := hg
  have hdisj : Disjoint (Submonoid.powers f : Set S) (p : Set S) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  set q : Ideal Sf := p.map (algebraMap S Sf) with hq
  have hqp : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) Sf p hp
    hdisj
  have hcomap : q.comap (algebraMap S Sf) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) Sf hp hdisj
  have hunit : IsUnit (algebraMap S Sₚ f) := IsLocalization.map_units Sₚ (⟨f, hf⟩ : p.primeCompl)
  let : Algebra Sf Sₚ := (IsLocalization.Away.lift f hunit).toAlgebra
  have : IsScalarTower S Sf Sₚ := IsScalarTower.of_algebraMap_eq fun s => by
    exact (IsLocalization.Away.lift_eq f hunit s).symm
  have hle : Submonoid.powers f ≤ p.primeCompl := by
    rintro _ ⟨k, rfl⟩
    exact fun h => hf (hp.mem_of_pow_mem k h)
  have hloc : IsLocalization (p.primeCompl.map (algebraMap S Sf)) Sₚ :=
    IsLocalization.isLocalization_of_submonoid_le Sf Sₚ (Submonoid.powers f) p.primeCompl hle
  have : IsLocalization.AtPrime Sₚ q := by
    refine IsLocalization.of_le_of_exists_dvd (p.primeCompl.map (algebraMap S Sf)) q.primeCompl ?_
      ?_
    · rintro _ ⟨s, hs, rfl⟩
      change algebraMap S Sf s ∉ q
      intro h
      exact hs (by rw [← hcomap]; exact h)
    · intro n hn
      obtain ⟨⟨s, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) n
      have hm : (m : S) ∉ p := Set.disjoint_left.mp hdisj m.2
      have hs : s ∉ p := by
        intro hs
        apply hn
        have hspec : IsLocalization.mk' Sf s m * algebraMap S Sf m = algebraMap S Sf s :=
          IsLocalization.mk'_spec Sf s m
        have hmem : algebraMap S Sf s ∈ q := Ideal.mem_map_of_mem _ hs
        rw [← hspec] at hmem
        rcases hqp.mem_or_mem hmem with h | h
        · exact h
        · exact absurd (show (m : S) ∈ p by rw [← hcomap]; exact h) hm
      exact ⟨algebraMap S Sf s, ⟨s, hs, rfl⟩, algebraMap S Sf m, (IsLocalization.mk'_spec Sf s
        m).symm⟩
  exact Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
    (MvPolynomial (Fin Pr.dimension) R) Sf q Sₚ
end
end ProofImplementation

end Src_DotTwoNeronPort030

section Src_DotTwoNeronPort038

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace
  Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
universe u v w

theorem isIntegrallyClosed_mvPolynomial_fin (R : Type u) [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (MvPolynomial (Fin n) R)
  | 0 => IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | n + 1 => by
      have := isIntegrallyClosed_mvPolynomial_fin R n
      exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

end Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
universe u v w
open
  Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime in
theorem Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (p : Ideal S) [p.IsPrime] (Sₚ : Type w) [CommRing Sₚ]
    [Algebra S Sₚ] [IsLocalization.AtPrime Sₚ p] :
    IsDomain Sₚ ∧ IsIntegrallyClosed Sₚ := by
  classical
  have hp : p.IsPrime := inferInstance
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R p
  set Sf := Localization.Away f with hSf
  have : Algebra.IsStandardSmooth R Sf := hstd
  obtain ⟨ι, σ, hσ, hι, ⟨Pr⟩⟩ := (inferInstance : Algebra.IsStandardSmooth R Sf).out
  have : Algebra.IsStandardSmoothOfRelativeDimension Pr.dimension R Sf := ⟨ι, σ, hσ, hι, Pr, rfl⟩
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial Pr.dimension R Sf
  let : Algebra (MvPolynomial (Fin Pr.dimension) R) Sf := g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin Pr.dimension) R) Sf := hg
  have hdisj : Disjoint (Submonoid.powers f : Set S) (p : Set S) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  set q : Ideal Sf := p.map (algebraMap S Sf) with hq
  have hqp : q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) Sf p hp hdisj
  have hcomap : q.comap (algebraMap S Sf) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) Sf hp hdisj
  have hunit : IsUnit (algebraMap S Sₚ f) := IsLocalization.map_units Sₚ (⟨f, hf⟩ : p.primeCompl)
  let : Algebra Sf Sₚ := (IsLocalization.Away.lift f hunit).toAlgebra
  have : IsScalarTower S Sf Sₚ := IsScalarTower.of_algebraMap_eq fun s => by
    exact (IsLocalization.Away.lift_eq f hunit s).symm
  have hle : Submonoid.powers f ≤ p.primeCompl := by
    rintro _ ⟨k, rfl⟩
    exact fun h => hf (hp.mem_of_pow_mem k h)
  have hloc : IsLocalization (p.primeCompl.map (algebraMap S Sf)) Sₚ :=
    IsLocalization.isLocalization_of_submonoid_le Sf Sₚ (Submonoid.powers f) p.primeCompl hle
  have : IsLocalization.AtPrime Sₚ q := by
    refine IsLocalization.of_le_of_exists_dvd
      (p.primeCompl.map (algebraMap S Sf)) q.primeCompl ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      change algebraMap S Sf s ∉ q
      intro h
      exact hs (by rw [← hcomap]; exact h)
    · intro n hn
      obtain ⟨⟨s, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) n
      have hm : (m : S) ∉ p := Set.disjoint_left.mp hdisj m.2
      have hs : s ∉ p := by
        intro hs
        apply hn
        have hspec : IsLocalization.mk' Sf s m * algebraMap S Sf m = algebraMap S Sf s :=
          IsLocalization.mk'_spec Sf s m
        have hmem : algebraMap S Sf s ∈ q := Ideal.mem_map_of_mem _ hs
        rw [← hspec] at hmem
        rcases hqp.mem_or_mem hmem with h | h
        · exact h
        · exact absurd (show (m : S) ∈ p by rw [← hcomap]; exact h) hm
      exact ⟨algebraMap S Sf s, ⟨s, hs, rfl⟩, algebraMap S Sf m,
        (IsLocalization.mk'_spec Sf s m).symm⟩
  have : IsIntegrallyClosed (MvPolynomial (Fin Pr.dimension) R) :=
    isIntegrallyClosed_mvPolynomial_fin R Pr.dimension
  exact Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
    (MvPolynomial (Fin Pr.dimension) R) Sf q Sₚ
end
end ProofImplementation

end Src_DotTwoNeronPort038

section Src_DotTwoNeronPort081

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs
namespace IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes

open IsLocalRing

namespace Ws10Flat

theorem colon_bot_quotient_mk_eq {B : Type*} [CommRing B] (I : Ideal B) (y : B) :
    (⊥ : Submodule B (B ⧸ I)).colon {Ideal.Quotient.mk I y} = I.colon {y} := by
  ext r
  have hr : r • Ideal.Quotient.mk I y = Ideal.Quotient.mk I (r * y) := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot, hr,
    Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul]

section Global

variable {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]

theorem isDiscreteValuationRing_localization_of_mem_associatedPrimes
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  classical
  set Bp := Localization.AtPrime P
  have hle := P.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed Bp := isIntegrallyClosed_of_isLocalization Bp P.primeCompl hle
  have hinj : Function.Injective (algebraMap B Bp) := IsLocalization.injective Bp hle
  have hP' : IsAssociatedPrime P (B ⧸ Ideal.span {x}) := hP
  obtain ⟨z, hz⟩ := hP'.eq_radical_colon
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hPJ : P = ((Ideal.span {x}).colon {y}).radical := by
    rw [hz, colon_bot_quotient_mk_eq]
  have hmemP : ∀ m : B, m ∈ P ↔ ∃ k : ℕ, m ^ k * y ∈ Ideal.span {x} := fun m => by
    rw [hPJ]
    simp only [Ideal.mem_radical_iff, Submodule.mem_colon_singleton, smul_eq_mul]
  have hx' : algebraMap B Bp x ≠ 0 := fun e => hx (hinj (by rw [e, map_zero]))
  suffices heq : maximalIdeal Bp =
      ((Ideal.span {algebraMap B Bp x}).colon {algebraMap B Bp y}).radical by
    refine IsIntegrallyClosed.isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes hx' ?_
    change (⊥ : Submodule Bp (Bp ⧸ Ideal.span {algebraMap B Bp x})).IsAssociatedPrime (maximalIdeal
      Bp)
    exact ⟨inferInstance, Ideal.Quotient.mk _ (algebraMap B Bp y),
      by rw [colon_bot_quotient_mk_eq]; exact heq⟩
  apply le_antisymm
  · intro q hq
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl q
    dsimp only at hq ⊢
    have hm : m ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff Bp P m s).mp hq
    obtain ⟨k, hk⟩ := (hmemP m).mp hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
    rw [Ideal.mem_radical_iff]
    refine ⟨k, ?_⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton']
    refine ⟨IsLocalization.mk' Bp c (s ^ k), ?_⟩
    rw [← IsLocalization.mk'_one (M := P.primeCompl) Bp x,
      ← IsLocalization.mk'_one (M := P.primeCompl) Bp y, ← IsLocalization.mk'_pow,
      ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul, hc]
  · refine (Ideal.IsPrime.radical_le_iff inferInstance).mpr (IsLocalRing.le_maximalIdeal ?_)
    intro htop
    have h1 : (1 : Bp) ∈ (Ideal.span {algebraMap B Bp x}).colon {algebraMap B Bp y} := by
      rw [htop]; trivial
    rw [Submodule.mem_colon_singleton, one_smul, Ideal.mem_span_singleton'] at h1
    obtain ⟨q, hq⟩ := h1
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl q
    dsimp only at hq
    have e : algebraMap B Bp (c * x) = algebraMap B Bp (s * y) := by
      rw [map_mul, map_mul, ← hq, ← IsLocalization.mk'_spec Bp c s]
      ring
    have e' : c * x = ↑s * y := hinj e
    have hsP : (s : B) ∈ P := (hmemP s).mpr ⟨1, by
      rw [pow_one, ← e']
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)⟩
    exact s.2 hsP

end Global

end Ws10Flat

end IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes
end Proofs
end Valuations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Valuations AlgebraicCurves.Valuations.Proofs AlgebraicCurves.Valuations.Proofs.IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes
open IsLocalRing
theorem IsIntegrallyClosed.isDiscreteValuationRing_localization_of_mem_associatedPrimes
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing (Localization.AtPrime P) :=
  Ws10Flat.isDiscreteValuationRing_localization_of_mem_associatedPrimes hx P hP
end
end ProofImplementation

end Src_DotTwoNeronPort081

section Src_DotTwoNeronPort171

universe v v₁ v₂ u₁ u₂ u

open CategoryTheory Functor

namespace AlgebraicGeometry.Scheme.Modules

open TopologicalSpace

variable {X : Scheme.{u}} (U : X.Opens)

noncomputable def restrictPresheafRingHom :
    (U : Scheme.{u}).ringCatSheaf.obj ⟶ U.ι.opensFunctor.op ⋙ X.ringCatSheaf.obj := 𝟙 _

noncomputable def restrictPresheaf : X.PresheafOfModules ⥤ (U : Scheme.{u}).PresheafOfModules :=
  PresheafOfModules.pushforward.{u} (restrictPresheafRingHom U)

noncomputable def restrictPresheaf₀ : X.PresheafOfModules ⥤ (U : Scheme.{u}).PresheafOfModules :=
  PresheafOfModules.pushforward₀.{u} U.ι.opensFunctor X.ringCatSheaf.obj

noncomputable def restrictPresheafIsoRestrictPresheaf₀ : restrictPresheaf U ≅ restrictPresheaf₀
  U := Iso.refl _

lemma restrictPresheaf_obj_obj (P : X.PresheafOfModules) (V : (U : Scheme.{u}).Opensᵒᵖ) :
    (((restrictPresheaf U).obj P).obj V : Type u) = P.obj (Opposite.op (U.ι ''ᵁ V.unop)) := rfl

noncomputable def restrictPresheafAdj :
    restrictPresheaf U ⊣ PresheafOfModules.pushforward.{u} U.ι.toRingCatSheafHom.hom := by
  let adjU : U.ι.opensFunctor ⊣ Opens.map U.ι.base := by
    exact U.ι.isOpenEmbedding.isOpenMap.adjunction
  refine PresheafOfModules.pushforwardPushforwardAdj adjU _ _ ?_ ?_
  · ext V x; rfl
  · ext V x
    let W : X.Opens := U.ι ''ᵁ V.unop
    let j₁ := (adjU.counit.app W).op
    let j₂ := (U.ι.opensFunctor.map (adjU.unit.app V.unop)).op
    have hj : j₁ ≫ j₂ = 𝟙 (Opposite.op W) := Subsingleton.elim _ _
    have hmap : X.presheaf.map j₁ ≫ X.presheaf.map j₂ = 𝟙 (X.presheaf.obj (Opposite.op W)) :=
      (X.presheaf.map_comp j₁ j₂).symm.trans
        ((congrArg (fun k : Opposite.op W ⟶ Opposite.op W => X.presheaf.map k) hj).trans
          (X.presheaf.map_id (Opposite.op W)))
    exact congrArg
      (fun k : X.presheaf.obj (Opposite.op W) ⟶ X.presheaf.obj (Opposite.op W) => k.hom x) hmap

section

local instance : (PresheafOfModules.pushforward.{u} U.ι.toRingCatSheafHom.hom).IsRightAdjoint :=
  (restrictPresheafAdj U).isRightAdjoint

noncomputable def pullbackPresheafIsoRestrictPresheaf :
    PresheafOfModules.pullback.{u} U.ι.toRingCatSheafHom.hom ≅ restrictPresheaf U :=
  Adjunction.leftAdjointUniq (PresheafOfModules.pullbackPushforwardAdjunction _)
    (restrictPresheafAdj U)

noncomputable def sheafificationCompPullbackIso :
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj) ⋙ Modules.pullback U.ι ≅
      restrictPresheaf U ⋙ PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj) :=
  SheafOfModules.sheafificationCompPullback U.ι.toRingCatSheafHom ≪≫
    isoWhiskerRight (pullbackPresheafIsoRestrictPresheaf U) _

end

noncomputable def restrictOpen : X.Modules ⥤ (U : Scheme.{u}).Modules :=
  SheafOfModules.pushforward.{u} (F := U.ι.opensFunctor) ⟨restrictPresheafRingHom U⟩

lemma restrictOpen_obj_val (M : X.Modules) :
    ((restrictOpen U).obj M).val = (restrictPresheaf U).obj M.val := rfl

noncomputable def restrictOpenIsoRestrictFunctor : restrictOpen U ≅ Modules.restrictFunctor U.ι :=
  SheafOfModules.pushforwardCongr (by
    ext V x
    change x = (U.ι.appIso V.unop).inv x
    simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
    rfl)

noncomputable def restrictOpenIsoPullback : restrictOpen U ≅ Modules.pullback U.ι :=
  restrictOpenIsoRestrictFunctor U ≪≫ Modules.restrictFunctorIsoPullback U.ι

end AlgebraicGeometry.Scheme.Modules

end Src_DotTwoNeronPort171

section Src_DotTwoNeronPort175

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_isLocallyFreeOfRank_one_iff_isInvertible

universe u

open CategoryTheory
open AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme
open Scheme
namespace Modules
open Modules

namespace RankOne

noncomputable def freeOneIsoUnit (Y : Scheme.{u}) :
    (SheafOfModules.free.{u} (ULift.{u} (Fin 1)) : Y.Modules) ≅ (SheafOfModules.unit
      Y.ringCatSheaf : Y.Modules) :=
  Limits.coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => (SheafOfModules.unit Y.ringCatSheaf :
    Y.Modules))

theorem iff (X : Scheme.{u}) (M : X.Modules) : IsLocallyFreeOfRank 1 M ↔ IsInvertible M := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hxU, ⟨e⟩⟩ := h.exists_trivialization x
    exact ⟨U, hxU, ⟨e ≪≫ freeOneIsoUnit U.toScheme⟩⟩
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hxU, ⟨e⟩⟩ := h.exists_trivialization x
    exact ⟨U, hxU, ⟨e ≪≫ (freeOneIsoUnit U.toScheme).symm⟩⟩

end RankOne

end AlgebraicGeometry.Scheme.Modules

end Scheme_Modules_isLocallyFreeOfRank_one_iff_isInvertible
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isLocallyFreeOfRank_one_iff_isInvertible
universe u
open CategoryTheory
open AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible {X :
  Scheme.{u}} (M : X.Modules) :
    Scheme.Modules.IsLocallyFreeOfRank 1 M ↔ Scheme.Modules.IsInvertible M :=
  AlgebraicGeometry.Scheme.Modules.RankOne.iff X M
end
end ProofImplementation

end Src_DotTwoNeronPort175

section Src_DotTwoNeronPort181

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem exists_isFrameOn_of_pullback_iso_unit {X : Scheme.{u}} {M : X.Modules} (U : X.Opens)
    (eU : (pullback U.ι).obj M ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf) :
    ∃ s : Γ(M, U), IsFrameOn s U := by
  let e : (FrameBridge.restrictFunctor' U).obj M ≅
      SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf :=
    (FrameBridge.restrictFunctor'IsoPullback U).app M ≪≫ eU
  let D := FrameBridge.trivializationBelow M e
  refine ⟨D.gen (𝟙 (Opposite.op U)), ?_⟩
  intro W hWU _
  have hc : M.presheaf.map (homOfLE hWU).op (D.gen (𝟙 (Opposite.op U))) = D.gen (homOfLE hWU).op :=
      by
    have h := D.compat (𝟙 (Opposite.op U)) (homOfLE hWU).op
    rw [Category.id_comp] at h
    exact h
  simp only [hc]
  exact D.bij (homOfLE hWU).op

theorem IsInvertible.exists_isFrameOn {X : Scheme.{u}} {M : X.Modules}
    (hM : IsInvertible M) (x : X) :
    ∃ (U : X.Opens) (s : Γ(M, U)), x ∈ U ∧ IsFrameOn s U := by
  obtain ⟨U, hxU, ⟨eU⟩⟩ := hM.1 x
  obtain ⟨s, hs⟩ := exists_isFrameOn_of_pullback_iso_unit U eU
  exact ⟨U, s, hxU, hs⟩

end AlgebraicGeometry.Scheme.Modules

end Src_DotTwoNeronPort181

section Src_DotTwoNeronPort186

section

namespace NeronModelInfra.TopFormOrder

universe u

theorem span_topFormMap_iotaMulti_eq_top_and_exists_units_eq_smul_of_isLocalization_away
    (R K B B' : Type u) [CommRing R] [CommRing K] [Algebra R K] (ϖ : R) [IsLocalization.Away ϖ K]
    [CommRing B] [Algebra R B] [CommRing B'] [Algebra B B'] [Algebra K B'] [Algebra R B']
    [IsScalarTower R B B'] [IsScalarTower R K B'] [IsLocalization.Away (algebraMap R B ϖ) B']
    (d : ℕ) (β : Module.Basis (Fin d) B (Ω[B⁄R])) :
    let _ : Module B (⋀[B']^d (Ω[B'⁄K])) := moduleAlong B B' (⋀[B']^d (Ω[B'⁄K]))
    Submodule.span B' {topFormMap R K B B' d (exteriorPower.ιMulti B d β)} = ⊤ ∧
      ∀ σ : ⋀[B']^d (Ω[B'⁄K]), Submodule.span B' {σ} = ⊤ →
        ∃ u : B'ˣ, σ = (u : B') • topFormMap R K B B' d (exteriorPower.ιMulti B d β) := by
  classical
  intro moduleB
  have hM : Algebra.algebraMapSubmonoid B (Submonoid.powers ϖ) =
      Submonoid.powers (algebraMap R B ϖ) :=
    Submonoid.map_powers _ _
  have : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers ϖ)) B' := by
    rw [hM]; infer_instance
  have : IsLocalizedModule (Submonoid.powers ϖ)
      ((KaehlerDifferential.map R K B B').restrictScalars R) :=
    KaehlerDifferential.isLocalizedModule R K B B' (Submonoid.powers ϖ)
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid B (Submonoid.powers ϖ))
      (KaehlerDifferential.map R K B B') :=
    IsLocalizedModule.of_restrictScalars (Submonoid.powers ϖ) _
  let bK : Module.Basis (Fin d) B' (Ω[B'⁄K]) :=
    β.ofIsLocalizedModule B' (Algebra.algebraMapSubmonoid B (Submonoid.powers ϖ))
      (KaehlerDifferential.map R K B B')
  set v : Fin d → Ω[B'⁄K] := fun i => KaehlerDifferential.map R K B B' (β i) with hv
  have hbK : (bK : Fin d → Ω[B'⁄K]) = v := by
    funext i; simp only [bK, Module.Basis.ofIsLocalizedModule_apply, hv]
  have hρ : topFormMap R K B B' d (exteriorPower.ιMulti B d β) = exteriorPower.ιMulti B' d v := by
    exact AbelianVarieties.NOSProofs.TopFormComposition.BenchOTFMComp.topFormMap_ιMulti
      R K B B' d β
  obtain ⟨hspan, hfree⟩ :=
    AbelianVarieties.NOSProofs.TopFormNonvanishing.P2mFrameNZ.exists_smul_ιMulti_and_smul_injective
      d bK
  rw [hbK] at hspan hfree
  rw [hρ]
  refine ⟨?_, fun σ hσ => ?_⟩
  · refine Submodule.eq_top_iff'.mpr fun η => ?_
    obtain ⟨c, hc⟩ := hspan η
    exact hc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · obtain ⟨c, hc⟩ := hspan σ
    have hmem : exteriorPower.ιMulti B' d v ∈ Submodule.span B' {σ} := by rw [hσ]; trivial
    obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hmem
    have hgc : g * c = 1 := hfree _ _ (by rw [mul_smul, ← hc, hg, one_smul])
    exact ⟨⟨c, g, by rw [mul_comm]; exact hgc, hgc⟩, hc⟩

end NeronModelInfra.TopFormOrder
end

end Src_DotTwoNeronPort186

section Src_DotTwoNeronPort201

section ProofImplementation

open AlgebraicGeometry
open AlgebraicGeometry.ProjSpace
namespace AlgebraicCurves.Geometry.Projective.Proofs
namespace ProjSpace_exists_algHom_away_apply_ratio_eq

universe u v

open MvPolynomial
open HomogeneousLocalization
open AlgebraicGeometry

namespace AlgebraicGeometry
namespace ProjSpace
namespace ChartLift

private noncomputable local instance gradedAlgebraNeronPort201L1 {σ : Type*} {R : Type*} [CommSemiring R] :

    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1))
  {B : Type v} [CommRing B] [Algebra R B] (b : Fin (n + 1) → B) (hb : b i = 1)


noncomputable def lift0 : Localization.Away (X i : MvPolynomial (Fin (n + 1)) R) →+* B :=
  IsLocalization.Away.lift (X i : MvPolynomial (Fin (n + 1)) R)
    (g := (MvPolynomial.aeval b : MvPolynomial (Fin (n + 1)) R →ₐ[R] B).toRingHom)
    (by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hb]; exact isUnit_one)

theorem lift0_algebraMap (p : MvPolynomial (Fin (n + 1)) R) :
    lift0 R n i b hb (algebraMap _ _ p) = MvPolynomial.aeval b p :=
  IsLocalization.Away.lift_eq _ _ _

noncomputable def liftAway : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i : MvPolynomial (Fin (n + 1)) R) →ₐ[R] B where
  toRingHom := (lift0 R n i b hb).comp (algebraMap (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i : MvPolynomial (Fin (n + 1)) R))
      (Localization.Away (X i : MvPolynomial (Fin (n + 1)) R)))
  commutes' r := by
    change lift0 R n i b hb ((algebraMap R (Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i : MvPolynomial (Fin (n + 1)) R)) r).val) =
        algebraMap R B r
    rw [ProjSpace.val_algebraMap, lift0_algebraMap, MvPolynomial.aeval_C]

theorem liftAway_ratio (k : Fin (n + 1)) : liftAway R n i b hb (ProjSpace.ratio R n i k) = b k := by
  change lift0 R n i b hb (ProjSpace.ratio R n i k).val = b k
  rw [ProjSpace.ratio, Away.val_mk, Localization.mk_eq_mk', lift0, IsLocalization.Away.lift,
      IsLocalization.lift_mk'_spec]
  change MvPolynomial.aeval b (X k) = MvPolynomial.aeval b (X i ^ 1) * b k
  simp only [pow_one, MvPolynomial.aeval_X, hb, one_mul]

include hb in
theorem exists_algHom :
    ∃ φ : Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X i : MvPolynomial (Fin (n + 1)) R) →ₐ[R] B, ∀ k, φ (ProjSpace.ratio R n i k) = b
        k :=
  ⟨liftAway R n i b hb, liftAway_ratio R n i b hb⟩

end AlgebraicGeometry.ProjSpace.ChartLift

section
private noncomputable local instance gradedAlgebraNeronPort201L2 {σ : Type*} {R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
end
end ProjSpace_exists_algHom_away_apply_ratio_eq
end AlgebraicCurves.Geometry.Projective.Proofs
end ProofImplementation

universe u v
section
private noncomputable local instance gradedAlgebraMoved0 {σ : Type*} {R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
open AlgebraicCurves.Geometry.Projective.Proofs AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_exists_algHom_away_apply_ratio_eq MvPolynomial HomogeneousLocalization AlgebraicGeometry in
theorem AlgebraicGeometry.ProjSpace.exists_algHom_away_apply_ratio_eq
    (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1))
    {B : Type v} [CommRing B] [Algebra R B] (b : Fin (n + 1) → B) (hb : b i = 1) :
    ∃ φ : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) →ₐ[R] B,
      ∀ k, φ (ProjSpace.ratio R n i k) = b k :=
  AlgebraicGeometry.ProjSpace.ChartLift.exists_algHom R n i b hb
end

end Src_DotTwoNeronPort201

section Src_DotTwoNeronPort263

section ProofImplementation

namespace AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_map_preimage_basicOpen_X

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

private noncomputable local instance s5GradedAlgebra1 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

end
end ProjSpace_map_preimage_basicOpen_X
end Proofs
end Projective
end Geometry
end AlgebraicCurves
end ProofImplementation
noncomputable section
open AlgebraicCurves
open AlgebraicCurves.Geometry
open AlgebraicCurves.Geometry.Projective
open AlgebraicCurves.Geometry.Projective.Proofs
open AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_map_preimage_basicOpen_X
universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

private noncomputable local instance s5GradedAlgebra1_r2 {σ R : Type*} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

theorem AlgebraicGeometry.ProjSpace.map_preimage_basicOpen_X (R A : Type u) [CommRing R]
    [CommRing A] [Algebra R A] (n : ℕ) (j : Fin (n + 1)) :
    ProjSpace.map R A n ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X j)
      = Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X j) := by
  rw [ProjSpace.map_eq, AlgebraicGeometry.Proj.map_preimage_basicOpen]
  exact congrArg (AlgebraicGeometry.Proj.basicOpen _) (MvPolynomial.map_X _ j)
end

end Src_DotTwoNeronPort263

section Src_DotTwoNeronPort270

section ProofImplementation

namespace AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs
open DoubleComplex
namespace DoubleComplex_Convergence_finite_E2_q0

universe u

noncomputable section

namespace DoubleComplex

section Extract

variable {R : Type u} [CommRing R]

theorem subquot_finite [IsNoetherianRing R]
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (s : SubQuot R M) : Module.Finite R s.carrier := by
  have : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
  have : Module.Finite R ↥s.Z := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)

theorem filt_finite [IsNoetherianRing R]
    {M : Type u} [AddCommGroup M] [Module R M] {N : ℕ} (F : Fin (N + 1) → Submodule R M)
    (hF₀ : F 0 = ⊥) (hFmono : Monotone F)
    (hFgr : ∀ i : Fin N,
      Module.Finite R (↥(F i.succ) ⧸ (F i.castSucc).comap (F i.succ).subtype)) :
    ∀ i, Module.Finite R ↥(F i) := by
  intro i
  induction i using Fin.induction with
  | zero => rw [hF₀]; exact Module.Finite.iff_fg.mpr Submodule.fg_bot
  | succ j ih =>
    have := ih
    have hS : Module.Finite R ↥((F j.castSucc).comap (F j.succ).subtype) :=
      Module.Finite.equiv
        (Submodule.comapSubtypeEquivOfLe (hFmono (Fin.castSucc_le_succ j))).symm
    have hQ : Module.Finite R (↥(F j.succ) ⧸ (F j.castSucc).comap (F j.succ).subtype) := hFgr j
    exact Module.Finite.of_submodule_quotient ((F j.castSucc).comap (F j.succ).subtype)

namespace Convergence
open Convergence
end Convergence
open scoped Convergence in
theorem Convergence.finite_E2_q0 [IsNoetherianRing R]
    {E₂ : ℕ → ℕ → Type u} [∀ p q, AddCommGroup (E₂ p q)] [∀ p q, Module R (E₂ p q)]
    {H : ℕ → Type u} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)] {N : ℕ}
    (conv : Convergence R E₂ H N)
    (hH : ∀ n, Module.Finite R (H n)) (hE₂ : ∀ p q, 1 ≤ q → Module.Finite R (E₂ p q))
    (p : ℕ) (hp : p ≤ N) : Module.Finite R (E₂ p 0) := by
  have hBfilt : ∀ i, Module.Finite R ↥(conv.Bfilt p i) := by
    refine filt_finite (conv.Bfilt p) (conv.Bfilt_bot p)
      (conv.Bfilt_mono p) (fun i => ?_)
    obtain ⟨p', q', hq', s, ⟨e⟩⟩ := conv.Bfilt_gr p i
    have := hE₂ p' q' hq'
    have := subquot_finite s
    exact Module.Finite.equiv e.symm
  have hEinf : Module.Finite R (conv.Einf p 0).carrier := by
    let pF : Fin (N + 1) := ⟨p, Nat.lt_succ_of_le hp⟩
    obtain ⟨e⟩ := conv.Hfilt_gr pF
    have := hH p
    have : IsNoetherian R (H p) := isNoetherian_of_isNoetherianRing_of_finite R (H p)
    have : Module.Finite R ↥(conv.Hfilt p pF.succ) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have hgrH : Module.Finite R
        (↥(conv.Hfilt p pF.succ) ⧸
          (conv.Hfilt p pF.castSucc).comap (conv.Hfilt p pF.succ).subtype) :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)
    exact Module.Finite.equiv e
  have hB : Module.Finite R ↥(conv.Einf p 0).B := conv.Bfilt_top p ▸ hBfilt (Fin.last N)
  have hBc : Module.Finite R ↥((conv.Einf p 0).B.comap (conv.Einf p 0).Z.subtype) :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe (conv.Einf p 0).hBZ).symm
  have hZ : Module.Finite R ↥(conv.Einf p 0).Z :=
    Module.Finite.of_submodule_quotient ((conv.Einf p 0).B.comap (conv.Einf p 0).Z.subtype)
  have : Module.Finite R ↥(⊤ : Submodule R (E₂ p 0)) := conv.hZ0 p ▸ hZ
  exact Module.Finite.equiv Submodule.topEquiv

end Extract

end DoubleComplex

end
end DoubleComplex_Convergence_finite_E2_q0
end Proofs
end HomologicalAlgebra
end Foundations
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.HomologicalAlgebra AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs AlgebraicCurves.Foundations.HomologicalAlgebra.Proofs.DoubleComplex_Convergence_finite_E2_q0
universe u
theorem DoubleComplex.Convergence.finite_E2_q0 {R : Type u} [CommRing R] [IsNoetherianRing R]
    {E₂ : ℕ → ℕ → Type u} [∀ p q, AddCommGroup (E₂ p q)] [∀ p q, Module R (E₂ p q)]
    {H : ℕ → Type u} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)] {N : ℕ}
    (conv : DoubleComplex.Convergence R E₂ H N)
    (hH : ∀ n, Module.Finite R (H n)) (hE₂ : ∀ p q, 1 ≤ q → Module.Finite R (E₂ p q))
    (p : ℕ) (hp : p ≤ N) : Module.Finite R (E₂ p 0) :=
  DoubleComplex_Convergence_finite_E2_q0.DoubleComplex.Convergence.finite_E2_q0 conv hH hE₂ p hp
end
end ProofImplementation

end Src_DotTwoNeronPort270

section Src_DotTwoNilpotentQuotientEigenDraft

namespace DotTwoMerel

theorem quotient_inverse_eigenvalue_of_nilpotent_kernel
    {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (q : ℕ) (hq : (q : E) ≠ 0) (U : Module.End E V) (F : V ≃ₗ[E] V)
    (hU : IsNilpotent U)
    (hF : U.ker ≤ U.ker.comap F.toLinearMap)
    (hH : U.ker ≤ U.ker.comap F.symm.toLinearMap)
    (hStep : ∀ (j : ℕ) (x : V), (U ^ (j + 1)) x = 0 →
      (U ^ j) (F.symm x) = (q : E) ^ j • F.symm ((U ^ j) x))
    (b : E) (hEig : Module.End.HasEigenvalue (U.ker.mapQ U.ker F.symm.toLinearMap hH) b) :
    ∃ (i : ℕ) (a : E), a ≠ 0 ∧
      Module.End.HasEigenvalue (F.toLinearMap.restrict (p := U.ker) (q := U.ker)
        (fun _ hx => hF hx)) a ∧
      b = (q : E) ^ i * ((q : E) / a) := by
  let K := U.ker
  obtain ⟨z, hz⟩ := hEig.exists_hasEigenvector
  obtain ⟨x, rfl⟩ := K.mkQ_surjective z
  have hxe : K.mkQ (F.symm x) = b • K.mkQ x := hz.apply_eq_smul
  have hx0 : U x ≠ 0 := fun hx => hz.2 ((Submodule.Quotient.mk_eq_zero K).2 hx)
  have hxK : F.symm x - b • x ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).1
    change K.mkQ (F.symm x - b • x) = 0
    rw [map_sub, map_smul, hxe, sub_self]
  obtain ⟨j, hj, hjn, hjz⟩ := exists_last_nonzero_iterate U hU x hx0
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  let y := (U ^ j) x
  have hyK : y ∈ K := by
    change U ((U ^ j) x) = 0
    simpa only [pow_succ', Module.End.mul_apply] using hjz
  have hs : (U ^ j) (F.symm x) = b • y := by
    have h : (U ^ j) (F.symm x - b • x) = 0 := by
      rw [hi, Nat.succ_eq_add_one, pow_succ, Module.End.mul_apply,
        show U (F.symm x - b • x) = 0 from hxK, map_zero]
    simpa only [map_sub, map_smul, sub_eq_zero, y] using h
  have ht : (q : E) ^ j • F.symm y = b • y := (hStep j x hjz).symm.trans hs
  have htF : (q : E) ^ j • y = b • F y := by
    simpa only [map_smul, LinearEquiv.apply_symm_apply] using congrArg F ht
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul] at htF
    exact smul_ne_zero (pow_ne_zero _ hq) hjn htF
  let a := (q : E) ^ j / b
  have ha : a ≠ 0 := div_ne_zero (pow_ne_zero _ hq) hb0
  have hFy : F y = a • y := by
    calc
      _ = b⁻¹ • (b • F y) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
      _ = _ := by simp only [← htF, smul_smul, a, div_eq_mul_inv, mul_comm]
  have hv : Module.End.HasEigenvector (F.toLinearMap.restrict (p := K) (q := K)
      (fun _ hx => hF hx)) a (⟨y, hyK⟩ : K) := by
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext hFy), ?_⟩
    exact fun h => hjn (congrArg Subtype.val h)
  refine ⟨i, a, ha, Module.End.hasEigenvalue_of_hasEigenvector hv, ?_⟩
  apply mul_right_cancel₀ ha
  calc
    b * a = (q : E) ^ j := by
      change b * ((q : E) ^ j / b) = (q : E) ^ j
      rw [mul_comm b ((q : E) ^ j / b), div_mul_cancel₀ _ hb0]
    _ = (q : E) ^ i * (q : E) := by rw [hi, Nat.succ_eq_add_one, pow_succ]
    _ = ((q : E) ^ i * ((q : E) / a)) * a := by rw [mul_assoc, div_mul_cancel₀ _ ha]

end DotTwoMerel

end Src_DotTwoNilpotentQuotientEigenDraft

section Src_DotTwoNormalHullUnramifiedDraft

open IntermediateField
open scoped Pointwise

namespace DotTwoMerel

section NormalHull

variable {K C Ω : Type*} [Field K] [CommRing C] [Field Ω]
variable [Algebra K C] [Algebra K Ω] [FiniteDimensional K C] [IsGalois K Ω]

noncomputable def singlePointNormalCoordinateField (φ : C →ₐ[K] Ω) :
    FiniteGaloisIntermediateField K Ω := by
  let E := singlePointCoordinateField φ
  letI : FiniteDimensional K E := singlePointCoordinateField_finite φ
  exact {
    toIntermediateField := normalClosure K E Ω
    finiteDimensional := normalClosure.is_finiteDimensional K E Ω
    isGalois := inferInstance }

theorem singlePointCoordinateField_le_normal (φ : C →ₐ[K] Ω) :
    singlePointCoordinateField φ ≤ (singlePointNormalCoordinateField φ).toIntermediateField :=
  IntermediateField.le_normalClosure _

theorem singlePointNormalCoordinateField_fixingSubgroup_of_fixed
    (φ : C →ₐ[K] Ω) (I : Subgroup (Ω ≃ₐ[K] Ω)) [I.Normal]
    (hfix : ∀ σ ∈ I, σ.toAlgHom.comp φ = φ) :
    I ≤ (singlePointNormalCoordinateField φ).toIntermediateField.fixingSubgroup := by
  let E := singlePointCoordinateField φ
  let J := IntermediateField.fixedField I
  have hI : I ≤ E.fixingSubgroup :=
    singlePointCoordinateField_fixingSubgroup_of_point_fixed φ I hfix
  have hE : E ≤ J := by
    intro a ha
    apply (IntermediateField.mem_fixedField_iff I a).mpr
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp (hI hσ) a ha
  letI : IsGalois K J := IsGalois.of_fixedField_normal_subgroup I
  have hJ : (singlePointNormalCoordinateField φ).toIntermediateField ≤ J := by
    change normalClosure K E Ω ≤ J
    exact IntermediateField.normalClosure_le_iff_of_normal.mpr hE
  intro σ hσ
  apply (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr
  intro a ha
  exact (IntermediateField.mem_fixedField_iff I a).mp (hJ ha) σ hσ

end NormalHull

section FiniteInertia

theorem formallyUnramified_of_finiteGalois_trivial_inertia
    {R B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
    [CommRing B] [IsDomain B] [IsDedekindDomain B] [Algebra R B]
    [Algebra.IsIntegral R B] [Module.Finite R B] [Module.IsTorsionFree R B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G R B]
    (P : Ideal B) [P.IsMaximal] [P.LiesOver (IsLocalRing.maximalIdeal R)]
    (hP : P.inertia G = ⊥) : Algebra.FormallyUnramified R B := by
  let p := IsLocalRing.maximalIdeal R
  have hp : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  apply (Algebra.formallyUnramified_iff_forall (R := R) (A := B)).mpr
  intro q
  let Q : Ideal B := q.asIdeal
  letI : Q.IsPrime := q.isPrime
  change Algebra.IsUnramifiedAt R Q
  by_cases hQ : Q = ⊥
  · simpa [hQ] using (Algebra.isUnramifiedAt_bot (R := R) (S := B))
  letI : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ
  have hbelow : Q.under R = p := IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q)
  letI : Q.LiesOver p := ⟨hbelow.symm⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P Q G
  have hinertia : Q.inertia G = ⊥ := by
    rw [← hσ, Ideal.inertia_smul, hP, Subgroup.map_bot]
  obtain ⟨he, hsep⟩ :=
    (Ideal.inertia_eq_bot_iff_ramificationIdxIn_eq_one_and_isSeparable (p := p) G hp Q).mp hinertia
  letI : Algebra.IsSeparable (R ⧸ p) (B ⧸ Q) := hsep
  have hidx : p.ramificationIdx' Q = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx p Q hp,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx p Q G]
    exact he
  exact Algebra.isUnramifiedAt_of_ramificationIdx_eq_one_of_isSeparable p Q hQ hidx

end FiniteInertia

end DotTwoMerel

end Src_DotTwoNormalHullUnramifiedDraft

section Src_DotTwoPowerSeriesAlgebraScale

open PowerSeries
namespace DotTwoMerel
universe u

noncomputable def rescaleAlgEquiv {k : Type u} [Field k] (c : kˣ) : k⟦X⟧ ≃ₐ[k] k⟦X⟧ :=
  AlgEquiv.ofRingEquiv (f := rescaleEquiv c) (fun a => by
    rw [PowerSeries.algebraMap_eq]
    exact rescaleEquiv_C c a)

noncomputable def fractionRescaleAlgEquiv {k : Type u} [Field k] (c : kˣ) :
    FractionRing k⟦X⟧ ≃ₐ[k] FractionRing k⟦X⟧ :=
  AlgEquiv.ofRingEquiv (f := fractionRescaleEquiv c) (fun a => by
    rw [IsScalarTower.algebraMap_apply k k⟦X⟧ (FractionRing k⟦X⟧),
        fractionRescaleEquiv_algebraMap, PowerSeries.algebraMap_eq, rescaleEquiv_C])

noncomputable def genericParameterUnit (k : Type u) [Field k] : (FractionRing k⟦X⟧)ˣ :=
  Units.mk0 (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) X)
    (fun h => PowerSeries.X_ne_zero ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm)))

theorem fractionRescaleEquiv_parameter {k : Type u} [Field k] (c : kˣ) :
    Units.map (fractionRescaleEquiv c).toRingHom.toMonoidHom (genericParameterUnit k) =
      Units.map (algebraMap k (FractionRing k⟦X⟧)).toMonoidHom c * genericParameterUnit k := by
  apply Units.ext
  change fractionRescaleEquiv c (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) X) =
    algebraMap k (FractionRing k⟦X⟧) (c : k) * algebraMap k⟦X⟧ (FractionRing k⟦X⟧) X
  rw [fractionRescaleEquiv_algebraMap]
  change algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (rescale (c : k) X) = _
  rw [rescale_X, map_mul, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

end DotTwoMerel

end Src_DotTwoPowerSeriesAlgebraScale

section Src_DotTwoProperImageSurjectionDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DotTwoMerel.ProperImageFactorizationDraft
noncomputable section
universe u

theorem exists_proper_surj_of_two_dominant_factorizations
    {X P B H S : Scheme.{u}} (a : X ⟶ P) (i : P ⟶ H) (b : X ⟶ B)
    (j : B ⟶ H) (h : H ⟶ S)
    [IsSchemeTheoreticallyDominant a] [IsClosedImmersion i]
    [IsSchemeTheoreticallyDominant b] [IsSeparated h] [LocallyOfFiniteType h]
    [IsProper (j ≫ h)] (e : a ≫ i = b ≫ j) :
    ∃ v : B ⟶ P, v ≫ i = j ∧ Surjective v ∧ IsProper v := by
  have he : j.ker = i.ker := calc
    j.ker = (b ≫ j).ker := by rw [Scheme.Hom.ker_comp, b.ker_eq_bot,
      Scheme.IdealSheafData.map_bot]
    _ = (a ≫ i).ker := congrArg (fun m : X ⟶ H => m.ker) e.symm
    _ = i.ker := by rw [Scheme.Hom.ker_comp, a.ker_eq_bot,
      Scheme.IdealSheafData.map_bot]
  have hz : i.ker = j.imageι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact he.symm
  let z : j.image ⟶ P := IsClosedImmersion.lift i j.imageι hz.le
  let _ : IsIso z := IsClosedImmersion.isIso_lift i j.imageι hz
  let f : B ⟶ P := j.toImage ≫ z
  have hf : f ≫ i = j := by
    change (j.toImage ≫ z) ≫ i = _
    rw [Category.assoc, show z ≫ i = j.imageι from IsClosedImmersion.lift_fac _ _ _,
      j.toImage_imageι]
  let _ : IsProper j := IsProper.of_comp j h
  let _ : Surjective j.toImage :=
    surjective_of_isDominant_of_isClosed_range _ j.toImage.isClosedMap.isClosed_range
  let _ : Surjective f := by
    change Surjective (j.toImage ≫ z)
    infer_instance
  let _ : IsProper (f ≫ i) := by rw [hf]; infer_instance
  exact ⟨f, hf, inferInstance, IsProper.of_comp f i⟩

end
end DotTwoMerel.ProperImageFactorizationDraft

end Src_DotTwoProperImageSurjectionDraft

section Src_DotTwoRationalKernelIntertwinerDraft

open scoped TensorProduct

namespace DotTwoMerel

universe u v w x

noncomputable section


variable {R : Type u} (F : Type v) [CommRing R] [CommRing F] [Algebra R F]
variable [Module.Flat R F]
variable {M : Type w} {N : Type x} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem flatBaseChangeKer_stable (u a : M →ₗ[R] M) (ha : u.ker ≤ u.ker.comap a) :
    (u.baseChange F).ker ≤ (u.baseChange F).ker.comap (a.baseChange F) := by
  intro x hx
  let q := flatBaseChangeKerEquiv F u
  obtain ⟨y, hy⟩ := q.surjective ⟨x, hx⟩
  have hxy : u.ker.subtype.baseChange F y = x :=
    (flatBaseChangeKerEquiv_coe F u y).symm.trans (congrArg Subtype.val hy)
  have hi : u.ker.subtype.comp (a.restrict ha) = a.comp u.ker.subtype := rfl
  have hF := congrArg (fun m : ↥u.ker →ₗ[R] M => m.baseChange F) hi
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hF
  let z := q ((a.restrict ha).baseChange F y)
  have hz : (z : F ⊗[R] M) = a.baseChange F x :=
    (flatBaseChangeKerEquiv_coe F u _).trans
      ((DFunLike.congr_fun hF y).trans (congrArg (a.baseChange F) hxy))
  change a.baseChange F x ∈ (u.baseChange F).ker
  exact hz ▸ z.2

theorem exists_rationalKernelIntertwiner (u a : M →ₗ[R] M) (b : N →ₗ[R] N)
    (ha : u.ker ≤ u.ker.comap a) (e : ↥u.ker ≃ₗ[R] N)
    (he : e.toLinearMap.comp (a.restrict ha) = b.comp e.toLinearMap) :
    let haF := flatBaseChangeKer_stable F u a ha
    ∃ eF : ↥(u.baseChange F).ker ≃ₗ[F] F ⊗[R] N,
      eF.toLinearMap.comp ((a.baseChange F).restrict haF) = (b.baseChange F).comp eF.toLinearMap := by
  intro haF
  let q := flatBaseChangeKerEquiv F u
  let p := e.baseChange R F ↥u.ker N
  have hp : p.toLinearMap.comp ((a.restrict ha).baseChange F) =
      (b.baseChange F).comp p.toLinearMap := by
    have h := congrArg (fun m : ↥u.ker →ₗ[R] N => m.baseChange F) he
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h
    exact h
  have hq := flatBaseChangeKerEquiv_natural F u a ha haF
  refine ⟨q.symm.trans p, ?_⟩
  apply LinearMap.ext
  intro x
  have hh : q.symm (((a.baseChange F).restrict haF) x) = (a.restrict ha).baseChange F (q.symm x) := by
    apply q.injective
    have h := DFunLike.congr_fun hq (q.symm x)
    change q ((a.restrict ha).baseChange F (q.symm x)) =
      ((a.baseChange F).restrict haF) (q (q.symm x)) at h
    rw [q.apply_symm_apply] at h ⊢
    exact h.symm
  change p (q.symm (((a.baseChange F).restrict haF) x)) = b.baseChange F (p (q.symm x))
  rw [hh]
  exact DFunLike.congr_fun hp (q.symm x)

end
end DotTwoMerel

end Src_DotTwoRationalKernelIntertwinerDraft

section Src_DotTwoResiduePrimitive

namespace DotTwoResidue

private noncomputable local instance s5QuotField {R : Type*} [CommRing R] (I : Ideal R)
    [I.IsMaximal] : Field (R ⧸ I) :=
  Ideal.Quotient.field I

theorem isPrimitiveRoot_map_of_ne_zero
    {S k : Type*} [CommRing S] [IsDomain S] [Field k] (f : S →+* k)
    {n : ℕ} (hn : (n : k) ≠ 0) {x : S} (hx : IsPrimitiveRoot x n) :
    IsPrimitiveRoot (f x) n := by
  refine ⟨by rw [← map_pow, hx.pow_eq_one, map_one], fun i hi => ?_⟩
  apply hx.dvd_of_pow_eq_one
  refine eq_of_pow_eq_one_of_map_eq f hn ?_ (one_pow n) ?_
  · rw [pow_right_comm, hx.pow_eq_one, one_pow]
  · simpa only [map_pow, map_one] using hi

theorem le_card_of_integral_primitive_root
    {S k : Type*} [CommRing S] [IsDomain S] [Field k] [Finite k] (f : S →+* k)
    {n : ℕ} [NeZero n] (hn : (n : k) ≠ 0) {x : S} (hx : IsPrimitiveRoot x n) :
    n + 1 ≤ Nat.card k := by
  have hy := isPrimitiveRoot_map_of_ne_zero f hn hx
  have hle : n ≤ Nat.card kˣ := hy.card_rootsOfUnity ▸
    Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ rootsOfUnity n k)))
  rw [Nat.card_units] at hle
  have hpos : 0 < Nat.card k := Nat.card_pos
  omega

theorem residue_frobenius_order_of_arith
    {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
    (Q : Ideal S) [Q.IsMaximal] [(Q.under R).IsMaximal]
    [Finite (S ⧸ Q)] [Fintype (R ⧸ Q.under R)]
    {g : G} (hg : IsArithFrobAt R g Q) :
    orderOf (Ideal.Quotient.stabilizerHom Q (Q.under R) G ⟨g, hg.mem_stabilizer⟩) =
      Module.finrank (R ⧸ Q.under R) (S ⧸ Q) := by
  have he : Ideal.Quotient.stabilizerHom Q (Q.under R) G ⟨g, hg.mem_stabilizer⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic (R ⧸ Q.under R) (S ⧸ Q) := by
    ext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk Q (g • x) =
      FiniteField.frobeniusAlgEquivOfAlgebraic (R ⧸ Q.under R) (S ⧸ Q) (Ideal.Quotient.mk Q x)
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    have h := AlgHom.IsArithFrobAt.mk_apply hg x
    simpa only [Nat.card_eq_fintype_card, MulSemiringAction.toAlgHom_apply] using h
  rw [he, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]

end DotTwoResidue

end Src_DotTwoResiduePrimitive

section Src_DotTwoTamePort002

noncomputable section

namespace RamificationTheory.HilbertRamification.DiscreteValuationRing

open IsLocalRing
open scoped Pointwise

universe u v

theorem maximalIdeal_inertia_normal
    (R : Type u) [CommRing R] [IsLocalRing R]
    (G : Type v) [Group G] [MulSemiringAction G R] :
    ((maximalIdeal R).inertia G).Normal := by
  apply Subgroup.normal_iff_map_conj_eq.mpr
  intro g
  have : IsLocalHom (MulSemiringAction.toRingAut G R g).symm.toRingHom :=
    isLocalHom_toRingHom (MulSemiringAction.toRingAut G R g).symm
  have hmax : (maximalIdeal R).comap
      (MulSemiringAction.toRingAut G R g).symm.toRingHom = maximalIdeal R :=
    IsLocalRing.maximalIdeal_comap (MulSemiringAction.toRingAut G R g).symm.toRingHom
  have hstable : g • maximalIdeal R = maximalIdeal R :=
    (Ideal.pointwise_smul_eq_comap (a := g) (maximalIdeal R)).trans hmax
  exact (Ideal.inertia_smul g (maximalIdeal R)).symm.trans
    (congrArg (fun J : Ideal R => J.inertia G) hstable)

private local instance s5MaxInertiaNormal (R : Type u) [CommRing R] [IsLocalRing R]
    (G : Type v) [Group G] [MulSemiringAction G R] :
    ((maximalIdeal R).inertia G).Normal :=
  maximalIdeal_inertia_normal R G

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (G : Type v) [Group G] [MulSemiringAction G R]

theorem uniformizerRatioUnit_conj
    (π : R) (hπ : Irreducible π) (g s : G) :
    uniformizerRatioUnit R G (g • π)
        (hπ.map (MulDistribMulAction.toMulEquiv R g)) (g * s * g⁻¹) =
      (Units.map (MulSemiringAction.toRingHom G R g).toMonoidHom).toFun
        (uniformizerRatioUnit R G π hπ s) := by
  have hgπ : Irreducible (g • π) :=
    hπ.map (MulDistribMulAction.toMulEquiv R g)
  apply Units.ext
  apply mul_left_cancel₀ hgπ.ne_zero
  change (g • π) *
      (uniformizerRatioUnit R G (g • π) hgπ (g * s * g⁻¹)).val =
    (g • π) * (g • (uniformizerRatioUnit R G π hπ s).val)
  calc
    (g • π) * (uniformizerRatioUnit R G (g • π) hgπ (g * s * g⁻¹)).val =
        (g * s * g⁻¹) • (g • π) :=
      uniformizerRatioUnit_spec R G (g • π) hgπ (g * s * g⁻¹)
    _ = g • (s • π) := by
      simp only [mul_smul, inv_smul_smul]
    _ = g • (π * (uniformizerRatioUnit R G π hπ s).val) :=
      congrArg (fun x : R => g • x) (uniformizerRatioUnit_spec R G π hπ s).symm
    _ = (g • π) * (g • (uniformizerRatioUnit R G π hπ s).val) :=
      smul_mul' g π (uniformizerRatioUnit R G π hπ s).val

theorem inertiaResidueCharacter_conj
    (g : G) (σ : (maximalIdeal R).inertia G) :
    (inertiaResidueCharacter R G).toFun
        (((MulAut.conjNormal (H := (maximalIdeal R).inertia G)).toFun g).toFun σ) =
      (Units.map
        (MulSemiringAction.toRingHom G (ResidueField R) g).toMonoidHom).toFun
        ((inertiaResidueCharacter R G).toFun σ) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hgπ : Irreducible (g • π) :=
    hπ.map (MulDistribMulAction.toMulEquiv R g)
  let τ : (maximalIdeal R).inertia G :=
    ((MulAut.conjNormal (H := (maximalIdeal R).inertia G)).toFun g).toFun σ
  have hleft : ((inertiaResidueCharacter R G).toFun τ).val =
      residue R (uniformizerRatioUnit R G (g • π) hgπ (g * σ.val * g⁻¹)).val :=
    congrArg
      (fun f : (maximalIdeal R).inertia G →* (ResidueField R)ˣ => (f.toFun τ).val)
      (inertiaResidueCharacter_eq_uniformizer R G (g • π) hgπ)
  have hright : ((inertiaResidueCharacter R G).toFun σ).val =
      residue R (uniformizerRatioUnit R G π hπ σ.val).val :=
    congrArg
      (fun f : (maximalIdeal R).inertia G →* (ResidueField R)ˣ => (f.toFun σ).val)
      (inertiaResidueCharacter_eq_uniformizer R G π hπ)
  have hratio : uniformizerRatioUnit R G (g • π) hgπ (g * σ.val * g⁻¹) =
      (Units.map (MulSemiringAction.toRingHom G R g).toMonoidHom).toFun
        (uniformizerRatioUnit R G π hπ σ.val) :=
    uniformizerRatioUnit_conj R G π hπ g σ.val
  apply Units.ext
  change ((inertiaResidueCharacter R G).toFun τ).val =
    g • ((inertiaResidueCharacter R G).toFun σ).val
  rw [hleft, hright]
  exact (congrArg (fun a : Rˣ => residue R a.val)
    hratio).trans
      (ResidueField.residue_smul G g (uniformizerRatioUnit R G π hπ σ.val).val)

end RamificationTheory.HilbertRamification.DiscreteValuationRing

end

end Src_DotTwoTamePort002

section Src_DotTwoTamePort003

noncomputable section

namespace RamificationTheory.HilbertRamification.DiscreteValuationRing

open IsLocalRing

universe u v

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (G : Type v) [Group G] [MulSemiringAction G R]

theorem inertiaResidueCharacter_eq_one_iff
    (σ : (maximalIdeal R).inertia G) :
    inertiaResidueCharacter R G σ = 1 ↔
      ∀ x : R, ∃ a : Rˣ,
        (σ : G) • x = x * (a : R) ∧ residue R (a : R) = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let c : Rˣ := uniformizerRatioUnit R G π hπ (σ : G)
  let f : Rˣ →* (ResidueField R)ˣ := Units.map (residue R).toMonoidHom
  have hc : π * (c : R) = (σ : G) • π := uniformizerRatioUnit_spec R G π hπ (σ : G)
  constructor
  · intro hσ x
    rw [inertiaResidueCharacter_eq_uniformizer R G π hπ] at hσ
    change f c = 1 at hσ
    by_cases hx : x = 0
    · subst x
      refine ⟨1, ?_, ?_⟩
      · rw [smul_zero, zero_mul]
      · exact map_one (residue R)
    · obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
      let gu : Rˣ := Units.map
        (MulSemiringAction.toRingHom G R (σ : G)).toMonoidHom u
      let a : Rˣ := u⁻¹ * gu * c ^ n
      have hua : u * a = gu * c ^ n := by
        dsimp only [a]
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      refine ⟨a, ?_, ?_⟩
      · calc
          (σ : G) • x = ((σ : G) • (u : R)) * (π * (c : R)) ^ n := by
            rw [hu, smul_mul', smul_pow', hc]
          _ = π ^ n * ((gu * c ^ n : Rˣ) : R) := by
            change ((σ : G) • (u : R)) * (π * (c : R)) ^ n =
              π ^ n * (((σ : G) • (u : R)) * (c : R) ^ n)
            rw [mul_pow]
            ring
          _ = π ^ n * ((u * a : Rˣ) : R) :=
            congrArg (fun b : Rˣ => π ^ n * (b : R)) hua.symm
          _ = x * (a : R) := by
            rw [hu]
            change π ^ n * ((u : R) * (a : R)) = ((u : R) * π ^ n) * (a : R)
            ring
      · have hgu : f gu = f u := inertia_residueUnits_fixed R G σ u
        have ha : f a = 1 := by
          dsimp only [a]
          rw [map_mul, map_mul, map_inv, map_pow, hgu, hσ, one_pow,
            inv_mul_cancel, mul_one]
        exact congrArg (fun b : (ResidueField R)ˣ => (b : ResidueField R)) ha
  · intro h
    obtain ⟨a, ha, hres⟩ := h π
    have hac : a = c := by
      apply Units.ext
      exact mul_left_cancel₀ hπ.ne_zero (ha.symm.trans hc.symm)
    rw [inertiaResidueCharacter_eq_uniformizer R G π hπ]
    change f c = 1
    rw [← hac]
    apply Units.ext
    exact hres

def principalUnitInertia : Subgroup ((maximalIdeal R).inertia G) :=
  ((inertiaResidueCharacter R G).ker).copy
    {σ | ∀ x : R, ∃ a : Rˣ,
      (σ : G) • x = x * (a : R) ∧ residue R (a : R) = 1}
    (Set.ext (fun σ => (inertiaResidueCharacter_eq_one_iff R G σ).symm))

theorem principalUnitInertia_eq_character_ker :
    principalUnitInertia R G = (inertiaResidueCharacter R G).ker :=
  Subgroup.copy_eq _ _ _

end RamificationTheory.HilbertRamification.DiscreteValuationRing

end

end Src_DotTwoTamePort003

section Src_DotTwoTamePort008

namespace RamificationTheory.HilbertRamification.ValuationSubring

open scoped BigOperators

universe u v

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

theorem ramificationGroup_eq_one_of_pow_eq_one_of_residue_natCast_ne_zero
    (A : ValuationSubring L) (σ : ramificationGroup K A)
    (n : ℕ) (hn : (n : IsLocalRing.ResidueField A) ≠ 0)
    (hσ : σ ^ n = 1) : σ = 1 := by
  classical
  let ρ : ramificationGroup K A →* (L ≃ₐ[K] L) :=
    (inertiaGroupToAut (K := K) A).comp (ramificationGroup K A).subtype
  have hρ : Function.Injective ρ := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (Subtype.ext hab))
  apply hρ
  rw [map_one]
  apply AlgEquiv.ext
  intro x
  change ρ σ x = x
  by_contra hx
  let γ : L ≃ₐ[K] L := ρ σ
  have hγn : γ ^ n = 1 := by
    rw [← map_pow ρ, hσ, map_one]
  let y : L := γ x - x
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  let q : ℕ → Lˣ := fun i =>
    automorphismUnitQuotient K A
      (((σ ^ i : ramificationGroup K A) : inertiaGroup K A) :
        decompositionGroup K A) (Units.mk0 y hy)
  have hq (i : ℕ) : q i ∈ A.principalUnitGroup :=
    (σ ^ i : ramificationGroup K A).property (Units.mk0 y hy)
  let a : ℕ → A := fun i =>
    A.unitGroupMulEquiv ⟨q i, A.principal_units_le_units (hq i)⟩
  have ha (i : ℕ) : (a i : L) = (γ ^ i) y / y := by
    change ((q i : Lˣ) : L) = (γ ^ i) y / y
    simp only [q, automorphismUnitQuotient, Units.val_div_eq_div_val, Units.val_mk0]
    change ρ (σ ^ i) y / y = (γ ^ i) y / y
    rw [map_pow ρ]
  have hred (i : ℕ) : IsLocalRing.residue A (a i) = 1 := by
    have hker : A.unitGroupMulEquiv
          ⟨q i, A.principal_units_le_units (hq i)⟩ ∈
        (Units.map (IsLocalRing.residue A).toMonoidHom).ker :=
      (A.coe_mem_principalUnitGroup_iff).mp (hq i)
    exact congrArg (fun z : (IsLocalRing.ResidueField A)ˣ =>
      (z : IsLocalRing.ResidueField A)) (MonoidHom.mem_ker.mp hker)
  have horbit (i : ℕ) :
      (γ ^ i) y = (γ ^ (i + 1)) x - (γ ^ i) x := by
    change (γ ^ i).toRingHom.toAddMonoidHom (γ x - x) =
      (γ ^ (i + 1)) x - (γ ^ i) x
    rw [map_sub (γ ^ i).toRingHom.toAddMonoidHom, pow_succ, AlgEquiv.mul_apply]
    rfl
  have htel (m : ℕ) :
      ∑ i ∈ Finset.range m, (γ ^ i) y = (γ ^ m) x - x := by
    calc
      ∑ i ∈ Finset.range m, (γ ^ i) y =
          ∑ i ∈ Finset.range m, ((γ ^ (i + 1)) x - (γ ^ i) x) :=
        Finset.sum_congr rfl (fun i _hi => horbit i)
      _ = (γ ^ m) x - x := by
        rw [Finset.sum_range_sub (fun i : ℕ => (γ ^ i) x) m, pow_zero, AlgEquiv.one_apply]
  have horbitSum : ∑ i ∈ Finset.range n, (γ ^ i) y = 0 := by
    rw [htel, hγn, AlgEquiv.one_apply, sub_self]
  have hsum : ∑ i ∈ Finset.range n, a i = 0 := by
    apply Subtype.ext
    change A.subtype.toAddMonoidHom (∑ i ∈ Finset.range n, a i) =
      A.subtype.toAddMonoidHom 0
    rw [map_sum A.subtype.toAddMonoidHom, map_zero]
    calc
      ∑ i ∈ Finset.range n, A.subtype (a i) =
          ∑ i ∈ Finset.range n, (γ ^ i) y / y :=
        Finset.sum_congr rfl (fun i _hi => ha i)
      _ = (∑ i ∈ Finset.range n, (γ ^ i) y) / y :=
        (Finset.sum_div (Finset.range n) (fun i => (γ ^ i) y) y).symm
      _ = 0 := by rw [horbitSum, zero_div]
  have hredSum : IsLocalRing.residue A (∑ i ∈ Finset.range n, a i) =
      (n : IsLocalRing.ResidueField A) := by
    change (IsLocalRing.residue A).toAddMonoidHom
      (∑ i ∈ Finset.range n, a i) = (n : IsLocalRing.ResidueField A)
    rw [map_sum (IsLocalRing.residue A).toAddMonoidHom]
    calc
      ∑ i ∈ Finset.range n, IsLocalRing.residue A (a i) =
          ∑ i ∈ Finset.range n, (1 : IsLocalRing.ResidueField A) :=
        Finset.sum_congr rfl (fun i _hi => hred i)
      _ = (n : IsLocalRing.ResidueField A) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum, map_zero] at hredSum
  exact hn hredSum.symm

end RamificationTheory.HilbertRamification.ValuationSubring

end Src_DotTwoTamePort008

section Src_DotTwoTamePort044

namespace ValuationTheory.Henselian

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} [I.IsMaximal] [HenselianRing R I] [Algebra.Etale R S]

theorem exists_etale_lift (σ : S →ₐ[R] R ⧸ I) :
    ∃ τ : S →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp τ = σ := by
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let Q : Ideal S := RingHom.ker σ.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime σ.toRingHom
  obtain ⟨s, hs, hstandard⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  have : Algebra.IsStandardEtale R (Localization.Away s) := hstandard
  have hsunit : IsUnit (σ s) := isUnit_iff_ne_zero.mpr (show σ s ≠ 0 from hs)
  let σloc : Localization.Away s →ₐ[R] R ⧸ I :=
    IsLocalization.Away.liftAlgHom (f := σ) s hsunit
  obtain ⟨τloc, hτloc⟩ := exists_isStandardEtale_lift σloc
  refine ⟨τloc.comp (IsScalarTower.toAlgHom R S (Localization.Away s)), ?_⟩
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun f : Localization.Away s →ₐ[R] R ⧸ I =>
    f (algebraMap S (Localization.Away s) x)) hτloc
  change Ideal.Quotient.mk I (τloc (algebraMap S (Localization.Away s) x)) = σ x
  exact hx.trans (IsLocalization.Away.lift_eq s hsunit x)

end ValuationTheory.Henselian

end Src_DotTwoTamePort044

section Src_DotTwoTamePort098

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs
namespace ValuationSubring_isDiscreteValuationRing_of_algebraMap_mem_of_finite

namespace KrullAkizukiDVR

theorem main {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (O : ValuationSubring L) (hA : ∀ a : A, algebraMap A L a ∈ O) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O := by
  let B : Subalgebra A L :=
    { carrier := O
      mul_mem' := fun ha hb => O.mul_mem _ _ ha hb
      one_mem' := O.one_mem, add_mem' := fun ha hb => O.add_mem _ _ ha hb
      zero_mem' := O.zero_mem
      algebraMap_mem' := hA }
  have hB := Subalgebra.isNoetherianRing_and_dimensionLEOne_of_isFractionRing_of_finite (K := K) B
  let _ : IsNoetherianRing B := hB.1
  let e : B ≃+* O :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let _ : IsNoetherianRing O := isNoetherianRing_of_ringEquiv B e
  have hnf : ¬ IsField O := by
    intro hF
    apply hO
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx O.zero_mem
    have hxinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have hne : (⟨x⁻¹, hxinv⟩ : O) ≠ 0 := by
      intro h
      apply hx0
      have := congrArg Subtype.val h
      simpa using this
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel hne
    have hy' : x⁻¹ * (y : L) = 1 := by
      have := congrArg Subtype.val hy
      simpa using this
    have hyx : (y : L) = x := by
      have h1 : x * (x⁻¹ * (y : L)) = x := by rw [hy', mul_one]
      rwa [← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at h1
    exact hx (hyx ▸ y.2)
  let _ : IsLocalRing O := inferInstance
  let _ : ValuationRing O := inferInstance
  have htfae := IsDiscreteValuationRing.TFAE O hnf
  exact (htfae.out 1 2).mpr ‹ValuationRing O›

end KrullAkizukiDVR

end ValuationSubring_isDiscreteValuationRing_of_algebraMap_mem_of_finite
end Proofs
end Valuations
end AlgebraicCurves
end ProofImplementation
section
open AlgebraicCurves
open AlgebraicCurves.Valuations
open AlgebraicCurves.Valuations.Proofs
open AlgebraicCurves.Valuations.Proofs.ValuationSubring_isDiscreteValuationRing_of_algebraMap_mem_of_finite
theorem ValuationSubring.isDiscreteValuationRing_of_algebraMap_mem_of_finite
    {A K L : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Module.Finite K L]
    (O : ValuationSubring L) (hA : ∀ a : A, algebraMap A L a ∈ O) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O :=
  KrullAkizukiDVR.main (K := K) O hA hO
end

end Src_DotTwoTamePort098

section Src_DotTwoTateMulFactorCoreDraft

namespace DotTwoMerel

noncomputable section

theorem tateMap_bijective_of_mul_factor
    {ℓ : ℕ} [Fact ℓ.Prime] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (i : M →+ N) (f : N →+ M) (hi : Function.Injective i) (d : ℕ)
    (hd : ¬ ℓ ∣ d) (h : ∀ x : N, i (f x) = d • x) :
    Function.Bijective (TateModule.map ℓ i) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext n
    exact hi (congrArg (fun t : TateModule ℓ N => (t : ℕ → N) n) hxy)
  · intro x
    have hmul (z : TateModule ℓ N) :
        TateModule.map ℓ i (TateModule.map ℓ f z) = (d : ℤ_[ℓ]) • z := by
      rw [Nat.cast_smul_eq_nsmul]
      apply Subtype.ext
      funext n
      change i (f ((z : ℕ → N) n)) = (d • (z : ℕ → N)) n
      exact h ((z : ℕ → N) n)
    have hunit : IsUnit (d : ℤ_[ℓ]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hd))
    obtain ⟨u, hu⟩ := hunit
    let z := (↑u⁻¹ : ℤ_[ℓ]) • x
    refine ⟨TateModule.map ℓ f z, (hmul z).trans ?_⟩
    change (d : ℤ_[ℓ]) • ((↑u⁻¹ : ℤ_[ℓ]) • x) = x
    rw [← hu, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

def tateEquiv_of_mul_factor
    {ℓ : ℕ} [Fact ℓ.Prime] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (i : M →+ N) (f : N →+ M) (hi : Function.Injective i) (d : ℕ)
    (hd : ¬ ℓ ∣ d) (h : ∀ x : N, i (f x) = d • x) :
    TateModule ℓ M ≃ₗ[ℤ_[ℓ]] TateModule ℓ N :=
  LinearEquiv.ofBijective (TateModule.map ℓ i) (tateMap_bijective_of_mul_factor i f hi d hd h)

theorem tateMap_det_eq_of_mul_factor
    {ℓ : ℕ} [Fact ℓ.Prime] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (i : M →+ N) (f : N →+ M) (hi : Function.Injective i) (d : ℕ)
    (hd : ¬ ℓ ∣ d) (h : ∀ x : N, i (f x) = d • x)
    (a : AddMonoid.End M) (b : AddMonoid.End N) (hab : ∀ x, i (a x) = b (i x)) :
    LinearMap.det ((TateModule.map ℓ b).baseChange ℚ_[ℓ]) =
      LinearMap.det ((TateModule.map ℓ a).baseChange ℚ_[ℓ]) := by
  let E := tateEquiv_of_mul_factor i f hi d hd h (ℓ := ℓ)
  let A := TateModule.map ℓ a
  let B := TateModule.map ℓ b
  have hc : E.toLinearMap.comp A = B.comp E.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact hab ((x : ℕ → M) n)
  let E' := E.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  let A' := A.baseChange ℚ_[ℓ]
  let B' := B.baseChange ℚ_[ℓ]
  have hc' : E'.toLinearMap.comp A' = B'.comp E'.toLinearMap := by
    simpa only [E', A', B', LinearMap.baseChange_comp, LinearEquiv.coe_baseChange] using
      congrArg (LinearMap.baseChange ℚ_[ℓ]) hc
  have hd' : B' = E'.toLinearMap ∘ₗ A' ∘ₗ E'.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hc' (E'.symm x)
    change E' (A' (E'.symm x)) = B' (E' (E'.symm x)) at hx
    rw [E'.apply_symm_apply] at hx
    exact hx.symm
  change LinearMap.det B' = LinearMap.det A'
  exact (congrArg LinearMap.det hd').trans (LinearMap.det_conj A' E')

end

end DotTwoMerel

end Src_DotTwoTateMulFactorCoreDraft

section Src_DotTwoTateTorsionFreeCoreDraft

namespace TateModule

universe u

variable {p : ℕ} {M : Type u} [AddCommGroup M]

theorem eq_zero_of_prime_nsmul_eq_zero (x : TateModule p M) (h : p • x = 0) : x = 0 := by
  apply Subtype.ext
  funext n
  have hn := congrArg (fun z : TateModule p M => (z : ℕ → M) (n + 1)) h
  change p • (x : ℕ → M) (n + 1) = 0 at hn
  exact (compat x n).symm.trans ((natCast_zsmul ((x : ℕ → M) (n + 1)) p).trans hn)

variable [Fact p.Prime]

theorem eq_zero_of_prime_pow_smul_eq_zero (n : ℕ) (x : TateModule p M)
    (h : (p : ℤ_[p]) ^ n • x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa only [pow_zero, one_smul] using h
  | succ n ih =>
    rw [pow_succ, mul_smul] at h
    have hx : (p : ℤ_[p]) • x = 0 := ih _ h
    apply eq_zero_of_prime_nsmul_eq_zero x
    simpa only [Nat.cast_smul_eq_nsmul] using hx

instance instIsTorsionFree : Module.IsTorsionFree ℤ_[p] (TateModule p M) :=
  Module.IsTorsionFree.of_smul_eq_zero fun a x h => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rw [PadicInt.unitCoeff_spec ha, mul_smul] at h
      exact eq_zero_of_prime_pow_smul_eq_zero a.valuation x
        ((PadicInt.unitCoeff ha).isUnit.smul_eq_zero.mp h)

end TateModule

end Src_DotTwoTateTorsionFreeCoreDraft

section Src_DotTwoTateUniqueLiftsDraft

namespace DotTwoMerel

universe u v w

theorem tateMap_bijective_of_unique_torsion_lifts
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (ℓ : ℕ) [Fact ℓ.Prime] (f : A →+ B)
    (h : ∀ (n : ℕ) (y : B), ℓ ^ n • y = 0 →
      ∃! x : A, ℓ ^ n • x = 0 ∧ f x = y) :
    Function.Bijective (TateModule.map ℓ f) := by
  classical
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext n
    have hx0 : ℓ ^ n • (x : ℕ → A) n = 0 := by
      simpa only [natCast_zsmul] using TateModule.torsion x n
    have hy0 : ℓ ^ n • (y : ℕ → A) n = 0 := by
      simpa only [natCast_zsmul] using TateModule.torsion y n
    have he : f ((x : ℕ → A) n) = f ((y : ℕ → A) n) :=
      congrArg (fun z : TateModule ℓ B => (z : ℕ → B) n) hxy
    obtain ⟨a, _, ha⟩ := h n (f ((x : ℕ → A) n)) (by rw [← map_nsmul, hx0, map_zero])
    exact (ha _ ⟨hx0, rfl⟩).trans (ha _ ⟨hy0, he.symm⟩).symm
  · intro y
    have hLift (n : ℕ) : ∃ x : A,
        (ℓ ^ n • x = 0 ∧ f x = (y : ℕ → B) n) ∧
          ∀ z : A, (ℓ ^ n • z = 0 ∧ f z = (y : ℕ → B) n) → z = x :=
      h n ((y : ℕ → B) n) (by simpa only [natCast_zsmul] using TateModule.torsion y n)
    choose x hx hu using hLift
    have hc (n : ℕ) : ℓ • x (n + 1) = x n := by
      apply hu n
      constructor
      · rw [← mul_nsmul', ← pow_succ]
        exact (hx (n + 1)).1
      · rw [map_nsmul, (hx (n + 1)).2]
        simpa only [natCast_zsmul] using TateModule.compat y n
    let z : TateModule ℓ A := ⟨x, fun n => ⟨by
      simp only [natCast_zsmul, (hx n).1], by
      simp only [natCast_zsmul, hc n]⟩⟩
    exact ⟨z, Subtype.ext (funext fun n => (hx n).2)⟩

theorem tateMap_naturality_apply
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (ℓ : ℕ) [Fact ℓ.Prime] (g : A →+ B) (a : A →+ A) (b : B →+ B)
    (h : g.comp a = b.comp g) (x : TateModule ℓ A) :
    TateModule.map ℓ g (TateModule.map ℓ a x) =
      TateModule.map ℓ b (TateModule.map ℓ g x) :=
  Subtype.ext (funext fun n => DFunLike.congr_fun h ((x : ℕ → A) n))

theorem tateSpecialization_naturality_of_restriction
    {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ℓ : ℕ) [Fact ℓ.Prime] (g : A →+ B) (r : A →+ C)
    (a : A →+ A) (b : B →+ B) (c : C →+ C)
    (hg : g.comp a = b.comp g) (hr : r.comp a = c.comp r)
    (hgs : Function.Surjective (TateModule.map ℓ g))
    (s : TateModule ℓ B →ₗ[ℤ_[ℓ]] TateModule ℓ C)
    (hs : s.comp (TateModule.map ℓ g) = TateModule.map ℓ r) :
    s.comp (TateModule.map ℓ b) = (TateModule.map ℓ c).comp s := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hgs y
  change s (TateModule.map ℓ b (TateModule.map ℓ g x)) =
    TateModule.map ℓ c (s (TateModule.map ℓ g x))
  calc
    _ = s (TateModule.map ℓ g (TateModule.map ℓ a x)) :=
      congrArg s (tateMap_naturality_apply ℓ g a b hg x).symm
    _ = TateModule.map ℓ r (TateModule.map ℓ a x) :=
      DFunLike.congr_fun hs (TateModule.map ℓ a x)
    _ = TateModule.map ℓ c (TateModule.map ℓ r x) :=
      tateMap_naturality_apply ℓ r a c hr x
    _ = _ := congrArg (TateModule.map ℓ c) (DFunLike.congr_fun hs x).symm

end DotTwoMerel

end Src_DotTwoTateUniqueLiftsDraft

section Src_DotTwoTensorEigenTransferDraft

open Polynomial
open scoped TensorProduct
namespace DotTwoMerel

theorem hasEigenvalue_of_linearEquiv_conj
    {E S T : Type*} [Field E] [AddCommGroup S] [Module E S]
    [AddCommGroup T] [Module E T]
    (A : Module.End E S) (B : Module.End E T) (e : S ≃ₗ[E] T)
    (h : e.conj A = B) (a : E) (ha : Module.End.HasEigenvalue B a) :
    Module.End.HasEigenvalue A a := by
  obtain ⟨y, hy⟩ := ha.exists_hasEigenvector
  have hy0 : y ≠ 0 := (Module.End.hasEigenvector_iff.mp hy).2
  let x := e.symm y
  have hxy : e x = y := e.apply_symm_apply y
  have hx0 : x ≠ 0 := by
    intro hx
    apply hy0
    rw [← hxy, hx, map_zero]
  have hAx : A x = a • x := by
    apply e.injective
    calc
      e (A x) = B y := LinearMap.congr_fun h y
      _ = a • y := hy.apply_eq_smul
      _ = e (a • x) := by rw [map_smul, hxy]
  have hAxEig : Module.End.HasEigenvector A a x := Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hAx,hx0⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector hAxEig

theorem reciprocal_eigen_integral_of_tensor_int_charpoly
    {K E W T : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    [AddCommGroup T] [Module E T]
    (A : Module.End K W) (B : Module.End E T) (e : (E ⊗[K] W) ≃ₗ[E] T)
    (he : e.conj (A.baseChange E) = B) (P : ℤ[X]) (q : ℕ)
    (hP : A.charpoly = P.map (Int.castRingHom K))
    (hRec : ∀ a : E, a ≠ 0 → aeval a P = 0 → IsIntegral ℤ ((q : E) / a))
    (a : E) (ha : a ≠ 0) (hEig : Module.End.HasEigenvalue B a) :
    IsIntegral ℤ ((q : E) / a) := by
  have hA : (A.baseChange E).charpoly = P.map (Int.castRingHom E) := by
    rw [LinearMap.charpoly_baseChange, hP, Polynomial.map_map]
    rw [RingHom.ext_int ((algebraMap K E).comp (Int.castRingHom K)) (Int.castRingHom E)]
  have hEigen : Module.End.HasEigenvalue (A.baseChange E) a :=
    hasEigenvalue_of_linearEquiv_conj (A.baseChange E) B e he a hEig
  exact reciprocal_eigen_integral_of_int_charpoly (A.baseChange E) P q hA hRec a ha hEigen
end DotTwoMerel

end Src_DotTwoTensorEigenTransferDraft

section Src_DotTwoTorusNYLL03

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.GroupSchemes

variable (R : Type u) [CommRing R]

abbrev splitTorusAlgebra (r : ℕ) : Type u := AddMonoidAlgebra R (Fin r → ℤ)

def splitTorus (r : ℕ) : CommGrp (Over (Spec (CommRingCat.of R))) where
  X := ((hopfSpec (CommRingCat.of R)).obj
    (op (CommHopfAlgCat.of R (splitTorusAlgebra R r)))).X
  grp := ((hopfSpec (CommRingCat.of R)).obj
    (op (CommHopfAlgCat.of R (splitTorusAlgebra R r)))).grp
  comm := by
    change IsCommMonObj
      ((Spec (CommRingCat.of (splitTorusAlgebra R r))).asOver (Spec (CommRingCat.of R)))
    infer_instance

theorem splitTorus_carrier (r : ℕ) :
    (splitTorus R r).X.left = Spec (CommRingCat.of (splitTorusAlgebra R r)) := rfl

instance splitTorus_isAffine (r : ℕ) : IsAffine (splitTorus R r).X.left := by
  change IsAffine (Spec (CommRingCat.of (splitTorusAlgebra R r)))
  infer_instance

def splitTorusMap {r s : ℕ} (f : (Fin r → ℤ) →+ (Fin s → ℤ)) :
    splitTorus R s ⟶ splitTorus R r :=
  InducedCategory.homMk ((hopfSpec (CommRingCat.of R)).map
    (CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom R f)).op)

theorem splitTorusMap_id (r : ℕ) :
    splitTorusMap R (AddMonoidHom.id (Fin r → ℤ)) = 𝟙 (splitTorus R r) := by
  apply InducedCategory.hom_ext
  change (hopfSpec (CommRingCat.of R)).map
    (CommHopfAlgCat.ofHom
      (AddMonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.id (Fin r → ℤ)))).op = _
  rw [AddMonoidAlgebra.mapDomainBialgHom_id]
  exact (hopfSpec (CommRingCat.of R)).map_id _

theorem splitTorusMap_comp {r s t : ℕ}
    (f : (Fin r → ℤ) →+ (Fin s → ℤ)) (g : (Fin s → ℤ) →+ (Fin t → ℤ)) :
    splitTorusMap R (g.comp f) = splitTorusMap R g ≫ splitTorusMap R f := by
  apply InducedCategory.hom_ext
  change (hopfSpec (CommRingCat.of R)).map
    (CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom R (g.comp f))).op = _
  rw [AddMonoidAlgebra.mapDomainBialgHom_comp]
  exact (hopfSpec (CommRingCat.of R)).map_comp
    (CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom R g)).op
    (CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom R f)).op

def hopfHomEquiv (A B : CommHopfAlgCat.{u} R) :
    (A →ₐc[R] B) ≃ (A ⟶ B) where
  toFun := CommHopfAlgCat.ofHom
  invFun f := f.hom
  left_inv _ := rfl
  right_inv _ := rfl

variable [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)]

def splitTorusHomEquiv (r s : ℕ) :
    ((Fin r → ℤ) →+ (Fin s → ℤ)) ≃ (splitTorus R s ⟶ splitTorus R r) :=
  (AddMonoidAlgebra.mapDomainBialgHomEquivOfConnected (R := R)).trans
    ((hopfHomEquiv R (CommHopfAlgCat.of R (splitTorusAlgebra R r))
      (CommHopfAlgCat.of R (splitTorusAlgebra R s))).trans
      (Quiver.Hom.opEquiv.trans
        ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).homEquiv.trans
          ((CommGrp.fullyFaithfulForget₂Grp (Over (Spec (CommRingCat.of R)))).homEquiv
            (X := splitTorus R s) (Y := splitTorus R r)).symm)))

end AlgebraicGeometry.GroupSchemes

end

end Src_DotTwoTorusNYLL03

section Src_DotTwoTorusNYLL07

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs.isReduced_of_smooth_of_field
open AlgebraicGeometry
open CategoryTheory

universe u

section SchemeLevel

private theorem ringHomSmooth_appTop {K : Type u} [Field K] {X : Scheme.{u}}
    [IsAffine X] (g : X ⟶ Spec (CommRingCat.of K)) [Smooth g] :
    RingHom.Smooth ((g.appTop).hom.comp ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)) := by
  exact RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective
      ((Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.bijective))
    (HasRingHomProperty.appTop (P := @Smooth) g ‹Smooth g›)

end SchemeLevel
end isReduced_of_smooth_of_field
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.isReduced_of_smooth_of_field
open AlgebraicGeometry
open CategoryTheory
universe u
open scoped AlgebraicGeometry in
theorem AlgebraicGeometry.isReduced_of_smooth_of_field
    {K : Type u} [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K)) [Smooth sX] :
    IsReduced X := by
  have : ∀ i, IsReduced (X.affineCover.X i) := fun i => by
    let U := X.affineCover.X i
    let g : U ⟶ Spec (CommRingCat.of K) := X.affineCover.f i ≫ sX
    have : IsAffine U := inferInstance
    have : Smooth g := inferInstance
    have hψ := ringHomSmooth_appTop g
    let : Algebra K Γ(U, ⊤) :=
      ((g.appTop).hom.comp ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)).toAlgebra
    have hsm : Algebra.Smooth K Γ(U, ⊤) := hψ
    exact @isReduced_of_isAffine_isReduced U _ (Algebra.Smooth.isReduced_of_field (K := K))
  exact IsReduced.of_openCover X X.affineCover
end
end ProofImplementation

end Src_DotTwoTorusNYLL07
