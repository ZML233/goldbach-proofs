import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Div
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.Topology.NoetherianSpace
import Mathlib.Util.WithWeakNamespace
import Conjectures.Erdos.MerelMaximalWeil.M005
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M018
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M043
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M047
import Conjectures.Erdos.MerelMaximalWeil.M048

section Src_DotTwoImageNYLL09

section

open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw

namespace AbelianVarieties.NOSProofs.ClosedSubgroups

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open NeronModelInfra (SchemeHomOver)

universe u

noncomputable section

namespace GoodReductionJacobian

namespace RelativeGroupLaw

namespace ClosedSubmonoid

section Maps

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)

def const {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : SchemeHomOver t f :=
  GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) s

@[local simp]
theorem const_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : (const t s).1 = t ≫ s.1 := rfl

theorem const_pt (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    const (𝟙 (Spec (CommRingCat.of k))) s = s :=
  Subtype.ext (Category.id_comp _)

theorem const_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (const t s) = const t' s :=
  Subtype.ext (by
    change ψ ≫ (t ≫ s.1) = t' ≫ s.1
    rw [← Category.assoc, hψ])

include L in
theorem const_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (s s' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    const t (L.mul (𝟙 _) s s') = L.mul t (const t s) (const t s') :=
  L.mul_natural (𝟙 _) t t (Category.comp_id t) s s'

include L in
theorem const_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    const t (L.one (𝟙 _)) = L.one t :=
  L.one_natural (𝟙 _) t t (Category.comp_id t)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) :=
  L.inv_natural t t' ψ hψ x

def idPt (f : G ⟶ Spec (CommRingCat.of k)) : SchemeHomOver f f :=
  NeronModelInfra.schemeHomOverId f

theorem comp_idPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp x.1 x.2 (idPt f) = x :=
  Subtype.ext (Category.comp_id _)

def transl (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G ⟶ G :=
  (L.mul f (const f s) (idPt f)).1

theorem transl_over (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    transl L s ≫ f = f :=
  (L.mul f (const f s) (idPt f)).2

theorem comp_transl {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    x.1 ≫ transl L s = (L.mul t (const t s) x).1 := by
  have h := L.mul_natural f t x.1 x.2 (const f s) (idPt f)
  rw [const_transition, comp_idPt] at h
  exact congrArg Subtype.val h

theorem transl_one : transl L (L.one (𝟙 _)) = 𝟙 G := by
  have h := comp_transl L (idPt f) (L.one (𝟙 _))
  rw [const_one, L.one_mul] at h
  simpa only [idPt, NeronModelInfra.schemeHomOverId, Category.id_comp] using h

theorem transl_comp (s s' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    transl L s ≫ transl L s' = transl L (L.mul (𝟙 _) s' s) := by
  have h := comp_transl L (L.mul f (const f s) (idPt f)) s'
  rw [← L.mul_assoc, ← const_mul] at h
  exact h

scoped instance isIso_transl (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : IsIso (transl L
    s) := by
  refine ⟨⟨transl L (L.inv (𝟙 _) s), ?_, ?_⟩⟩
  · rw [transl_comp, show L.mul (𝟙 _) (L.inv (𝟙 _) s) s = L.one (𝟙 _) from
      L.inv_mul_cancel (𝟙 _) s, transl_one]
  · rw [transl_comp, show L.mul (𝟙 _) s (L.inv (𝟙 _) s) = L.one (𝟙 _) from
      L.mul_inv_cancel (𝟙 _) s, transl_one]

abbrev clpt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) : G :=
  x.1 (IsLocalRing.closedPoint k)

theorem transl_clpt (x s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    transl L s (clpt x) = clpt (L.mul (𝟙 _) s x) := by
  have h := comp_transl L x s
  rw [const_pt] at h
  change (x.1 ≫ transl L s) (IsLocalRing.closedPoint k) = _
  rw [h]

def invG : G ⟶ G := (L.inv f (idPt f)).1

theorem invG_over : invG L ≫ f = f := (L.inv f (idPt f)).2

theorem comp_invG {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) :
    x.1 ≫ invG L = (L.inv t x).1 := by
  have h := inv_natural L f t x.1 x.2 (idPt f)
  rw [comp_idPt] at h
  exact congrArg Subtype.val h

theorem invG_clpt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    invG L (clpt x) = clpt (L.inv (𝟙 _) x) := by
  change (x.1 ≫ invG L) (IsLocalRing.closedPoint k) = _
  rw [comp_invG]

theorem range_kPoint {X : Scheme.{u}} (x : Spec (CommRingCat.of k) ⟶ X) :
    Set.range x = {x (IsLocalRing.closedPoint k)} := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    obtain rfl : s = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rfl
  · rintro rfl; exact ⟨_, rfl⟩

variable [IsAlgClosed k]

theorem exists_clpt_eq {X : Scheme.{u}} (tX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType tX] {s : X} (hs : IsClosed ({s} : Set X)) :
    ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) tX, x.1 (IsLocalRing.closedPoint k) = s :=
  ⟨⟨pointOfClosedPoint tX s hs, pointOfClosedPoint_comp _ _ _⟩, pointOfClosedPoint_apply _ _ _ _⟩

theorem isClosed_clpt {X : Scheme.{u}} (tX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType tX] (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) tX) :
    IsClosed ({x.1 (IsLocalRing.closedPoint k)} : Set X) :=
  (pointEquivClosedPoint tX ⟨x.1, x.2⟩).2

theorem eq_univ_of_forall_clpt_mem {X : Scheme.{u}} (tX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType tX] {C : Set X} (hC : IsClosed C)
    (h : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) tX, x.1 (IsLocalRing.closedPoint k) ∈ C)
      :
    C = Set.univ := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace tX
  have hsub : closedPoints X ⊆ C := by
    intro s hs
    obtain ⟨x, rfl⟩ := exists_clpt_eq tX hs
    exact h x
  apply Set.eq_univ_of_univ_subset
  rw [← closure_closedPoints (X := X)]
  exact closure_minimal hsub hC

theorem range_subset_of_forall_clpt {X Y : Scheme.{u}} (tX : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType tX] (φ : X ⟶ Y) {C : Set Y} (hC : IsClosed C)
    (h : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) tX,
      (x.1 ≫ φ) (IsLocalRing.closedPoint k) ∈ C) :
    Set.range φ ⊆ C := by
  have hpre : φ ⁻¹' C = Set.univ :=
    eq_univ_of_forall_clpt_mem tX (hC.preimage φ.continuous) (fun x => h x)
  rintro _ ⟨z, rfl⟩
  have : z ∈ φ ⁻¹' C := hpre ▸ Set.mem_univ z
  exact this

end Maps

section Submonoid

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Scheme.{u}}
  {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] (L : RelativeGroupLaw k f)
  (Z : Set G) (hZ : IsClosed Z)
  (hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
    x.1 (IsLocalRing.closedPoint k) ∈ Z → y.1 (IsLocalRing.closedPoint k) ∈ Z →
      (L.mul (𝟙 (Spec (CommRingCat.of k))) x y).1 (IsLocalRing.closedPoint k) ∈ Z)

include hZ hmul in
theorem transl_image_subset (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hs : clpt s ∈ Z) : transl L s '' Z ⊆ Z := by
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  have hZeq : Z = closure (Z ∩ closedPoints G) := by
    rw [JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed, hZ.closure_eq]
  conv_lhs => rw [hZeq]
  refine (image_closure_subset_closure_image (transl L s).continuous).trans
    (closure_minimal ?_ hZ)
  rintro _ ⟨z, ⟨hzZ, hzc⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exists_clpt_eq f hzc
  change transl L s (clpt x) ∈ Z
  rw [transl_clpt]
  exact hmul s x hs hzZ

include hZ hmul in
theorem transl_image_eq [QuasiCompact f] (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hs : clpt s ∈ Z) : transl L s '' Z = Z := by
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian G := {}
  have : NoetherianSpace G := IsNoetherian.noetherianSpace
  let φ : G → G := transl L s
  have hφinj : Function.Injective φ := (transl L s).homeomorph.injective
  have hφcl : IsClosedMap φ := (transl L s).homeomorph.isClosedMap
  have hsub : φ '' Z ⊆ Z := transl_image_subset L Z hZ hmul s hs
  have hclosed : ∀ n : ℕ, IsClosed (φ^[n] '' Z) := by
    intro n
    induction n with
    | zero => simpa only [Function.iterate_zero, Set.image_id] using hZ
    | succ n ih =>
      rw [Function.iterate_succ', Set.image_comp]
      exact hφcl _ ih
  let F : ℕ → Closeds G := fun n => ⟨φ^[n] '' Z, hclosed n⟩
  have hanti : ∀ n : ℕ, F (n + 1) ≤ F n := by
    intro n
    change φ^[n + 1] '' Z ⊆ φ^[n] '' Z
    rw [Function.iterate_succ, Set.image_comp]
    exact Set.image_mono hsub
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Closeds G)).has_min (Set.range F) ⟨F 0, 0, rfl⟩
  have heq : F (n + 1) = F n := by
    by_contra hne
    exact hmin (F (n + 1)) ⟨n + 1, rfl⟩ (lt_of_le_of_ne (hanti n) hne)
  have heq' : φ^[n] '' (φ '' Z) = φ^[n] '' Z := by
    have := congrArg (fun C : Closeds G => (C : Set G)) heq
    simp only [F, Function.iterate_succ, Set.image_comp] at this
    exact this
  exact (hφinj.iterate n).image_injective heq'

include hZ hmul in
theorem inv_clpt_mem [QuasiCompact f]
    (hone : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ Z)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hs : clpt s ∈ Z) :
    clpt (L.inv (𝟙 _) s) ∈ Z := by
  have heZ : clpt (L.one (𝟙 _)) ∈ transl L s '' Z := by
    rw [transl_image_eq L Z hZ hmul s hs]; exact hone
  obtain ⟨z, hz, hze⟩ := heZ
  have h2 : transl L s (clpt (L.inv (𝟙 _) s)) = clpt (L.one (𝟙 _)) := by
    rw [transl_clpt, L.mul_inv_cancel (𝟙 _) s]
  have : z = clpt (L.inv (𝟙 _) s) :=
    (transl L s).homeomorph.injective (hze.trans h2.symm)
  rw [← this]; exact hz

end Submonoid

section Subscheme

open AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}

abbrev redSub (Z : Closeds G) : Scheme.{u} := (vanishingIdeal Z).subscheme

abbrev redι (Z : Closeds G) : redSub Z ⟶ G := (vanishingIdeal Z).subschemeι

scoped instance isReduced_redSub (Z : Closeds G) : IsReduced (redSub Z) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker Z).1

theorem range_redι (Z : Closeds G) : Set.range (redι Z) = (Z : Set G) := by
  rw [range_subschemeι]
  rfl

theorem redι_apply_mem (Z : Closeds G) (a : redSub Z) : redι Z a ∈ (Z : Set G) := by
  rw [← range_redι Z]
  exact ⟨a, rfl⟩

def redLift (Z : Closeds G) {T : Scheme.{u}} [IsReduced T] (φ : T ⟶ G)
    (hφ : Set.range φ ⊆ Z) : T ⟶ redSub Z :=
  IsClosedImmersion.lift (redι Z) φ (by
    rw [ker_subschemeι]
    exact (AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker
      Z).2 φ hφ)

@[simp]
theorem redLift_ι (Z : Closeds G) {T : Scheme.{u}} [IsReduced T] (φ : T ⟶ G)
    (hφ : Set.range φ ⊆ Z) : redLift Z φ hφ ≫ redι Z = φ :=
  IsClosedImmersion.lift_fac _ _ _

@[simp]
theorem redLift_ι_assoc (Z : Closeds G) {T : Scheme.{u}} [IsReduced T] (φ : T ⟶ G)
    (hφ : Set.range φ ⊆ Z) {W : Scheme.{u}} (h : G ⟶ W) :
    redLift Z φ hφ ≫ redι Z ≫ h = φ ≫ h := by
  simpa only [Category.assoc] using eq_whisker (redLift_ι Z φ hφ) h

variable (L : RelativeGroupLaw k f) (Z : Closeds G)

def mulMap : pullback (redι Z ≫ f) (redι Z ≫ f) ⟶ G :=
  (L.mul (pullback.fst (redι Z ≫ f) (redι Z ≫ f) ≫ redι Z ≫ f)
    ⟨pullback.fst _ _ ≫ redι Z, by simp only [Category.assoc]⟩
    ⟨pullback.snd _ _ ≫ redι Z, by simpa only [Category.assoc] using pullback.condition.symm⟩).1

theorem lift_mulMap {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (a b : T ⟶ redSub Z) (ha : a ≫ redι Z ≫ f = t) (hb : b ≫ redι Z ≫ f = t) :
    pullback.lift a b (ha.trans hb.symm) ≫ mulMap L Z =
      (L.mul t ⟨a ≫ redι Z, by simpa only [Category.assoc] using ha⟩ ⟨b ≫ redι Z, by simpa only
        [Category.assoc] using hb⟩).1 := by
  have hψ : pullback.lift a b (ha.trans hb.symm) ≫
      (pullback.fst (redι Z ≫ f) (redι Z ≫ f) ≫ redι Z ≫ f) = t := by
    rw [pullback.lift_fst_assoc, ha]
  have hnat := L.mul_natural _ t (pullback.lift a b (ha.trans hb.symm)) hψ
    ⟨pullback.fst _ _ ≫ redι Z, by simp only [Category.assoc]⟩
    ⟨pullback.snd _ _ ≫ redι Z, by simpa only [Category.assoc] using pullback.condition.symm⟩
  have h1 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.fst _ _ ≫ redι Z, by simp only [Category.assoc]⟩ : SchemeHomOver _ f) =
      ⟨a ≫ redι Z, by simpa only [Category.assoc] using ha⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_fst])
  have h2 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.snd _ _ ≫ redι Z, by simpa only [Category.assoc] using pullback.condition.symm⟩ :
        SchemeHomOver _ f) =
      ⟨b ≫ redι Z, by simpa only [Category.assoc] using hb⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_snd])
  rw [h1, h2] at hnat
  exact congrArg Subtype.val hnat

def ratLift (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hs : clpt s ∈ (Z : Set G)) :
    Spec (CommRingCat.of k) ⟶ redSub Z :=
  redLift Z s.1 (by rw [range_kPoint, Set.singleton_subset_iff]; exact hs)

@[simp]
theorem ratLift_ι (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hs : clpt s ∈ (Z : Set G)) : ratLift Z s hs ≫ redι Z = s.1 :=
  redLift_ι _ _ _

@[simp]
theorem ratLift_ι_assoc (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hs : clpt s ∈ (Z : Set G)) {W : Scheme.{u}} (h : G ⟶ W) :
    ratLift Z s hs ≫ redι Z ≫ h = s.1 ≫ h := by
  simpa only [Category.assoc] using eq_whisker (ratLift_ι Z s hs) h

theorem clpt_comp_mem (a : Spec (CommRingCat.of k) ⟶ redSub Z) (ha : (a ≫ redι Z) ≫ f = 𝟙 _) :
    clpt (⟨a ≫ redι Z, ha⟩ : SchemeHomOver (𝟙 _) f) ∈ (Z : Set G) := by
  exact redι_apply_mem Z (a.base (IsLocalRing.closedPoint k : Spec (CommRingCat.of k)))

def oneH (hone : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (Z : Set G)) :
    Spec (CommRingCat.of k) ⟶ redSub Z :=
  ratLift Z (L.one (𝟙 _)) hone

@[simp]
theorem oneH_ι (hone : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (Z : Set G)) :
    oneH L Z hone ≫ redι Z = (L.one (𝟙 _)).1 :=
  ratLift_ι _ _ _

@[simp]
theorem oneH_ι_assoc (hone : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (Z : Set G))
    {W : Scheme.{u}} (h : G ⟶ W) :
    oneH L Z hone ≫ redι Z ≫ h = (L.one (𝟙 _)).1 ≫ h := by
  simpa only [Category.assoc] using eq_whisker (oneH_ι L Z hone) h

variable [IsAlgClosed k] [LocallyOfFiniteType f]

theorem isReduced_pullback : IsReduced (pullback (redι Z ≫ f) (redι Z ≫ f)) := by
  have : IsLocallyNoetherian (redSub Z) := LocallyOfFiniteType.isLocallyNoetherian (redι Z ≫ f)
  have : PerfectField k := IsAlgClosed.perfectField k
  have : GeometricallyReduced (redι Z ≫ f) :=
    AlgebraicGeometry.GeometricallyReduced.of_isReduced_of_perfectField _
  infer_instance

variable (hone : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (Z : Set G))
  (hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
    x.1 (IsLocalRing.closedPoint k) ∈ (Z : Set G) → y.1 (IsLocalRing.closedPoint k) ∈ (Z : Set G) →
      (L.mul (𝟙 (Spec (CommRingCat.of k))) x y).1 (IsLocalRing.closedPoint k) ∈ (Z : Set G))

include hmul in
theorem range_mulMap_subset : Set.range (mulMap L Z) ⊆ (Z : Set G) := by
  refine range_subset_of_forall_clpt (pullback.fst (redι Z ≫ f) (redι Z ≫ f) ≫ redι Z ≫ f)
    (mulMap L Z) Z.2 ?_
  intro ζ
  have ha : (ζ.1 ≫ pullback.fst (redι Z ≫ f) (redι Z ≫ f)) ≫ redι Z ≫ f = 𝟙 _ := by
    simpa only [Category.assoc] using ζ.2
  have hb : (ζ.1 ≫ pullback.snd (redι Z ≫ f) (redι Z ≫ f)) ≫ redι Z ≫ f = 𝟙 _ := by
    rw [Category.assoc, ← pullback.condition]
    exact ζ.2
  have hζ : ζ.1 ≫ mulMap L Z =
      (L.mul (𝟙 _) ⟨(ζ.1 ≫ pullback.fst _ _) ≫ redι Z, by simpa only [Category.assoc] using ha⟩
        ⟨(ζ.1 ≫ pullback.snd _ _) ≫ redι Z, by simpa only [Category.assoc] using hb⟩).1 := by
    have hlift : pullback.lift (ζ.1 ≫ pullback.fst _ _) (ζ.1 ≫ pullback.snd _ _)
        (ha.trans hb.symm) = ζ.1 :=
      pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    rw [← lift_mulMap L Z (𝟙 _) _ _ ha hb, hlift]
  rw [hζ]
  exact hmul _ _ (clpt_comp_mem Z _ (by simpa only [Category.assoc] using ha)) (clpt_comp_mem Z _
    (by simpa only [Category.assoc] using hb))

def mulH : pullback (redι Z ≫ f) (redι Z ≫ f) ⟶ redSub Z :=
  have : IsReduced (pullback (redι Z ≫ f) (redι Z ≫ f)) := isReduced_pullback Z (f := f)
  redLift Z (mulMap L Z) (range_mulMap_subset L Z hmul)

@[simp]
theorem mulH_ι : mulH L Z hmul ≫ redι Z = mulMap L Z := by
  have : IsReduced (pullback (redι Z ≫ f) (redι Z ≫ f)) := isReduced_pullback Z (f := f)
  exact redLift_ι Z (mulMap L Z) (range_mulMap_subset L Z hmul)

@[simp]
theorem mulH_ι_assoc {W : Scheme.{u}} (h : G ⟶ W) :
    mulH L Z hmul ≫ redι Z ≫ h = mulMap L Z ≫ h := by
  simpa only [Category.assoc] using eq_whisker (mulH_ι L Z hmul) h

variable [QuasiCompact f]

include hone hmul in
theorem range_ι_invG_subset : Set.range (redι Z ≫ invG L) ⊆ (Z : Set G) := by
  refine range_subset_of_forall_clpt (redι Z ≫ f) (redι Z ≫ invG L) Z.2 ?_
  intro a
  have ha : (a.1 ≫ redι Z) ≫ f = 𝟙 _ := by simpa only [Category.assoc] using a.2
  have h : a.1 ≫ redι Z ≫ invG L = (L.inv (𝟙 _) ⟨a.1 ≫ redι Z, ha⟩).1 := by
    rw [← Category.assoc]
    exact comp_invG L ⟨a.1 ≫ redι Z, ha⟩
  rw [h]
  exact inv_clpt_mem L (Z : Set G) Z.2 hmul hone _ (clpt_comp_mem Z _ ha)

def invH : redSub Z ⟶ redSub Z :=
  redLift Z (redι Z ≫ invG L) (range_ι_invG_subset L Z hone hmul)

@[simp]
theorem invH_ι : invH L Z hone hmul ≫ redι Z = redι Z ≫ invG L := redLift_ι _ _ _

@[simp]
theorem invH_ι_assoc {W : Scheme.{u}} (h : G ⟶ W) :
    invH L Z hone hmul ≫ redι Z ≫ h = redι Z ≫ invG L ≫ h := by
  simpa only [Category.assoc] using eq_whisker (invH_ι L Z hone hmul) h

end Subscheme

section Points

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)} (Z : Closeds G)

def toG {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (redι Z ≫ f)) :
    SchemeHomOver t f :=
  ⟨x.1 ≫ redι Z, by rw [Category.assoc]; exact x.2⟩

@[local simp]
theorem toG_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (x : SchemeHomOver t (redι Z ≫ f)) : (toG Z x).1 = x.1 ≫ redι Z := rfl

theorem toG_injective {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} :
    Function.Injective (toG Z (f := f) (T := T) (t := t)) := by
  intro x y h
  exact Subtype.ext ((cancel_mono (redι Z)).mp (congrArg Subtype.val h))

theorem toG_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t (redι Z ≫ f)) :
    toG Z (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
      GoodReductionJacobian.schemeHomOverComp ψ hψ (toG Z x) :=
  Subtype.ext (Category.assoc _ _ _)

end Points

section Law

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f) (Z : Closeds G)
  (hone : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (Z : Set G))
  (hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
    x.1 (IsLocalRing.closedPoint k) ∈ (Z : Set G) → y.1 (IsLocalRing.closedPoint k) ∈ (Z : Set G) →
      (L.mul (𝟙 (Spec (CommRingCat.of k))) x y).1 (IsLocalRing.closedPoint k) ∈ (Z : Set G))

def mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (redι Z ≫ f)) :
    SchemeHomOver t (redι Z ≫ f) :=
  ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ mulH L Z hmul, by
    rw [Category.assoc, mulH_ι_assoc, ← Category.assoc, lift_mulMap L Z t x.1 y.1 x.2 y.2]
    exact (L.mul t _ _).2⟩

omit [QuasiCompact f] in
theorem toG_mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (redι Z ≫ f)) :
    toG Z (mulPt L Z hmul t x y) = L.mul t (toG Z x) (toG Z y) := by
  apply Subtype.ext
  rw [toG_coe]
  change (pullback.lift x.1 y.1 _ ≫ mulH L Z hmul) ≫ redι Z = _
  rw [Category.assoc, mulH_ι, lift_mulMap L Z t x.1 y.1 x.2 y.2]
  rfl

def onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) : SchemeHomOver t (redι Z ≫ f) :=
  ⟨t ≫ oneH L Z hone, by
    rw [Category.assoc, oneH_ι_assoc, (L.one (𝟙 _)).2, Category.comp_id]⟩

omit [IsAlgClosed k] [LocallyOfFiniteType f] [QuasiCompact f] in
theorem toG_onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    toG Z (onePt L Z hone t) = L.one t := by
  apply Subtype.ext
  rw [toG_coe, ← const_one L t, const_coe]
  change (t ≫ oneH L Z hone) ≫ redι Z = _
  rw [Category.assoc, oneH_ι]

def invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (redι Z ≫ f)) :
    SchemeHomOver t (redι Z ≫ f) :=
  ⟨x.1 ≫ invH L Z hone hmul, by
    rw [Category.assoc, invH_ι_assoc, invG_over]
    exact x.2⟩

theorem toG_invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t (redι Z ≫ f)) :
    toG Z (invPt L Z hone hmul t x) = L.inv t (toG Z x) := by
  apply Subtype.ext
  rw [toG_coe]
  change (x.1 ≫ invH L Z hone hmul) ≫ redι Z = _
  rw [Category.assoc, invH_ι, ← Category.assoc]
  exact comp_invG L (toG Z x)

def lawH : RelativeGroupLaw k (redι Z ≫ f) where
  mul t x y := mulPt L Z hmul t x y
  one t := onePt L Z hone t
  inv t x := invPt L Z hone hmul t x
  mul_assoc t x y z := by
    apply toG_injective Z
    simp only [toG_mulPt]
    exact L.mul_assoc t _ _ _
  one_mul t x := by
    apply toG_injective Z
    simp only [toG_mulPt, toG_onePt]
    exact L.one_mul t _
  mul_one t x := by
    apply toG_injective Z
    simp only [toG_mulPt, toG_onePt]
    exact L.mul_one t _
  inv_mul_cancel t x := by
    apply toG_injective Z
    simp only [toG_mulPt, toG_invPt, toG_onePt]
    exact L.inv_mul_cancel t _
  mul_natural t t' ψ hψ x y := by
    apply toG_injective Z
    rw [toG_transition]
    simp only [toG_mulPt]
    rw [L.mul_natural t t' ψ hψ, toG_transition, toG_transition]

theorem hom_clause {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t (redι Z ≫ f)) :
    NeronModelInfra.schemeHomOverComp ((lawH L Z hone hmul).mul t x y)
        (⟨redι Z, rfl⟩ : SchemeHomOver (redι Z ≫ f) f) =
      L.mul t (NeronModelInfra.schemeHomOverComp x (⟨redι Z, rfl⟩ : SchemeHomOver (redι Z ≫ f) f))
        (NeronModelInfra.schemeHomOverComp y (⟨redι Z, rfl⟩ : SchemeHomOver (redι Z ≫ f) f)) :=
  toG_mulPt L Z hmul t x y

end Law

theorem main (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (Z : Set ↥G) (hZ : IsClosed Z)
    (hone : (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k) ∈ Z)
    (hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1 (IsLocalRing.closedPoint k) ∈ Z → y.1 (IsLocalRing.closedPoint k) ∈ Z →
        (L.mul (𝟙 (Spec (CommRingCat.of k))) x y).1 (IsLocalRing.closedPoint k) ∈ Z) :
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧ IsReduced H ∧ Set.range i = Z ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) := by
  let Zc : Closeds G := ⟨Z, hZ⟩
  have hone' : clpt (L.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (Zc : Set G) := hone
  have hmul' : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1 (IsLocalRing.closedPoint k) ∈ (Zc : Set G) → y.1 (IsLocalRing.closedPoint k) ∈ (Zc : Set
        G) →
        (L.mul (𝟙 (Spec (CommRingCat.of k))) x y).1 (IsLocalRing.closedPoint k) ∈ (Zc : Set G) :=
    hmul
  refine ⟨redSub Zc, redι Zc, lawH L Zc hone' hmul', inferInstance, inferInstance, range_redι Zc,
    ?_⟩
  intro T t x y
  exact hom_clause L Zc hone' hmul' t x y

end ClosedSubmonoid

end RelativeGroupLaw

end GoodReductionJacobian

end

end AbelianVarieties.NOSProofs.ClosedSubgroups

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.ClosedSubgroups.GoodReductionJacobian.RelativeGroupLaw

theorem exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw k f)
    (Z : Set ↥G) (hZ : IsClosed Z)
    (hone : (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k) ∈ Z)
    (hmul : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1 (IsLocalRing.closedPoint k) ∈ Z → y.1 (IsLocalRing.closedPoint k) ∈ Z →
        (L.mul (𝟙 (Spec (CommRingCat.of k))) x y).1 (IsLocalRing.closedPoint k) ∈ Z) :
    ∃ (H : Scheme.{u}) (i : H ⟶ G) (LH : RelativeGroupLaw k (i ≫ f)),
      IsClosedImmersion i ∧ IsReduced H ∧ Set.range i = Z ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (i ≫ f)),
        NeronModelInfra.schemeHomOverComp (LH.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f))) :=
  ClosedSubmonoid.main k f L Z hZ hone hmul

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoImageNYLL09

section Src_DotTwoNeronPort137

section

namespace AbelianVarieties
namespace NOSProofs
namespace FpqcAffineness
universe u

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MorphismProperty
open AlgebraicGeometry
open TopologicalSpace

private theorem sourceLocal_of_ringHomProperty (P : MorphismProperty Scheme.{u})
    (Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)
    [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance

namespace AlgebraicGeometry
namespace AffineDescent

theorem compactSpace_of_surjective_of_isAffine {P Y : Scheme.{u}} (p : P ⟶ Y) [IsAffine P]
    [Surjective p] : CompactSpace Y := by
  refine ⟨?_⟩
  rw [← p.surjective.range_eq]
  exact isCompact_range p.continuous

theorem quasiSeparatedSpace_of_surjective_of_isAffineHom {P Y : Scheme.{u}} (p : P ⟶ Y)
    [IsAffine P] [IsAffineHom p] [Surjective p] : QuasiSeparatedSpace Y := by
  rw [quasiSeparatedSpace_iff_forall_affineOpens]
  intro U V
  have hU : IsAffineOpen (p ⁻¹ᵁ (U : Y.Opens)) := U.2.preimage p
  have hV : IsAffineOpen (p ⁻¹ᵁ (V : Y.Opens)) := V.2.preimage p
  have hc : IsCompact ((p ⁻¹ᵁ (U : Y.Opens) : Set P) ∩ (p ⁻¹ᵁ (V : Y.Opens) : Set P)) :=
    QuasiSeparatedSpace.inter_isCompact _ _ (p ⁻¹ᵁ (U : Y.Opens)).2 hU.isCompact
      (p ⁻¹ᵁ (V : Y.Opens)).2 hV.isCompact
  have himg : p.base '' ((p ⁻¹ᵁ (U : Y.Opens) : Set P) ∩ (p ⁻¹ᵁ (V : Y.Opens) : Set P)) =
      (U : Set Y) ∩ (V : Set Y) := by
    change p.base '' (p.base ⁻¹' (U : Set Y) ∩ p.base ⁻¹' (V : Set Y)) = _
    rw [← Set.preimage_inter, Set.image_preimage_eq _ p.surjective]
  rw [← himg]
  exact hc.image p.continuous

theorem isPullback_specMap_appTop {R S : CommRingCat.{u}} {Y P : Scheme.{u}} (φ : R ⟶ S)
    (g : Y ⟶ Spec R) (p₁ : P ⟶ Spec S) (p₂ : P ⟶ Y) (H : IsPullback p₁ p₂ (Spec.map φ) g)
    [Flat (Spec.map φ)] [CompactSpace Y] [QuasiSeparatedSpace Y] :
    IsPullback (Spec.map p₁.appTop) (Spec.map p₂.appTop) (Spec.map (Spec.map φ).appTop)
      (Spec.map g.appTop) := by
  have hUST : (⊤ : (Spec S).Opens) ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec R).Opens) := le_rfl
  have hUSX : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ (⊤ : (Spec R).Opens) := le_rfl
  have hUY : (⊤ : P.Opens) = p₂ ⁻¹ᵁ (⊤ : Y.Opens) ⊓ p₁ ⁻¹ᵁ (⊤ : (Spec S).Opens) := by
    change (⊤ : P.Opens) = ⊤ ⊓ ⊤
    exact (inf_idem _).symm
  have hiso := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H.flip hUST hUSX hUY
    (isAffineOpen_top (Spec R)) (isAffineOpen_top (Spec S)) (isCompact_univ)
    (isQuasiSeparated_univ)
  have hpo := (isIso_pushoutSection_iff H.flip hUST hUSX hUY).mp hiso
  have htop {X Z : Scheme.{u}} (f : X ⟶ Z) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
      f.appLE ⊤ ⊤ e = f.appTop := f.appLE_eq_app
  simp only [htop] at hpo
  exact hpo.op.map Scheme.Spec

theorem isAffine_of_isPullback {R S : CommRingCat.{u}} {Y P : Scheme.{u}} (φ : R ⟶ S)
    (g : Y ⟶ Spec R) (p₁ : P ⟶ Spec S) (p₂ : P ⟶ Y) (H : IsPullback p₁ p₂ (Spec.map φ) g)
    [Surjective (Spec.map φ)] [Flat (Spec.map φ)] [IsAffine P] : IsAffine Y := by
  have hp₂a : IsAffineHom p₂ := MorphismProperty.of_isPullback (P := @IsAffineHom) H inferInstance
  have hp₂s : Surjective p₂ := MorphismProperty.of_isPullback (P := @Surjective) H inferInstance
  have : CompactSpace Y := compactSpace_of_surjective_of_isAffine p₂
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_surjective_of_isAffineHom p₂
  have SQ1 := isPullback_specMap_appTop φ g p₁ p₂ H
  have SQiso : IsPullback (Spec S).toSpecΓ (Spec.map φ) (Spec.map (Spec.map φ).appTop)
      (Spec R).toSpecΓ :=
    IsPullback.of_horiz_isIso ⟨(Scheme.toSpecΓ_naturality (Spec.map φ)).symm⟩
  have s := H.paste_horiz SQiso
  rw [Scheme.toSpecΓ_naturality p₁, Scheme.toSpecΓ_naturality g] at s
  have SQ2 : IsPullback P.toSpecΓ p₂ (Spec.map p₂.appTop) Y.toSpecΓ :=
    s.of_right (Scheme.toSpecΓ_naturality p₂).symm SQ1
  have e : Spec.map (Spec.map φ).appTop = inv (Spec S).toSpecΓ ≫ Spec.map φ ≫ (Spec R).toSpecΓ := by
    rw [IsIso.eq_inv_comp, ← Scheme.toSpecΓ_naturality]
  have h1 : Surjective (Spec.map (Spec.map φ).appTop) := by rw [e]; infer_instance
  have h2 : Flat (Spec.map (Spec.map φ).appTop) := by rw [e]; infer_instance
  have hcov : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.map p₂.appTop) :=
    ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) SQ1 h1,
      MorphismProperty.of_isPullback (P := (@Flat : MorphismProperty Scheme.{u})) SQ1 h2⟩,
          inferInstance⟩
  have hiso : (isomorphisms Scheme.{u}) P.toSpecΓ := (isomorphisms.iff _).mpr inferInstance
  have : IsIso Y.toSpecΓ := (isomorphisms.iff _).mp
    (MorphismProperty.of_isPullback_of_descendsAlong (P := isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) SQ2 hcov hiso)
  exact ⟨this⟩

theorem isAffineHom_descendsAlong :
    DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have : IsStableUnderBaseChange (@Surjective : MorphismProperty Scheme.{u}) := inferInstance
  have : IsStableUnderBaseChange (@Flat : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.Flat.isStableUnderBaseChange
  have : IsStableUnderBaseChange (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}) :=
    IsStableUnderBaseChange.inf (P := @Surjective) (Q := @Flat)
  have hsurj : IsMultiplicative (@Surjective : MorphismProperty Scheme.{u}) := inferInstance
  have hflat : IsMultiplicative (@Flat : MorphismProperty Scheme.{u}) := inferInstance
  have : IsStableUnderComposition (@Surjective : MorphismProperty Scheme.{u}) :=
    hsurj.toIsStableUnderComposition
  have : IsStableUnderComposition (@Flat : MorphismProperty Scheme.{u}) :=
    hflat.toIsStableUnderComposition
  have : IsStableUnderComposition (@Surjective ⊓ @Flat : MorphismProperty Scheme.{u}) :=
    IsStableUnderComposition.inf (P := @Surjective) (Q := @Flat)
  have : ContainsIdentities (@Flat : MorphismProperty Scheme.{u}) :=
    hflat.toContainsIdentities
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
    sourceLocal_of_ringHomProperty _ RingHom.Flat
  have : IsZariskiLocalAtTarget (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.Affine.affineHomIsZariskiLocalAtTarget
  apply IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact
    (@IsAffineHom : MorphismProperty Scheme.{u})
    ((@Surjective : MorphismProperty Scheme.{u}) ⊓ (@Flat : MorphismProperty Scheme.{u}))
  · intro X Y f hf
    exact ⟨hf.2, (MorphismProperty.le_def (P := @IsLocalIso) (Q := @Flat)).mp
      (IsLocalIso.le_of_isZariskiLocalAtSource @Flat) f hf.1⟩
  · intro R S Y φ g hφ h
    have : Surjective (Spec.map φ) := hφ.1
    have : Flat (Spec.map φ) := hφ.2
    have : IsAffineHom (pullback.fst (Spec.map φ) g) := h
    have : IsAffine (pullback (Spec.map φ) g) := isAffine_of_isAffineHom (pullback.fst (Spec.map φ)
        g)
    have : IsAffine Y :=
      isAffine_of_isPullback φ g (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _
          _)
    infer_instance

end AffineDescent
end AlgebraicGeometry

end FpqcAffineness
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.FpqcAffineness
universe u
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MorphismProperty
open AlgebraicGeometry
open TopologicalSpace
open AlgebraicGeometry.AffineDescent in
theorem AlgebraicGeometry.IsAffineHom.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong (@IsAffineHom : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  isAffineHom_descendsAlong
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace SeparatedDescent
universe u

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MorphismProperty
open AlgebraicGeometry

end SeparatedDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.SeparatedDescent
universe u
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MorphismProperty
open AlgebraicGeometry
theorem AlgebraicGeometry.IsSeparated.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong (@IsSeparated : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  AlgebraicGeometry.IsSeparated.descendsAlong_fpqc
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace FinitePresentationDescent
universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace LFPSrcDescent

theorem exists_affine_cover (W : Scheme.{u}) [CompactSpace W] :
    ∃ (T : Scheme.{u}) (p : T ⟶ W), Surjective p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧
        IsAffine T := by
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
    FpqcAffineness.sourceLocal_of_ringHomProperty _ RingHom.Flat
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    FpqcAffineness.sourceLocal_of_ringHomProperty _ RingHom.FinitePresentation
  let 𝒰 := W.affineCover.finiteSubcover
  let p : ∐ (fun i : 𝒰.I₀ ↦ 𝒰.X i) ⟶ W := Sigma.desc (fun i ↦ 𝒰.f i)
  refine ⟨_, p, ⟨fun x ↦ ?_⟩, ?_, ?_, inferInstance⟩
  · obtain ⟨i, x, rfl⟩ := W.affineCover.finiteSubcover.exists_eq x
    use Sigma.ι W.affineCover.finiteSubcover.X i x
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
  · exact IsZariskiLocalAtSource.sigmaDesc (P := @Flat) (f := fun i => 𝒰.f i)
      (fun _ => inferInstance)
  · exact IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFinitePresentation)
      (f := fun i => 𝒰.f i) (fun _ => inferInstance)

end LFPSrcDescent

end FinitePresentationDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.FinitePresentationDescent
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
open LFPSrcDescent in
theorem AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_flat_of_surjective
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] [LocallyOfFinitePresentation f]
        [Surjective f]
    [QuasiCompact f] [LocallyOfFinitePresentation (f ≫ g)] : LocallyOfFinitePresentation g := by
  rw [HasRingHomProperty.iff_appLE (P := (@LocallyOfFinitePresentation : MorphismProperty
      Scheme.{u}))]
  intro U V e
  have hU : IsAffineOpen (U : Z.Opens) := U.2
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  set W : X.Opens := f ⁻¹ᵁ (V : Y.Opens) with hWdef
  have hWc : IsCompact (W : Set X) :=
    QuasiCompact.isCompact_preimage (f := f) _ (V : Y.Opens).isOpen hV.isCompact
  have : CompactSpace (W : X.Opens) := isCompact_iff_compactSpace.mp hWc
  obtain ⟨T, p, hp, hpflat, hplfp, hT⟩ := exists_affine_cover (W : X.Opens)
  let q : T ⟶ Y := p ≫ W.ι ≫ f
  have hT' : IsAffineOpen (⊤ : T.Opens) := isAffineOpen_top T
  have hqapp : ∀ t : T, q t = f (p t).val := fun _ ↦ rfl
  have eq : (⊤ : T.Opens) ≤ q ⁻¹ᵁ (V : Y.Opens) := by
    rintro t -
    rw [Scheme.Hom.mem_preimage, hqapp]
    exact (p t).2
  have eqU : (⊤ : T.Opens) ≤ (q ≫ g) ⁻¹ᵁ (U : Z.Opens) := by
    rw [Scheme.Hom.comp_preimage]; exact eq.trans (Scheme.Hom.preimage_mono q e)
  let Tt : T.affineOpens := ⟨⊤, hT'⟩
  set φRA : (Γ(Z, U) : Type u) →+* Γ(Y, V) := (g.appLE U V e).hom with hφRA
  set φAB : (Γ(Y, V) : Type u) →+* Γ(T, ⊤) := (q.appLE V ⊤ eq).hom with hφAB
  have hcomp : φAB.comp φRA = ((q ≫ g).appLE U ⊤ eqU).hom := by
    rw [hφRA, hφAB, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  have : Flat q := by simp only [q]; infer_instance
  have : LocallyOfFinitePresentation q := by simp only [q]; infer_instance
  have : LocallyOfFinitePresentation (q ≫ g) := by
    have : q ≫ g = p ≫ W.ι ≫ (f ≫ g) := by simp only [q, Category.assoc]
    rw [this]; infer_instance
  have hflat : φAB.Flat := by
    rw [hφAB]; exact HasRingHomProperty.appLE (P := (@Flat : MorphismProperty Scheme.{u})) (f := q)
        inferInstance V Tt eq
  have hfpAB : φAB.FinitePresentation := by
    rw [hφAB]; exact HasRingHomProperty.appLE (P := (@LocallyOfFinitePresentation :
        MorphismProperty Scheme.{u})) (f := q)
        inferInstance V Tt eq
  have hfpRB : (φAB.comp φRA).FinitePresentation := by
    rw [hcomp]; exact HasRingHomProperty.appLE (P := (@LocallyOfFinitePresentation :
        MorphismProperty Scheme.{u})) (f := q ≫ g)
        inferInstance U Tt eqU
  have hsurj : Function.Surjective (PrimeSpectrum.comap φAB) := by
    intro 𝔭
    have hy : hV.fromSpec 𝔭 ∈ (V : Y.Opens) := by
      have : hV.fromSpec 𝔭 ∈ Set.range hV.fromSpec := ⟨𝔭, rfl⟩
      rwa [hV.range_fromSpec] at this
    obtain ⟨x, hx⟩ := f.surjective (hV.fromSpec 𝔭)
    have hxW : x ∈ W := by rw [hWdef, Scheme.Hom.mem_preimage, hx]; exact hy
    obtain ⟨t, ht⟩ := hp.surj ⟨x, hxW⟩
    have hqt : q t = hV.fromSpec 𝔭 := by rw [hqapp, ht, ← hx]
    have htr : t ∈ Set.range hT'.fromSpec := by rw [hT'.range_fromSpec]; trivial
    obtain ⟨𝔮, rfl⟩ := htr
    refine ⟨𝔮, ?_⟩
    apply hV.fromSpec.isOpenEmbedding.injective
    have hnat := IsAffineOpen.SpecMap_appLE_fromSpec q hV hT' eq
    have h1 : hV.fromSpec ((Spec.map (q.appLE V ⊤ eq)) 𝔮) = q (hT'.fromSpec 𝔮) := by
      rw [← Scheme.Hom.comp_apply, hnat, Scheme.Hom.comp_apply]
    rw [← hqt, ← h1, hφAB]
    rfl
  algebraize [φRA, φAB, φAB.comp φRA]
  have : Module.FaithfullyFlat (Γ(Y, V) : Type u) (Γ(T, ⊤) : Type u) :=
    Module.FaithfullyFlat.of_comap_surjective hsurj
  exact Algebra.FinitePresentation.of_faithfullyFlat_of_finitePresentation (Γ(Z, U) : Type u) (Γ(Y,
      V) : Type u) (Γ(T, ⊤) : Type u)
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace NoetherianDescent
universe u

open CategoryTheory AlgebraicGeometry

namespace NoethDesc

theorem isNoetherianRing_of_faithfullyFlat (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsNoetherianRing B] : IsNoetherianRing A := by
  have hmono : StrictMono (Ideal.map (algebraMap A B)) :=
    Monotone.strictMono_of_injective (fun I J h => Ideal.map_mono h)
        Ideal.map_injective_of_faithfullyFlat
  have : WellFoundedGT (Ideal B) := isNoetherian_iff.mp (isNoetherianRing_iff.mp
      inferInstance)
  have : WellFoundedGT (Ideal A) := hmono.wellFoundedGT
  exact isNoetherianRing_iff.mpr (isNoetherian_iff.mpr inferInstance)

theorem flat_pi {R : Type*} [CommRing R] {ι : Type*} [Finite ι] (S : ι → Type*) [∀ i, CommRing (S
    i)] [∀ i, Algebra R (S i)]
    [∀ i, Module.Flat R (S i)] : Module.Flat R (Π i, S i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have : Module.Flat R (DirectSum ι S) := Module.Flat.directSum_iff.mpr inferInstance
  exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι S).symm

end NoethDesc

end NoetherianDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.NoetherianDescent
universe u
open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.isLocallyNoetherian_of_flat_of_surjective_of_quasiCompact
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f] [QuasiCompact f] [IsLocallyNoetherian X]
        :
    IsLocallyNoetherian Y := by
  classical
  refine ⟨fun V => ?_⟩
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  have hc : IsCompact ((f ⁻¹ᵁ (V : Y.Opens) : X.Opens) : Set X) := f.isCompact_preimage
      V.2.isCompact
  obtain ⟨s, hs, hsU⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hc
  have : Finite s := hs.to_subtype
  have hle : ∀ i : s, ((i : X.affineOpens) : X.Opens) ≤ f ⁻¹ᵁ (V : Y.Opens) := by
    intro i
    rw [hsU]
    exact le_iSup₂ (f := fun (j : X.affineOpens) (_ : j ∈ s) => (j : X.Opens)) i.1 i.2
  let R := Γ(Y, (V : Y.Opens))
  let S : s → Type _ := fun i => Γ(X, ((i : X.affineOpens) : X.Opens))
  let φ : ∀ i : s, R →+* S i := fun i => (f.appLE (V : Y.Opens) ((i : X.affineOpens) : X.Opens)
      (hle i)).hom
  let : ∀ i : s, Algebra R (S i) := fun i => (φ i).toAlgebra
  have : ∀ i : s, Module.Flat R (S i) := fun i => by
    have hflat : (φ i).Flat :=
      HasRingHomProperty.appLE (P := @AlgebraicGeometry.Flat) f (inferInstance :
          AlgebraicGeometry.Flat f) V i.1 (hle i)
    exact hflat
  have : ∀ i : s, IsNoetherianRing (S i) := fun i => IsLocallyNoetherian.component_noetherian (i :
      X.affineOpens)
  have : Module.Flat R (Π i : s, S i) := NoethDesc.flat_pi S
  have : IsNoetherianRing (Π i : s, S i) := inferInstance
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R (Π i : s, S i))) := by
    intro 𝔭
    let y : Y := hV.fromSpec.base 𝔭
    obtain ⟨x, hx⟩ := (‹Surjective f›).surj y
    have hxV : x ∈ (f ⁻¹ᵁ (V : Y.Opens) : X.Opens) := by
      change f.base x ∈ (V : Y.Opens)
      rw [hx]
      have hy : y ∈ Set.range hV.fromSpec.base := ⟨𝔭, rfl⟩
      rw [hV.range_fromSpec] at hy
      exact hy
    rw [hsU] at hxV
    obtain ⟨i, hi, hxi⟩ : ∃ i ∈ s, x ∈ ((i : X.affineOpens) : X.Opens) := by
      simpa only [TopologicalSpace.Opens.mem_iSup, exists_prop] using hxV
    obtain ⟨𝔮, h𝔮⟩ : ∃ 𝔮 : PrimeSpectrum (S ⟨i, hi⟩),
        (i : X.affineOpens).2.fromSpec.base 𝔮 = x := by
      have : x ∈ Set.range (i : X.affineOpens).2.fromSpec.base := by
        rw [(i : X.affineOpens).2.range_fromSpec]
        exact hxi
      exact this
    have hcomap : PrimeSpectrum.comap (φ ⟨i, hi⟩) 𝔮 = 𝔭 := by
      have hnat := IsAffineOpen.SpecMap_appLE_fromSpec f V.2 (i : X.affineOpens).2 (hle ⟨i, hi⟩)
      have h1 : hV.fromSpec.base ((Spec.map (f.appLE (V : Y.Opens) ((i : X.affineOpens) : X.Opens)
          (hle ⟨i, hi⟩))).base 𝔮) = hV.fromSpec.base 𝔭 := by
        have h2 := congrArg (fun k : Spec Γ(X, ((i : X.affineOpens) : X.Opens)) ⟶ Y =>
          k.base 𝔮) hnat
        change hV.fromSpec.base ((Spec.map (f.appLE (V : Y.Opens)
          ((i : X.affineOpens) : X.Opens) (hle ⟨i, hi⟩))).base 𝔮) =
            f.base ((i : X.affineOpens).2.fromSpec.base 𝔮) at h2
        exact h2.trans ((congrArg f.base h𝔮).trans hx)
      exact hV.fromSpec.isOpenEmbedding.injective h1
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun i : s => S i) ⟨i, hi⟩) 𝔮, ?_⟩
    rw [← hcomap, ← PrimeSpectrum.comap_comp_apply]
    rfl
  have : Module.FaithfullyFlat R (Π i : s, S i) := Module.FaithfullyFlat.of_comap_surjective hsurj
  exact NoethDesc.isNoetherianRing_of_faithfullyFlat R (Π i : s, S i)
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace NoetherianFinitePresentation
open AlgebraicGeometry CategoryTheory

universe u

end NoetherianFinitePresentation
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.NoetherianFinitePresentation
open AlgebraicGeometry CategoryTheory
universe u
theorem AlgebraicGeometry.locallyOfFinitePresentation_of_comp_eq_of_isLocallyNoetherian
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : X ⟶ Y) (w : h ≫ g = f)
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [IsLocallyNoetherian S] :
    LocallyOfFinitePresentation h := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : LocallyOfFiniteType (h ≫ g) := by rw [w]; infer_instance
  have : LocallyOfFiniteType h := locallyOfFiniteType_of_comp h g
  infer_instance
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace AffineFlatDescent
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
namespace AlgebraicGeometry
namespace Flat
open Flat
end Flat
theorem Flat.of_comp_aux {X Y S : Scheme.{u}} (σ : X ⟶ Y) (y : Y ⟶ S)
    [hc : Flat (σ ≫ y)] [IsAffineHom σ] [Flat σ] [Surjective σ] : Flat y := by
  rw [HasRingHomProperty.iff_appLE (P := (@Flat : MorphismProperty Scheme.{u}))]
  intro W V e
  let U : X.affineOpens := ⟨σ ⁻¹ᵁ (V : Y.Opens), V.2.preimage σ⟩
  have eU : (U : X.Opens) ≤ σ ⁻¹ᵁ (V : Y.Opens) := le_rfl
  have eWU : (U : X.Opens) ≤ (σ ≫ y) ⁻¹ᵁ (W : S.Opens) := fun x hx => e hx
  let φ := y.appLE W V e
  let ψ := σ.appLE V U eU
  have hcomp : φ ≫ ψ = (σ ≫ y).appLE W U eWU := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have hAC : ((σ ≫ y).appLE W U eWU).hom.Flat := HasRingHomProperty.appLE @Flat (σ ≫ y) hc W U eWU
  have hψflat : ψ.hom.Flat := HasRingHomProperty.appLE @Flat σ inferInstance V U eU
  have hψsurj : Function.Surjective (PrimeSpectrum.comap ψ.hom) := by
    intro p
    obtain ⟨x, hx⟩ := σ.surjective (V.2.fromSpec p)
    have hxU : x ∈ (U : X.Opens) := by
      change σ x ∈ (V : Y.Opens)
      rw [hx]
      exact V.2.range_fromSpec.le ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := U.2.range_fromSpec.ge hxU
    refine ⟨q, V.2.isOpenImmersion_fromSpec.base_open.injective ?_⟩
    change V.2.fromSpec (Spec.map ψ q) = V.2.fromSpec p
    rw [← hx, ← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec σ V.2 U.2 eU,
      Scheme.Hom.comp_apply]
  have hψ : ψ.hom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hψflat, hψsurj⟩
  rw [← hcomp, CommRingCat.hom_comp] at hAC
  algebraize [φ.hom, ψ.hom, ψ.hom.comp φ.hom]
  exact Module.Flat.of_flat_of_faithfullyFlat_right Γ(S, W) Γ(Y, V) Γ(X, U)
end AlgebraicGeometry

end AffineFlatDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.AffineFlatDescent
universe u
open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open TensorProduct
theorem AlgebraicGeometry.Flat.of_comp_of_isAffineHom_of_flat_of_surjective {X Y S :
    Scheme.{u}}
    (σ : X ⟶ Y) (y : Y ⟶ S) [Flat (σ ≫ y)] [IsAffineHom σ] [Flat σ] [Surjective σ] : Flat y :=
  AlgebraicGeometry.Flat.of_comp_aux σ y
end
end

section

namespace AbelianVarieties
namespace NOSProofs
namespace FlatDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EAlpha

theorem surjective_specMap_stalkMap {X U : Scheme.{u}} (c : X ⟶ U) [Flat c] (x : ↥X) :
    Surjective (Spec.map (c.stalkMap x)) := by
  let : Algebra (U.presheaf.stalk (c.base x)) (X.presheaf.stalk x) := (c.stalkMap x).hom.toAlgebra
  have : Module.Flat (U.presheaf.stalk (c.base x)) (X.presheaf.stalk x) := Flat.stalkMap c x
  have : IsLocalHom (algebraMap (U.presheaf.stalk (c.base x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (c.stalkMap x).hom)
  have : Module.FaithfullyFlat (U.presheaf.stalk (c.base x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact (surjective_iff (Spec.map (c.stalkMap x))).mpr
      PrimeSpectrum.comap_surjective_of_faithfullyFlat

theorem main {X U Y : Scheme.{u}} (c : X ⟶ U) [Flat c] [Surjective c] (p : U ⟶ Y) [Flat (c ≫ p)] :
    Flat p := by
  refine Flat.of_stalkMap p fun u => ?_
  obtain ⟨x, rfl⟩ := c.surjective u
  have hcomp : ((c ≫ p).stalkMap x).hom.Flat := Flat.stalkMap (c ≫ p) x
  rw [Scheme.Hom.stalkMap_comp] at hcomp
  have h1 : Flat (Spec.map (c.stalkMap x)) := Flat.SpecMap_iff.2 (Flat.stalkMap c x)
  have h2 : Surjective (Spec.map (c.stalkMap x)) := surjective_specMap_stalkMap c x
  have h3 : Flat (Spec.map (c.stalkMap x) ≫ Spec.map (p.stalkMap (c.base x))) := by
    rw [← Spec.map_comp]; exact Flat.SpecMap_iff.2 hcomp
  exact Flat.SpecMap_iff.1
    (AlgebraicGeometry.Flat.of_comp_of_isAffineHom_of_flat_of_surjective (Spec.map (c.stalkMap x))
      (Spec.map (p.stalkMap (c.base x))))

end EAlpha

end FlatDescent
end NOSProofs
end AbelianVarieties
section
open AbelianVarieties AbelianVarieties.NOSProofs AbelianVarieties.NOSProofs.FlatDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
theorem AlgebraicGeometry.Flat.of_comp_of_flat_of_surjective {X U Y : Scheme.{u}} (c : X ⟶
    U) [Flat c]
    [Surjective c] (p : U ⟶ Y) [Flat (c ≫ p)] : Flat p :=
  EAlpha.main c p
end
end

end Src_DotTwoNeronPort137

section Src_DotTwoNeronPort302

section

namespace SchemeTheory.DilatationBaseChange.Polynomial

universe u v

namespace PolynomialCoordinates

open AffineDilatation MvPolynomial

variable {R : Type u} [CommRing R] (π : R) (σ τ : Type v)

noncomputable abbrev J : Ideal (MvPolynomial (σ ⊕ τ) R) :=
  Ideal.span (insert (MvPolynomial.C π) (Set.range fun j : τ => (MvPolynomial.X (Sum.inr j) :
    MvPolynomial (σ ⊕ τ) R)))

abbrev D : Type (max u v) := AffineDilatation.Ring (J π σ τ) (MvPolynomial.C π)

abbrev L : Type (max u v) := Localization.Away (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R)

noncomputable abbrev aPow : Submonoid.powers (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R) :=
  ⟨MvPolynomial.C π, Submonoid.mem_powers _⟩

theorem X_inr_mem (j : τ) : (MvPolynomial.X (Sum.inr j) : MvPolynomial (σ ⊕ τ) R) ∈ J π σ τ :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

noncomputable def v : σ ⊕ τ → D π σ τ
  | Sum.inl i => algebraMap (MvPolynomial (σ ⊕ τ) R) (D π σ τ) (MvPolynomial.X (Sum.inl i))
  | Sum.inr j => divElem (J π σ τ) (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j)) (X_inr_mem π
    σ τ j)

noncomputable def g : MvPolynomial (σ ⊕ τ) R →ₐ[R] D π σ τ := MvPolynomial.aeval (v π σ τ)

noncomputable def θ : MvPolynomial (σ ⊕ τ) R →ₐ[R] MvPolynomial (σ ⊕ τ) R :=
  MvPolynomial.aeval fun k : σ ⊕ τ => match k with
    | Sum.inl i => MvPolynomial.X (Sum.inl i)
    | Sum.inr j => MvPolynomial.C π * MvPolynomial.X (Sum.inr j)

theorem θ_X_inl (i : σ) : θ π σ τ (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X (Sum.inl i) := by
  simp only [θ, MvPolynomial.aeval_X]

theorem θ_X_inr (j : τ) :
    θ π σ τ (MvPolynomial.X (Sum.inr j)) = MvPolynomial.C π * MvPolynomial.X (Sum.inr j) := by
  simp only [θ, MvPolynomial.aeval_X]

theorem θ_C (r : R) : θ π σ τ (MvPolynomial.C r) = MvPolynomial.C r := by
  simp only [θ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

noncomputable def ψ : MvPolynomial (σ ⊕ τ) R →ₐ[R] L π σ τ :=
  ((subalgebra (J π σ τ) (MvPolynomial.C π)).val.restrictScalars R).comp (g π σ τ)

theorem ψ_apply (p : MvPolynomial (σ ⊕ τ) R) : ψ π σ τ p = ((g π σ τ p : D π σ τ) : L π σ τ) := rfl

theorem ψ_X_inl (i : σ) :
    ψ π σ τ (MvPolynomial.X (Sum.inl i)) =
      algebraMap (MvPolynomial (σ ⊕ τ) R) (L π σ τ) (MvPolynomial.X (Sum.inl i)) := by
  rw [ψ_apply, g, MvPolynomial.aeval_X]; rfl

theorem ψ_X_inr (j : τ) :
    ψ π σ τ (MvPolynomial.X (Sum.inr j)) =
      IsLocalization.mk' (L π σ τ) (MvPolynomial.X (Sum.inr j)) (aPow π σ τ) := by
  rw [ψ_apply, g, MvPolynomial.aeval_X]; rfl

theorem ψ_C (r : R) :
    ψ π σ τ (MvPolynomial.C r) = algebraMap (MvPolynomial (σ ⊕ τ) R) (L π σ τ) (MvPolynomial.C
      r) := by
  have hC : (MvPolynomial.C r : MvPolynomial (σ ⊕ τ) R) = algebraMap R (MvPolynomial (σ ⊕ τ) R)
    r := rfl
  rw [hC, AlgHom.commutes, IsScalarTower.algebraMap_apply R (MvPolynomial (σ ⊕ τ) R) (L π σ τ)]

theorem ψ_θ (p : MvPolynomial (σ ⊕ τ) R) : ψ π σ τ (θ π σ τ p) = algebraMap _ (L π σ τ) p := by
  suffices h : (ψ π σ τ).comp (θ π σ τ) = IsScalarTower.toAlgHom R (MvPolynomial (σ ⊕ τ) R) (L π
    σ τ) from
    AlgHom.congr_fun h p
  refine MvPolynomial.algHom_ext fun k => ?_
  rcases k with i | j
  · rw [AlgHom.comp_apply, θ_X_inl, ψ_X_inl]; rfl
  · rw [AlgHom.comp_apply, θ_X_inr, map_mul, ψ_C, ψ_X_inr]
    exact IsLocalization.mk'_spec' (L π σ τ) _ (aPow π σ τ)

theorem powers_le_nonZeroDivisors (hπ : IsSMulRegular R π) :
    Submonoid.powers (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R) ≤ nonZeroDivisors (MvPolynomial
      (σ ⊕ τ) R) := by
  rw [Submonoid.powers_le]
  have hreg : IsSMulRegular (MvPolynomial (σ ⊕ τ) R) π := by
    intro p q h
    ext m
    exact hπ (by
      simpa only [MvPolynomial.coeff_smul] using
        congrArg (fun t : MvPolynomial (σ ⊕ τ) R => t.coeff m) h)
  rw [mem_nonZeroDivisors_iff_right]
  intro p hp
  rw [mul_comm, MvPolynomial.C_mul'] at hp
  exact hreg (show π • p = π • (0 : MvPolynomial (σ ⊕ τ) R) by rw [hp, smul_zero])

noncomputable def Θ : L π σ τ →+* L π σ τ :=
  IsLocalization.map (M := Submonoid.powers (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R))
    (T := Submonoid.powers (MvPolynomial.C π : MvPolynomial (σ ⊕ τ) R)) (L π σ τ)
    (θ π σ τ).toRingHom (by
      rw [Submonoid.powers_le, Submonoid.mem_comap]
      change θ π σ τ (MvPolynomial.C π) ∈ _
      rw [θ_C]; exact Submonoid.mem_powers _)

theorem Θ_ψ : (Θ π σ τ).comp (ψ π σ τ).toRingHom = algebraMap (MvPolynomial (σ ⊕ τ) R) (L π σ τ)
  := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · change Θ π σ τ (ψ π σ τ (MvPolynomial.C r)) = _
    rw [ψ_C, Θ, IsLocalization.map_eq]
    change algebraMap _ (L π σ τ) (θ π σ τ (MvPolynomial.C r)) = _
    rw [θ_C]
  · change Θ π σ τ (ψ π σ τ (MvPolynomial.X k)) = _
    rcases k with i | j
    · rw [ψ_X_inl, Θ, IsLocalization.map_eq]
      change algebraMap _ (L π σ τ) (θ π σ τ (MvPolynomial.X (Sum.inl i))) = _
      rw [θ_X_inl]
    · rw [ψ_X_inr, Θ, IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq_mul]
      change algebraMap _ (L π σ τ) (θ π σ τ (MvPolynomial.X (Sum.inr j))) =
        algebraMap _ (L π σ τ) (MvPolynomial.X (Sum.inr j)) * algebraMap _ (L π σ τ) (θ π σ τ
          (MvPolynomial.C π))
      rw [θ_X_inr, θ_C, map_mul, mul_comm]

theorem g_injective (hπ : IsSMulRegular R π) : Function.Injective (g π σ τ) := by
  intro p q h
  have h' : ψ π σ τ p = ψ π σ τ q := by rw [ψ_apply, ψ_apply, h]
  have h'' : algebraMap _ (L π σ τ) p = algebraMap _ (L π σ τ) q := by
    rw [← Θ_ψ]; exact congrArg (Θ π σ τ) h'
  exact IsLocalization.injective (L π σ τ) (powers_le_nonZeroDivisors π σ τ hπ) h''

theorem gen_subset_range :
    gen (J π σ τ) (MvPolynomial.C π) ⊆ Set.range (ψ π σ τ) := by
  rintro _ ⟨q, hq, rfl⟩
  change IsLocalization.mk' (L π σ τ) q (aPow π σ τ) ∈ Set.range (ψ π σ τ)
  change q ∈ Submodule.span _ _ at hq
  induction hq using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨j, rfl⟩
    · exact ⟨1, by rw [map_one, IsLocalization.mk'_self]⟩
    · exact ⟨MvPolynomial.X (Sum.inr j), ψ_X_inr π σ τ j⟩
  | zero => exact ⟨0, by rw [map_zero, IsLocalization.mk'_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    refine ⟨p + q, ?_⟩
    rw [map_add, hp, hq, IsLocalization.mk'_eq_mul_mk'_one x, IsLocalization.mk'_eq_mul_mk'_one y,
      IsLocalization.mk'_eq_mul_mk'_one (x + y), map_add, add_mul]
  | smul c x _ hx =>
    obtain ⟨p, hp⟩ := hx
    refine ⟨θ π σ τ c * p, ?_⟩
    rw [map_mul, hp, ψ_θ, smul_eq_mul, IsLocalization.mul_mk'_eq_mk'_of_mul]

theorem g_surjective : Function.Surjective (g π σ τ) := by
  let T : Subalgebra (MvPolynomial (σ ⊕ τ) R) (L π σ τ) :=
    { carrier := Set.range (ψ π σ τ)
      mul_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p * q, map_mul _ _ _⟩
      one_mem' := ⟨1, map_one _⟩, add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      algebraMap_mem' := fun p => ⟨θ π σ τ p, ψ_θ π σ τ p⟩ }
  have hle : subalgebra (J π σ τ) (MvPolynomial.C π) ≤ T := Algebra.adjoin_le (gen_subset_range
    π σ τ)
  intro d
  obtain ⟨p, hp⟩ := hle d.2
  exact ⟨p, Subtype.ext hp⟩

noncomputable def e (hπ : IsSMulRegular R π) : D π σ τ ≃ₐ[R] MvPolynomial (σ ⊕ τ) R :=
  (AlgEquiv.ofBijective (g π σ τ) ⟨g_injective π σ τ hπ, g_surjective π σ τ⟩).symm

theorem e_symm_apply (hπ : IsSMulRegular R π) (p : MvPolynomial (σ ⊕ τ) R) :
    (e π σ τ hπ).symm p = g π σ τ p := rfl

theorem e_apply_of_eq (hπ : IsSMulRegular R π) (d : D π σ τ) (p : MvPolynomial (σ ⊕ τ) R)
    (h : g π σ τ p = d) : e π σ τ hπ d = p := by
  rw [← h, ← e_symm_apply π σ τ hπ p, AlgEquiv.apply_symm_apply]

end PolynomialCoordinates

end Polynomial
end DilatationBaseChange
end SchemeTheory
end
section
open SchemeTheory
open SchemeTheory.DilatationBaseChange
open SchemeTheory.DilatationBaseChange.Polynomial
universe u v

open PolynomialCoordinates AffineDilatation in
theorem AffineDilatation.nonempty_algEquiv_mvPolynomial_sum
    {R : Type u} [CommRing R] (π : R) (hπ : IsSMulRegular R π) (σ : Type v) (τ : Type v) :
    ∃ e : AffineDilatation.Ring
          (Ideal.span (insert (MvPolynomial.C π) (Set.range fun j : τ => (MvPolynomial.X
            (Sum.inr j) : MvPolynomial (σ ⊕ τ) R))))
          (MvPolynomial.C π) ≃ₐ[R] MvPolynomial (σ ⊕ τ) R,
      (∀ i : σ, e (algebraMap (MvPolynomial (σ ⊕ τ) R) _ (MvPolynomial.X (Sum.inl i))) =
        MvPolynomial.X (Sum.inl i)) ∧
      (∀ j : τ, e (AffineDilatation.divElem _ (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j))
          (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))) = MvPolynomial.X (Sum.inr j)) ∧
      (∀ j : τ, e (algebraMap (MvPolynomial (σ ⊕ τ) R) _ (MvPolynomial.X (Sum.inr j))) =
          MvPolynomial.C π * MvPolynomial.X (Sum.inr j)) := by
  refine ⟨PolynomialCoordinates.e π σ τ hπ, fun i => ?_, fun j => ?_, fun j => ?_⟩
  · apply e_apply_of_eq
    rw [g, MvPolynomial.aeval_X]; rfl
  · apply e_apply_of_eq
    rw [g, MvPolynomial.aeval_X]; rfl
  · apply e_apply_of_eq
    rw [map_mul, g, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply R (MvPolynomial (σ ⊕ τ) R) (D π σ τ),
        MvPolynomial.algebraMap_eq]
    exact algebraMap_mul_divElem (J π σ τ) (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j))
      (X_inr_mem π σ τ j)
end

section

namespace SchemeTheory.DilatationBaseChange.Tensor

open TensorProduct

universe u

end Tensor
end DilatationBaseChange
end SchemeTheory
end
section
open SchemeTheory
open SchemeTheory.DilatationBaseChange
open SchemeTheory.DilatationBaseChange.Tensor
open TensorProduct

universe u

theorem AffineDilatation.nonempty_algEquiv_tensorProduct_of_flat_of_map_eq
    {P : Type u} [CommRing P] (I : Ideal P) (a : P) (ha : a ∈ I)
    {C : Type u} [CommRing C] [Algebra P C] [Module.Flat P C]
    (J : Ideal C) (b : C) (hJ : I.map (algebraMap P C) = J) (hb : algebraMap P C a = b) :
    ∃ e : C ⊗[P] AffineDilatation.Ring I a ≃ₐ[C] AffineDilatation.Ring J b,
      ∀ (g : P) (hg : g ∈ I),
        e (1 ⊗ₜ AffineDilatation.divElem I a g hg) =
          AffineDilatation.divElem J b (algebraMap P C g) (hJ ▸ Ideal.mem_map_of_mem (algebraMap
            P C) hg) := by
  subst hJ
  subst hb
  classical
  let P' := AffineDilatation.Ring I a
  let φ := algebraMap P C
  let I' : Ideal C := I.map φ
  let a' : C := φ a
  let C' := AffineDilatation.Ring I' a'
  let T := C ⊗[P] P'
  have ha' : a' ∈ I' := Ideal.mem_map_of_mem _ ha
  obtain ⟨hregP', hIP'⟩ := AffineDilatation.isSMulRegular_and_map_eq_span_singleton I a ha
  obtain ⟨hregC', hIC'⟩ := AffineDilatation.isSMulRegular_and_map_eq_span_singleton I' a' ha'
  have hmulP' : Function.Injective (LinearMap.lsmul P P' a) := fun x y h => hregP' h
  have keyMul : ∀ t : T, LinearMap.lTensor C (LinearMap.lsmul P P' a) t = algebraMap P T a * t
    := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c p =>
        rw [LinearMap.lTensor_tmul, LinearMap.lsmul_apply, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Algebra.smul_def, smul_tmul]
    | add s t hs ht => rw [map_add, hs, ht, mul_add]
  have hinjT := Module.Flat.lTensor_preserves_injective_linearMap (M := C) (LinearMap.lsmul P P'
    a) hmulP'
  have hregMul : ∀ x y : T, algebraMap P T a * x = algebraMap P T a * y → x = y := by
    intro x y hxy
    apply hinjT
    rw [keyMul, keyMul]; exact hxy
  have ha'T : algebraMap C T a' = algebraMap P T a := (IsScalarTower.algebraMap_apply P C T a).symm
  have ha'C' : algebraMap C C' a' = algebraMap P C' a := (IsScalarTower.algebraMap_apply P C C'
    a).symm
  have hregT : IsSMulRegular T a' := by
    intro x y hxy
    have hxy' : algebraMap C T a' * x = algebraMap C T a' * y :=
      (Algebra.smul_def a' x).symm.trans (hxy.trans (Algebra.smul_def a' y))
    rw [ha'T] at hxy'
    exact hregMul x y hxy'
  have hregTa : IsSMulRegular T a := by
    intro x y hxy
    exact hregMul x y
      ((Algebra.smul_def a x).symm.trans (hxy.trans (Algebra.smul_def a y)))
  have hregC'a : IsSMulRegular C' a := fun x y hxy => hregC' (by
    have h : a • x = a • y := hxy
    change a' • x = a' • y
    rwa [Algebra.smul_def, Algebra.smul_def, ← ha'C', ← Algebra.smul_def, ← Algebra.smul_def] at h)
  have hmapT : I.map (algebraMap P T) = Ideal.span {algebraMap P T a} := by
    have : algebraMap P T = (Algebra.TensorProduct.includeRight : P' →ₐ[P] T).toRingHom.comp
      (algebraMap P P') := by
      ext p
      change algebraMap P T p = Algebra.TensorProduct.includeRight (algebraMap P P' p)
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one,
        tmul_smul, Algebra.TensorProduct.one_def]
    rw [this, ← Ideal.map_map, hIP', Ideal.map_span, Set.image_singleton]
    rfl
  have hIT : I'.map (algebraMap C T) ≤ Ideal.span {algebraMap C T a'} := by
    have h1 : I'.map (algebraMap C T) = I.map (algebraMap P T) := by
      change (I.map φ).map (algebraMap C T) = _
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    rw [h1, hmapT, ha'T]
  have hIC'P : I.map (algebraMap P C') ≤ Ideal.span {algebraMap P C' a} := by
    have : I.map (algebraMap P C') = I'.map (algebraMap C C') := by
      change _ = (I.map φ).map (algebraMap C C')
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    rw [this, IsScalarTower.algebraMap_apply P C C' a]
    exact hIC'.le
  obtain ⟨⟨α⟩, -⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I' a' (C
    := T) hregT hIT
  obtain ⟨⟨γ⟩, -⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a (C
    := C') hregC'a hIC'P
  let β : T →ₐ[C] C' := Algebra.TensorProduct.lift (Algebra.ofId C C') γ (fun x y => Commute.all
    _ _)
  obtain ⟨-, hC'uniq⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I'
    a' (C := C') hregC' hIC'.le
  have hβα : β.comp α = AlgHom.id C C' := hC'uniq.elim _ _
  obtain ⟨-, hTuniq⟩ := AffineDilatation.nonempty_algHom_and_subsingleton_of_isSMulRegular I a
    (C := T) hregTa hmapT.le
  have hαγ : (α.restrictScalars P).comp γ = Algebra.TensorProduct.includeRight := hTuniq.elim _ _
  have hαγ' : ∀ p : P', α (γ p) = (1 : C) ⊗ₜ[P] p := fun p => by
    have := congrArg (fun f : P' →ₐ[P] T => f p) hαγ
    exact this
  have hαβ : α.comp β = AlgHom.id C T := by
    apply Algebra.TensorProduct.ext'
    intro c p
    rw [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.lift_tmul, map_mul, hαγ',
      Algebra.ofId_apply,
      AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
  let e : T ≃ₐ[C] C' := AlgEquiv.ofAlgHom β α hβα hαβ
  refine ⟨e, fun g hg => ?_⟩
  have he : ∀ t : T, e t = β t := fun t => rfl
  rw [he, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  apply hregC'
  change a' • γ (AffineDilatation.divElem I a g hg) = a' • AffineDilatation.divElem I' a' (φ g) _
  rw [Algebra.smul_def, Algebra.smul_def, AffineDilatation.algebraMap_mul_divElem, ha'C', ←
    γ.commutes, ← map_mul,
    AffineDilatation.algebraMap_mul_divElem, γ.commutes]
  exact IsScalarTower.algebraMap_apply P C C' g
end

section

namespace SchemeTheory.DilatationBaseChange.Kaehler

open TensorProduct KaehlerDifferential

universe u

namespace KaehlerBasis

open TensorProduct

theorem exists_algebra_formallyEtale
    {P P' C C' : Type u} [CommRing P] [CommRing P'] [CommRing C] [CommRing C']
    [Algebra P P'] [Algebra P C] [Algebra C C'] [Algebra P C'] [IsScalarTower P C C']
      [Algebra.FormallyEtale P C]
    (e : C ⊗[P] P' ≃ₐ[C] C') :
    ∃ _ : Algebra P' C', IsScalarTower P P' C' ∧ Algebra.FormallyEtale P' C' ∧
      ∀ p' : P', algebraMap P' C' p' = e ((1 : C) ⊗ₜ p') := by
  let θ : P' ⊗[P] C ≃ₐ[P] C' := (Algebra.TensorProduct.comm P P' C).trans (e.restrictScalars P)
  have hθ : ∀ (p' : P') (c : C), θ (p' ⊗ₜ c) = e (c ⊗ₜ p') := fun p' c => by
    change (e.restrictScalars P) ((Algebra.TensorProduct.comm P P' C) (p' ⊗ₜ c)) = e (c ⊗ₜ p')
    rw [Algebra.TensorProduct.comm_tmul, AlgEquiv.restrictScalars_apply]
  let alg : Algebra P' C' := (θ.toAlgHom.toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom : P' →+* P' ⊗[P] C)).toAlgebra
  have hψ : ∀ p' : P', algebraMap P' C' p' = θ (p' ⊗ₜ (1 : C)) := fun _ => rfl
  have hPP'C' : ∀ p : P, algebraMap P' C' (algebraMap P P' p) = algebraMap P C' p := by
    intro p
    rw [hψ, hθ, Algebra.algebraMap_eq_smul_one, tmul_smul, ← Algebra.TensorProduct.one_def,
      ← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply P C (C ⊗[P] P') p,
        AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
  have hT : IsScalarTower P P' C' := IsScalarTower.of_algebraMap_eq fun p => (hPP'C' p).symm
  let θ' : P' ⊗[P] C ≃ₐ[P'] C' := AlgEquiv.ofRingEquiv (f := θ.toRingEquiv) fun p' => by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hψ]; rfl
  have : Algebra.FormallyEtale P' C' := Algebra.FormallyEtale.of_equiv θ'
  exact ⟨alg, hT, inferInstance, fun p' => by rw [hψ, hθ]⟩

theorem smul_D_eq {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (r : R) (t : A) :
    algebraMap R A r • D R A t = D R A (algebraMap R A r * t) := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]

end KaehlerBasis

universe v

namespace KaehlerBasis

theorem exists_basis_of_formallyEtale
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra
      S T]
    [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    {ι : Type v} (s : ι → S) (bS : Module.Basis ι S Ω[S⁄R]) (hbS : ∀ k, bS k = D R S (s k)) :
    ∃ bT : Module.Basis ι T Ω[T⁄R], ∀ k, bT k = D R T (algebraMap S T (s k)) := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T
  refine ⟨(Algebra.TensorProduct.basis T bS).map e, fun k => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hbS,
    ← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R S T (s k),
    LinearEquiv.apply_symm_apply]

theorem exists_basis_of_algEquiv
    {R A Q : Type u} [CommRing R] [CommRing A] [CommRing Q] [Algebra R A] [Algebra R Q]
    (e : A ≃ₐ[R] Q) {ι : Type v} (q : ι → Q) (b : Module.Basis ι Q Ω[Q⁄R]) (hb : ∀ k, b k = D R
      Q (q k)) :
    ∃ b' : Module.Basis ι A Ω[A⁄R], ∀ k, b' k = D R A (e.symm (q k)) := by
  let : Algebra Q A := e.symm.toRingHom.toAlgebra
  have : IsScalarTower R Q A := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R A r = e.symm (algebraMap R Q r)
    rw [AlgEquiv.commutes]
  let e' : Q ≃ₐ[Q] A := AlgEquiv.ofRingEquiv (f := e.symm.toRingEquiv) fun c => rfl
  have : Algebra.FormallyEtale Q Q :=
    Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  have : Algebra.FormallyEtale Q A := Algebra.FormallyEtale.of_equiv e'
  exact exists_basis_of_formallyEtale (S := Q) (T := A) q b hb

end KaehlerBasis

namespace KaehlerBasis

open TensorProduct

theorem exists_basis_assemble
    {R P P' C C' Q : Type u} [CommRing R] [CommRing P] [CommRing P'] [CommRing C] [CommRing C']
      [CommRing Q]
    [Algebra R P] [Algebra R C] [Algebra P C] [IsScalarTower R P C]
    [Algebra P P'] [Algebra R P'] [IsScalarTower R P P']
    [Algebra C C'] [Algebra P C'] [Algebra R C'] [IsScalarTower P C C'] [IsScalarTower R C C']
    [Algebra R Q] [Algebra.FormallyEtale P C]
    (e₂ : C ⊗[P] P' ≃ₐ[C] C') (e₃ : P' ≃ₐ[R] Q)
    {ι : Type v} (q : ι → Q) (bQ : Module.Basis ι Q Ω[Q⁄R]) (hbQ : ∀ k, bQ k = D R Q (q k)) :
    ∃ bC' : Module.Basis ι C' Ω[C'⁄R], ∀ k, bC' k = D R C' (e₂ ((1 : C) ⊗ₜ e₃.symm (q k))) := by
  obtain ⟨algP'C', hT1, hEt, hψ⟩ := exists_algebra_formallyEtale e₂
  have h1P : ∀ p : P, ((1 : C) ⊗ₜ[P] algebraMap P P' p : C ⊗[P] P') = algebraMap P (C ⊗[P] P') p
    := by
    intro p
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,
      tmul_smul, smul_tmul']
  have : IsScalarTower R P' C' := IsScalarTower.of_algebraMap_eq fun s => by
    symm
    rw [hψ, IsScalarTower.algebraMap_apply R P P' s, h1P, IsScalarTower.algebraMap_apply P C (C
      ⊗[P] P'),
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply R P C s, ←
        IsScalarTower.algebraMap_apply R C C' s]
  obtain ⟨bP', hbP'⟩ := exists_basis_of_algEquiv e₃ q bQ hbQ
  obtain ⟨bC', hbC'⟩ := exists_basis_of_formallyEtale (R := R) (S := P') (T := C') (fun k =>
    e₃.symm (q k)) bP' hbP'
  exact ⟨bC', fun k => by rw [hbC', hψ]⟩

end KaehlerBasis

end Kaehler
end DilatationBaseChange
end SchemeTheory
end
section
open SchemeTheory
open SchemeTheory.DilatationBaseChange
open SchemeTheory.DilatationBaseChange.Kaehler
open TensorProduct KaehlerDifferential

universe u

universe v

theorem AffineDilatation.exists_basis_kaehlerDifferential_of_smooth_of_basis
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {C : Type u} [CommRing C] [Algebra R C] [Algebra.Smooth R C]
    {r n : ℕ} (y : Fin r → C) (z : Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hby : ∀ i, b (Sum.inl i) = D R C (y i)) (hbz : ∀ j, b (Sum.inr j) = D R C (z j)) :
    ∃ b' : Module.Basis (Fin r ⊕ Fin n)
        (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
          (algebraMap R C π))
        Ω[AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
          (algebraMap R C π)⁄R],
      (∀ i, b' (Sum.inl i) =
        D R (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
          (algebraMap R C π))
          (algebraMap C _ (y i))) ∧
      (∀ j, (algebraMap R
          (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
            (algebraMap R C π)) π) •
          b' (Sum.inr j) =
        D R (AffineDilatation.Ring (Ideal.span (insert (algebraMap R C π) (Set.range z)))
          (algebraMap R C π))
          (algebraMap C _ (z j))) := by
  classical
  let π' : C := algebraMap R C π
  let J : Ideal C := Ideal.span (insert (algebraMap R C π) (Set.range z))
  let C' := AffineDilatation.Ring J (algebraMap R C π)
  let ι := Fin r ⊕ Fin n
  let P := MvPolynomial ι R
  let x : ι → C := Sum.elim y z
  have hbx : ∀ k, b k = D R C (x k) := by
    rintro (i | j)
    · exact hby i
    · exact hbz j
  let algPC : Algebra P C := (MvPolynomial.aeval x : P →ₐ[R] C).toRingHom.toAlgebra
  have hφ : ∀ p : P, algebraMap P C p = MvPolynomial.aeval x p := fun _ => rfl
  have : IsScalarTower R P C := IsScalarTower.of_algebraMap_eq fun s => by
    rw [hφ, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have hx : ∀ k, algebraMap P C (MvPolynomial.X k) = x k := fun k => by rw [hφ,
    MvPolynomial.aeval_X]
  have : Algebra.Etale P C := Algebra.Etale.of_basis_eq_D x b hbx hx
  have : Module.Flat P C := inferInstance
  let IP : Ideal P := Ideal.span (insert (MvPolynomial.C π) (Set.range fun j : Fin n =>
    (MvPolynomial.X (Sum.inr j) : P)))
  have hCπ : (MvPolynomial.C π : P) ∈ IP := Ideal.subset_span (Set.mem_insert _ _)
  let P' := AffineDilatation.Ring IP (MvPolynomial.C π : P)
  have hπimg : algebraMap P C (MvPolynomial.C π) = algebraMap R C π := by rw [hφ,
    MvPolynomial.aeval_C]
  have hcompz : (algebraMap P C) ∘ (fun j : Fin n => (MvPolynomial.X (Sum.inr j) : P)) = z := by
    funext j
    change algebraMap P C (MvPolynomial.X (Sum.inr j)) = z j
    rw [hx]; rfl
  have hIPJ : IP.map (algebraMap P C) = J := by
    change IP.map (algebraMap P C) = Ideal.span (insert (algebraMap R C π) (Set.range z))
    rw [Ideal.map_span, Set.image_insert_eq, hπimg, ← Set.range_comp, hcompz]
  obtain ⟨e₂, he₂⟩ := AffineDilatation.nonempty_algEquiv_tensorProduct_of_flat_of_map_eq IP
    (MvPolynomial.C π) hCπ
    (C := C) J (algebraMap R C π) hIPJ hπimg
  have hπreg : IsSMulRegular R π := by
    intro s t hst
    have hne : π ≠ 0 := by
      intro h0
      apply IsDiscreteValuationRing.not_isField R
      rw [IsLocalRing.isField_iff_maximalIdeal_eq, hπ, h0, Ideal.span_singleton_eq_bot]
    exact mul_left_cancel₀ hne hst
  obtain ⟨e₃, he₃Y, he₃T, he₃Z⟩ := AffineDilatation.nonempty_algEquiv_mvPolynomial_sum π hπreg
    (Fin r) (Fin n)
  obtain ⟨bC', hbC'⟩ := KaehlerBasis.exists_basis_assemble (R := R) (P := P) (P' := P') (C := C)
    (C' := C') e₂ e₃
    (fun k : ι => (MvPolynomial.X k : MvPolynomial ι R)) (KaehlerDifferential.mvPolynomialBasis
      R ι)
    (fun k => KaehlerDifferential.mvPolynomialBasis_apply R ι k)
  have h1P : ∀ p : P, ((1 : C) ⊗ₜ[P] algebraMap P P' p : C ⊗[P] P') = algebraMap P (C ⊗[P] P') p
    := by
    intro p
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,
      tmul_smul, smul_tmul']
  refine ⟨bC', fun i => ?_, fun j => ?_⟩
  · rw [hbC']
    have h1 : e₃.symm (MvPolynomial.X (Sum.inl i)) = algebraMap P P' (MvPolynomial.X (Sum.inl
      i)) := by
      rw [AlgEquiv.symm_apply_eq]; exact (he₃Y i).symm
    rw [h1, h1P, IsScalarTower.algebraMap_apply P C (C ⊗[P] P'), AlgEquiv.commutes, hx]
    rfl
  · rw [hbC']
    have h1 : e₃.symm (MvPolynomial.X (Sum.inr j)) =
        AffineDilatation.divElem IP (MvPolynomial.C π) (MvPolynomial.X (Sum.inr j))
          (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)) := by
      rw [AlgEquiv.symm_apply_eq]; exact (he₃T j).symm
    have h2 := he₂ (MvPolynomial.X (Sum.inr j)) (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j,
      rfl⟩))
    rw [h1, h2, KaehlerBasis.smul_D_eq, IsScalarTower.algebraMap_apply R C C' π,
      AffineDilatation.algebraMap_mul_divElem, hx]
    rfl
end

end Src_DotTwoNeronPort302

section Src_DotTwoTamePort079

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

noncomputable def polynomialCoeffAbsMax
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (f : K[X]) : ℝ :=
  let T : Finset ℝ :=
    (Finset.range (f.natDegree + 1)).image fun i => v (f.coeff i)
  T.max' (by
    refine ⟨v (f.coeff 0), ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩)

theorem irreduciblePolynomial_reduction_coeff_eq_zero_of_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {i : ℕ} (hi : v (F.coeff i : K) < 1) :
    (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))).coeff i =
      0 := by
  rw [Polynomial.coeff_map]
  exact
    (absoluteValueUnitBallSubringAsValuationSubring_residue_eq_zero_iff_abs_lt_one
      v hnonarch (F.coeff i)).2 hi

theorem irreduciblePolynomial_reduction_coeff_ne_zero_of_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {i : ℕ} (hi : v (F.coeff i : K) = 1) :
    (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))).coeff i ≠
      0 := by
  rw [Polynomial.coeff_map]
  exact
    (absoluteValueUnitBallSubringAsValuationSubring_residue_ne_zero_iff_abs_eq_one
      v hnonarch (F.coeff i)).2 hi

theorem irreduciblePolynomial_reduction_X_pow_dvd_of_initial_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ} (hinit : ∀ i : ℕ, i < r → v (F.coeff i : K) < 1) :
    Polynomial.X ^ r ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  exact irreduciblePolynomial_reduction_coeff_eq_zero_of_abs_lt_one
    v hnonarch F (hinit i hi)

theorem irreduciblePolynomial_reduction_exact_X_pow_of_first_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ} (hinit : ∀ i : ℕ, i < r → v (F.coeff i : K) < 1)
    (hr : v (F.coeff r : K) = 1) :
    Polynomial.X ^ r ∣
        F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch)) ∧
      ¬ Polynomial.X ^ (r + 1) ∣
        F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch)) := by
  constructor
  · exact irreduciblePolynomial_reduction_X_pow_dvd_of_initial_abs_lt_one
      v hnonarch F hinit
  · intro hdiv
    have hcoeff_zero :
        (F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch))).coeff r =
          0 := by
      rw [Polynomial.X_pow_dvd_iff] at hdiv
      exact hdiv r (Nat.lt_succ_self r)
    exact (irreduciblePolynomial_reduction_coeff_ne_zero_of_abs_eq_one
      v hnonarch F hr) hcoeff_zero

theorem irreduciblePolynomial_exists_first_abs_eq_one_coeff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r : ℕ,
      v (F.coeff r : K) = 1 ∧
        ∀ i : ℕ, i < r → v (F.coeff i : K) < 1 := by
  classical
  let P : ℕ → Prop := fun i => v (F.coeff i : K) = 1
  have hex : ∃ i : ℕ, P i := ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro i hi
  have hne : v (F.coeff i : K) ≠ 1 :=
    Nat.find_min hex hi
  have hle : v (F.coeff i : K) ≤ 1 :=
    (mem_absoluteValueValuationSubring_iff
      v hnonarch (F.coeff i : K)).1 (F.coeff i).property
  exact lt_of_le_of_ne hle hne

theorem irreduciblePolynomial_exists_exact_X_pow_reduction_of_abs_eq_one_coeff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r : ℕ,
      v (F.coeff r : K) = 1 ∧
        Polynomial.X ^ r ∣
            F.map (IsLocalRing.residue
              (absoluteValueValuationSubring v hnonarch)) ∧
          ¬ Polynomial.X ^ (r + 1) ∣
            F.map (IsLocalRing.residue
              (absoluteValueValuationSubring v hnonarch)) := by
  rcases irreduciblePolynomial_exists_first_abs_eq_one_coeff v hnonarch F hn with
    ⟨r, hr, hinit⟩
  exact ⟨r, hr,
    irreduciblePolynomial_reduction_exact_X_pow_of_first_abs_eq_one
      v hnonarch F hinit hr⟩

theorem irreduciblePolynomial_first_abs_eq_one_index_pos_of_const_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ} (hconst : v (F.coeff 0 : K) < 1)
    (hr : v (F.coeff r : K) = 1) :
    0 < r := by
  refine Nat.pos_of_ne_zero ?_
  intro hr0
  have hcoeff0 : v (F.coeff 0 : K) = 1 := by
    simpa [hr0] using hr
  have hlt : (1 : ℝ) < 1 := by
    simp [hcoeff0] at hconst ⊢
  exact (lt_irrefl (1 : ℝ)) hlt

theorem irreduciblePolynomial_coeff_ne_zero_of_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {i : ℕ} (hi : v (F.coeff i : K) = 1) :
    F.coeff i ≠ 0 := by
  intro hzero
  rw [hzero, ZeroMemClass.coe_zero, map_zero] at hi
  exact zero_ne_one hi

theorem irreduciblePolynomial_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ} (hlead : v (F.leadingCoeff : K) < 1)
    (hr : v (F.coeff r : K) = 1) :
    r < F.natDegree := by
  have hle : r ≤ F.natDegree :=
    Polynomial.le_natDegree_of_ne_zero
      (irreduciblePolynomial_coeff_ne_zero_of_abs_eq_one v hnonarch F hr)
  have hne : r ≠ F.natDegree := by
    intro hrdeg
    have hlead_eq : v (F.leadingCoeff : K) = 1 := by
      simpa [Polynomial.leadingCoeff, hrdeg.symm] using hr
    have hlt : (1 : ℝ) < 1 := by
      simp [hlead_eq] at hlead ⊢
    exact (lt_irrefl (1 : ℝ)) hlt
  exact lt_of_le_of_ne hle hne

theorem irreduciblePolynomial_abs_eq_one_index_le_natDegree
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {i : ℕ} (hi : v (F.coeff i : K) = 1) :
    i ≤ F.natDegree := by
  exact Polynomial.le_natDegree_of_ne_zero
    (irreduciblePolynomial_coeff_ne_zero_of_abs_eq_one v hnonarch F hi)

theorem irreduciblePolynomial_exists_last_abs_eq_one_coeff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ s : ℕ,
      v (F.coeff s : K) = 1 ∧
        ∀ i : ℕ, v (F.coeff i : K) = 1 → i ≤ s := by
  classical
  let S : Finset ℕ :=
    (Finset.range (F.natDegree + 1)).filter
      (fun i => v (F.coeff i : K) = 1)
  have hnle : n ≤ F.natDegree :=
    irreduciblePolynomial_abs_eq_one_index_le_natDegree v hnonarch F hn
  have hnmem : n ∈ S := by
    simp [S, Finset.mem_range, Nat.lt_succ_of_le hnle, hn]
  have hS : S.Nonempty := ⟨n, hnmem⟩
  refine ⟨S.max' hS, ?_, ?_⟩
  · have hmaxmem : S.max' hS ∈ S := S.max'_mem hS
    have hmaxfilter :
        S.max' hS ∈ (Finset.range (F.natDegree + 1)).filter
          (fun i => v (F.coeff i : K) = 1) := by
      simpa [S] using hmaxmem
    exact (Finset.mem_filter.1 hmaxfilter).2
  · intro i hi
    have hile : i ≤ F.natDegree :=
      irreduciblePolynomial_abs_eq_one_index_le_natDegree v hnonarch F hi
    have himem : i ∈ S := by
      simp [S, Finset.mem_range, Nat.lt_succ_of_le hile, hi]
    exact S.le_max' i himem

theorem irreduciblePolynomial_last_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {s : ℕ} (hlead : v (F.leadingCoeff : K) < 1)
    (hs : v (F.coeff s : K) = 1) :
    s < F.natDegree :=
  irreduciblePolynomial_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
    v hnonarch F hlead hs

theorem irreduciblePolynomial_reduction_natDegree_eq_last_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {s : ℕ} (hs : v (F.coeff s : K) = 1)
    (hlast : ∀ i : ℕ, v (F.coeff i : K) = 1 → i ≤ s) :
    (F.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch))).natDegree =
      s := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hle : v (F.coeff N : K) ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        v hnonarch (F.coeff N : K)).1 (F.coeff N).property
    have hne : v (F.coeff N : K) ≠ 1 := by
      intro hNvalue
      exact (not_lt_of_ge (hlast N hNvalue)) hN
    exact irreduciblePolynomial_reduction_coeff_eq_zero_of_abs_lt_one
      v hnonarch F (lt_of_le_of_ne hle hne)
  · exact irreduciblePolynomial_reduction_coeff_ne_zero_of_abs_eq_one
      v hnonarch F hs

theorem irreduciblePolynomial_reduction_eq_X_pow_mul_divByMonic_of_X_pow_dvd
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hdiv : Polynomial.X ^ r ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))) :
    F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) =
      Polynomial.X ^ r *
        (F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch)) /ₘ
            Polynomial.X ^ r) := by
  let P :=
    F.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch))
  have hmonic : (Polynomial.X ^ r :
      (IsLocalRing.ResidueField
        (absoluteValueValuationSubring v hnonarch))[X]).Monic :=
    Polynomial.monic_X_pow r
  have hmod : P %ₘ Polynomial.X ^ r = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).2 hdiv
  have hdecomp := Polynomial.modByMonic_add_div P (Polynomial.X ^ r)
  rw [hmod, zero_add] at hdecomp
  simpa [P] using hdecomp.symm

theorem irreduciblePolynomial_reduction_divByMonic_X_pow_coeff_zero_ne_zero
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hdiv : Polynomial.X ^ r ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)))
    (hnotdiv : ¬ Polynomial.X ^ (r + 1) ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))) :
    ((F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r).coeff 0) ≠ 0 := by
  let P :=
    F.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch))
  let Q := P /ₘ Polynomial.X ^ r
  have hfac : P = Polynomial.X ^ r * Q := by
    simpa [P, Q] using
      irreduciblePolynomial_reduction_eq_X_pow_mul_divByMonic_of_X_pow_dvd
        v hnonarch F hdiv
  intro hQ0
  have hXdvdQ : Polynomial.X ∣ Q := by
    rw [Polynomial.X_dvd_iff]
    exact hQ0
  rcases hXdvdQ with ⟨T, hT⟩
  apply hnotdiv
  refine ⟨T, ?_⟩
  calc
    P = Polynomial.X ^ r * Q := hfac
    _ = Polynomial.X ^ r * (Polynomial.X * T) := by rw [hT]
    _ = Polynomial.X ^ (r + 1) * T := by
      rw [pow_succ, mul_assoc]

theorem irreduciblePolynomial_reduction_X_pow_isCoprime_divByMonic_of_coeff_zero_ne_zero
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hQ0 :
      ((F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r).coeff 0) ≠ 0) :
    IsCoprime (Polynomial.X ^ r)
      (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r) := by
  let P :=
    F.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch))
  let Q := P /ₘ Polynomial.X ^ r
  have hnotX :
      ¬ (Polynomial.X :
          (IsLocalRing.ResidueField
            (absoluteValueValuationSubring v hnonarch))[X]) ∣
        Q := by
    intro hX
    exact hQ0 (by
      simpa [P, Q] using (Polynomial.X_dvd_iff.mp hX))
  have hcopX :
      IsCoprime
        (Polynomial.X :
          (IsLocalRing.ResidueField
            (absoluteValueValuationSubring v hnonarch))[X])
        Q := by
    exact
      (Polynomial.prime_X
        (R := IsLocalRing.ResidueField
          (absoluteValueValuationSubring v hnonarch))).coprime_iff_not_dvd.2
        hnotX
  simpa [P, Q] using (hcopX.pow_left (m := r))

theorem irreduciblePolynomial_reduction_X_pow_isCoprime_divByMonic_of_exact
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hdiv : Polynomial.X ^ r ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)))
    (hnotdiv : ¬ Polynomial.X ^ (r + 1) ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))) :
    IsCoprime (Polynomial.X ^ r)
      (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r) := by
  exact
    irreduciblePolynomial_reduction_X_pow_isCoprime_divByMonic_of_coeff_zero_ne_zero
      v hnonarch F
      (irreduciblePolynomial_reduction_divByMonic_X_pow_coeff_zero_ne_zero
        v hnonarch F hdiv hnotdiv)

theorem irreduciblePolynomial_reduction_divByMonic_X_pow_natDegree
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r s : ℕ}
    (hnatDegree :
      (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))).natDegree =
        s) :
    (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r).natDegree =
      s - r := by
  rw [Polynomial.natDegree_divByMonic]
  · rw [hnatDegree, Polynomial.natDegree_X_pow]
  · exact Polynomial.monic_X_pow r

theorem irreduciblePolynomial_exists_nontrivial_exact_X_pow_reduction
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    (hconst : v (F.coeff 0 : K) < 1)
    (hlead : v (F.leadingCoeff : K) < 1)
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r : ℕ,
      0 < r ∧ r < F.natDegree ∧
        v (F.coeff r : K) = 1 ∧
          Polynomial.X ^ r ∣
              F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) ∧
            ¬ Polynomial.X ^ (r + 1) ∣
              F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) := by
  rcases irreduciblePolynomial_exists_exact_X_pow_reduction_of_abs_eq_one_coeff
      v hnonarch F hn with
    ⟨r, hr, hdiv, hnotdiv⟩
  exact ⟨r,
    irreduciblePolynomial_first_abs_eq_one_index_pos_of_const_abs_lt_one
      v hnonarch F hconst hr,
    irreduciblePolynomial_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
      v hnonarch F hlead hr,
    hr, hdiv, hnotdiv⟩

theorem irreduciblePolynomial_exists_hensel_reduction_factor_input
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    (hconst : v (F.coeff 0 : K) < 1)
    (hlead : v (F.leadingCoeff : K) < 1)
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r : ℕ,
      0 < r ∧ r < F.natDegree ∧
        F.map (IsLocalRing.residue
            (absoluteValueValuationSubring v hnonarch)) =
          Polynomial.X ^ r *
            (F.map (IsLocalRing.residue
              (absoluteValueValuationSubring v hnonarch)) /ₘ
                Polynomial.X ^ r) ∧
          (Polynomial.X ^ r :
            (IsLocalRing.ResidueField
              (absoluteValueValuationSubring v hnonarch))[X]).natDegree =
            r ∧
            IsCoprime (Polynomial.X ^ r)
              (F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) /ₘ
                  Polynomial.X ^ r) ∧
              ((F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) /ₘ
                  Polynomial.X ^ r).coeff 0) ≠ 0 := by
  rcases irreduciblePolynomial_exists_nontrivial_exact_X_pow_reduction
      v hnonarch F hconst hlead hn with
    ⟨r, hrpos, hrlt, _hr, hdiv, hnotdiv⟩
  refine ⟨r, hrpos, hrlt, ?_, ?_, ?_, ?_⟩
  · exact irreduciblePolynomial_reduction_eq_X_pow_mul_divByMonic_of_X_pow_dvd
      v hnonarch F hdiv
  · exact Polynomial.natDegree_X_pow r
  · exact irreduciblePolynomial_reduction_X_pow_isCoprime_divByMonic_of_exact
      v hnonarch F hdiv hnotdiv
  · exact irreduciblePolynomial_reduction_divByMonic_X_pow_coeff_zero_ne_zero
      v hnonarch F hdiv hnotdiv

theorem irreduciblePolynomial_exists_hensel_reduction_factor_input_of_field_coeffs
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (f : K[X])
    (hfcoeff : ∀ i : ℕ, v (f.coeff i) ≤ 1)
    (hconst : v (f.coeff 0) < 1)
    (hlead : v f.leadingCoeff < 1)
    {n : ℕ} (hn : v (f.coeff n) = 1) :
    ∃ F : (absoluteValueValuationSubring v hnonarch)[X],
      ∃ r : ℕ,
        F.map (algebraMap
            (absoluteValueValuationSubring v hnonarch) K) =
          f ∧
        F.natDegree = f.natDegree ∧
          0 < r ∧ r < F.natDegree ∧
            F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) =
              Polynomial.X ^ r *
                (F.map (IsLocalRing.residue
                  (absoluteValueValuationSubring v hnonarch)) /ₘ
                    Polynomial.X ^ r) ∧
              (Polynomial.X ^ r :
                (IsLocalRing.ResidueField
                  (absoluteValueValuationSubring v hnonarch))[X]).natDegree =
                r ∧
                IsCoprime (Polynomial.X ^ r)
                  (F.map (IsLocalRing.residue
                    (absoluteValueValuationSubring v hnonarch)) /ₘ
                      Polynomial.X ^ r) ∧
                  ((F.map (IsLocalRing.residue
                    (absoluteValueValuationSubring v hnonarch)) /ₘ
                      Polynomial.X ^ r).coeff 0) ≠ 0 := by
  rcases
      exists_polynomial_over_absoluteValueUnitBallSubringAsValuationSubring_of_coeff_abs_le_one
        v hnonarch f hfcoeff with
    ⟨F, hmap, hdegree, hcoeff_abs⟩
  have hconstF : v (F.coeff 0 : K) < 1 := by
    simpa [hcoeff_abs 0] using hconst
  have hleadF : v (F.leadingCoeff : K) < 1 := by
    have hlead_abs :
        v (F.leadingCoeff : K) = v f.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, ← hdegree]
      exact hcoeff_abs F.natDegree
    simpa [hlead_abs] using hlead
  have hnF : v (F.coeff n : K) = 1 := by
    simpa [hcoeff_abs n] using hn
  rcases irreduciblePolynomial_exists_hensel_reduction_factor_input
      v hnonarch F hconstF hleadF hnF with
    ⟨r, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩
  exact
    ⟨F, r, hmap, hdegree, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩

theorem irreduciblePolynomial_exists_coeff_abs_max_of_ne_zero
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f : K[X]} (hf : f ≠ 0) :
    ∃ m : ℝ, ∃ n : ℕ,
      0 < m ∧ n ≤ f.natDegree ∧ v (f.coeff n) = m ∧
        ∀ i : ℕ, v (f.coeff i) ≤ m := by
  classical
  let S : Finset ℕ := Finset.range (f.natDegree + 1)
  let T : Finset ℝ := S.image fun i => v (f.coeff i)
  have hdegmem : f.natDegree ∈ S := by
    simp [S]
  have hT : T.Nonempty := by
    exact ⟨v (f.coeff f.natDegree),
      Finset.mem_image.mpr ⟨f.natDegree, hdegmem, rfl⟩⟩
  let m : ℝ := T.max' hT
  have hlead_ne : f.leadingCoeff ≠ 0 :=
    (Polynomial.leadingCoeff_ne_zero).2 hf
  have hlead_pos : 0 < v f.leadingCoeff := by
    have hv_ne : v f.leadingCoeff ≠ 0 := by
      intro hzero
      exact hlead_ne ((v.eq_zero).1 hzero)
    exact lt_of_le_of_ne (v.nonneg f.leadingCoeff) hv_ne.symm
  have hlead_le_m : v f.leadingCoeff ≤ m := by
    have hmem : v (f.coeff f.natDegree) ∈ T :=
      Finset.mem_image.mpr ⟨f.natDegree, hdegmem, rfl⟩
    change v (f.coeff f.natDegree) ≤ m
    exact T.le_max' _ hmem
  have hmpos : 0 < m := hlead_pos.trans_le hlead_le_m
  have hmaxmem : m ∈ T := T.max'_mem hT
  rcases Finset.mem_image.mp hmaxmem with ⟨n, hnS, hnmax⟩
  have hnle : n ≤ f.natDegree := by
    exact Nat.lt_succ_iff.mp (by simpa [S] using hnS)
  refine ⟨m, n, hmpos, hnle, hnmax, ?_⟩
  intro i
  by_cases hi : i ≤ f.natDegree
  · have hiS : i ∈ S := by
      simp [S, Nat.lt_succ_of_le hi]
    have himem : v (f.coeff i) ∈ T :=
      Finset.mem_image.mpr ⟨i, hiS, rfl⟩
    exact T.le_max' _ himem
  · have hlt : f.natDegree < i := Nat.lt_of_not_ge hi
    have hzero : f.coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [hzero, map_zero]
    exact hmpos.le

theorem irreduciblePolynomial_scale_by_max_coeff_abs_data
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m) :
    let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
    g.natDegree = f.natDegree ∧
      (∀ i : ℕ, v (g.coeff i) = m⁻¹ * v (f.coeff i)) ∧
        (∀ i : ℕ, v (g.coeff i) ≤ 1) ∧
          v (g.coeff n) = 1 := by
  intro g
  have hmne : m ≠ 0 := ne_of_gt hmpos
  have hn_ne : f.coeff n ≠ 0 := by
    intro hzero
    have h0m : (0 : ℝ) = m := by
      simpa [hzero] using hnmax
    exact hmne h0m.symm
  have hdegree : g.natDegree = f.natDegree := by
    dsimp [g]
    exact Polynomial.natDegree_C_mul (p := f) (a0 := inv_ne_zero hn_ne)
  have hcoeff_abs : ∀ i : ℕ, v (g.coeff i) = m⁻¹ * v (f.coeff i) := by
    intro i
    dsimp [g]
    calc
      v ((Polynomial.C (f.coeff n)⁻¹ * f).coeff i) =
          v ((f.coeff n)⁻¹ * f.coeff i) := by
            rw [Polynomial.coeff_C_mul]
      _ = v ((f.coeff n)⁻¹) * v (f.coeff i) := by
            rw [v.map_mul]
      _ = m⁻¹ * v (f.coeff i) := by
            rw [map_inv₀, hnmax]
  have hcoeff_le : ∀ i : ℕ, v (g.coeff i) ≤ 1 := by
    intro i
    rw [hcoeff_abs i]
    calc
      m⁻¹ * v (f.coeff i) ≤ m⁻¹ * m :=
        mul_le_mul_of_nonneg_left (hbound i) (inv_nonneg.mpr hmpos.le)
      _ = 1 := inv_mul_cancel₀ hmne
  have hn_one : v (g.coeff n) = 1 := by
    rw [hcoeff_abs n, hnmax, inv_mul_cancel₀ hmne]
  exact ⟨hdegree, hcoeff_abs, hcoeff_le, hn_one⟩

theorem irreduciblePolynomial_exists_normalized_scale_of_ne_zero
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f : K[X]} (hf : f ≠ 0) :
    ∃ m : ℝ, ∃ n : ℕ, ∃ g : K[X],
      0 < m ∧ n ≤ f.natDegree ∧
        v (f.coeff n) = m ∧
          (∀ i : ℕ, v (f.coeff i) ≤ m) ∧
            g = Polynomial.C (f.coeff n)⁻¹ * f ∧
              g.natDegree = f.natDegree ∧
                (∀ i : ℕ, v (g.coeff i) = m⁻¹ * v (f.coeff i)) ∧
                  (∀ i : ℕ, v (g.coeff i) ≤ 1) ∧
                    v (g.coeff n) = 1 := by
  rcases irreduciblePolynomial_exists_coeff_abs_max_of_ne_zero
      v hf with
    ⟨m, n, hmpos, hnle, hnmax, hbound⟩
  let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
  rcases irreduciblePolynomial_scale_by_max_coeff_abs_data
      v hmpos hnmax hbound with
    ⟨hdegree, hcoeff_abs, hcoeff_le, hn_one⟩
  exact
    ⟨m, n, g, hmpos, hnle, hnmax, hbound, rfl, hdegree,
      hcoeff_abs, hcoeff_le, hn_one⟩

theorem irreduciblePolynomial_normalized_scale_endpoint_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f g : K[X]} {m : ℝ}
    (hmpos : 0 < m)
    (hdegree : g.natDegree = f.natDegree)
    (hcoeff_abs : ∀ i : ℕ, v (g.coeff i) = m⁻¹ * v (f.coeff i))
    (hconst : v (f.coeff 0) < m)
    (hlead : v f.leadingCoeff < m) :
    v (g.coeff 0) < 1 ∧ v g.leadingCoeff < 1 := by
  have hmne : m ≠ 0 := ne_of_gt hmpos
  constructor
  · rw [hcoeff_abs 0]
    calc
      m⁻¹ * v (f.coeff 0) < m⁻¹ * m :=
        mul_lt_mul_of_pos_left hconst (inv_pos.mpr hmpos)
      _ = 1 := inv_mul_cancel₀ hmne
  · have hlead_abs :
        v g.leadingCoeff = m⁻¹ * v f.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, ← hdegree]
      exact hcoeff_abs g.natDegree
    rw [hlead_abs]
    calc
      m⁻¹ * v f.leadingCoeff < m⁻¹ * m :=
        mul_lt_mul_of_pos_left hlead (inv_pos.mpr hmpos)
      _ = 1 := inv_mul_cancel₀ hmne

theorem irreduciblePolynomial_normalized_scale_hensel_reduction_factor_input
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m)
    (hconst : v (f.coeff 0) < m)
    (hlead : v f.leadingCoeff < m) :
    let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
    ∃ F : (absoluteValueValuationSubring v hnonarch)[X],
      ∃ r : ℕ,
        F.map (algebraMap
            (absoluteValueValuationSubring v hnonarch) K) =
          g ∧
        F.natDegree = g.natDegree ∧
          0 < r ∧ r < F.natDegree ∧
            F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) =
              Polynomial.X ^ r *
                (F.map (IsLocalRing.residue
                  (absoluteValueValuationSubring v hnonarch)) /ₘ
                    Polynomial.X ^ r) ∧
              (Polynomial.X ^ r :
                (IsLocalRing.ResidueField
                  (absoluteValueValuationSubring v hnonarch))[X]).natDegree =
                r ∧
                IsCoprime (Polynomial.X ^ r)
                  (F.map (IsLocalRing.residue
                    (absoluteValueValuationSubring v hnonarch)) /ₘ
                      Polynomial.X ^ r) ∧
                  ((F.map (IsLocalRing.residue
                    (absoluteValueValuationSubring v hnonarch)) /ₘ
                      Polynomial.X ^ r).coeff 0) ≠ 0 := by
  intro g
  rcases irreduciblePolynomial_scale_by_max_coeff_abs_data
      v hmpos hnmax hbound with
    ⟨hdegree, hcoeff_abs, hcoeff_le, hn_one⟩
  rcases irreduciblePolynomial_normalized_scale_endpoint_abs_lt_one
      v hmpos hdegree hcoeff_abs hconst hlead with
    ⟨hconstg, hleadg⟩
  exact
    irreduciblePolynomial_exists_hensel_reduction_factor_input_of_field_coeffs
      v hnonarch g hcoeff_le hconstg hleadg hn_one

theorem irreduciblePolynomial_exists_first_last_abs_eq_one_coeff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    (hconst : v (F.coeff 0 : K) < 1)
    (hlead : v (F.leadingCoeff : K) < 1)
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r s : ℕ,
      0 < r ∧ r ≤ s ∧ s < F.natDegree ∧
        v (F.coeff r : K) = 1 ∧
          v (F.coeff s : K) = 1 ∧
            (∀ i : ℕ, i < r → v (F.coeff i : K) < 1) ∧
              (∀ i : ℕ, v (F.coeff i : K) = 1 → i ≤ s) ∧
                Polynomial.X ^ r ∣
                    F.map (IsLocalRing.residue
                      (absoluteValueValuationSubring
                        v hnonarch)) ∧
                  ¬ Polynomial.X ^ (r + 1) ∣
                      F.map (IsLocalRing.residue
                        (absoluteValueValuationSubring
                          v hnonarch)) ∧
                    (F.map (IsLocalRing.residue
                      (absoluteValueValuationSubring
                        v hnonarch))).natDegree = s := by
  rcases irreduciblePolynomial_exists_first_abs_eq_one_coeff v hnonarch F hn with
    ⟨r, hr, hinit⟩
  rcases irreduciblePolynomial_exists_last_abs_eq_one_coeff v hnonarch F hn with
    ⟨s, hs, hlast⟩
  rcases irreduciblePolynomial_reduction_exact_X_pow_of_first_abs_eq_one
      v hnonarch F hinit hr with
    ⟨hdiv, hnotdiv⟩
  exact ⟨r, s,
    irreduciblePolynomial_first_abs_eq_one_index_pos_of_const_abs_lt_one
      v hnonarch F hconst hr,
    hlast r hr,
    irreduciblePolynomial_last_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
      v hnonarch F hlead hs,
    hr, hs, hinit, hlast, hdiv, hnotdiv,
    irreduciblePolynomial_reduction_natDegree_eq_last_abs_eq_one
      v hnonarch F hs hlast⟩

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort079
