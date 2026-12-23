import Mathlib
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.RingHom.Bijective
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Conv
import Mathlib.Topology.Sober
import Conjectures.Erdos.MerelMaximalWeil.M005
import Conjectures.Erdos.MerelMaximalWeil.M010
import Conjectures.Erdos.MerelMaximalWeil.M011
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M014
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M024
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M046
import Conjectures.Erdos.MerelMaximalWeil.M052
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M055

section Src_DotTwoClosedFibreIdentityOpen

open CategoryTheory AlgebraicGeometry NeronModelInfra
open CategoryTheory.Limits hiding pair
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw TopologicalSpace Topology

universe u v w

section

namespace AbelianVarieties.NOSProofs.Subgroups

open CategoryTheory AlgebraicGeometry NeronModelInfra
open CategoryTheory.Limits hiding pair
open GoodReductionJacobian TopologicalSpace

noncomputable section

namespace ClosedFibreIdentity

section Maps

theorem one_coe_eq {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of K)) :
    (L.one s).1 = s ≫ (L.one (𝟙 _)).1 := by
  have h := L.one_natural (𝟙 _) s s (Category.comp_id s)
  rw [← h, GoodReductionJacobian.schemeHomOverComp_coe]

theorem range_one_coe_subset {K : Type u} [Field K] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of K)} (L : RelativeGroupLaw K f) {T : Scheme.{u}}
    (s : T ⟶ Spec (CommRingCat.of K)) :
    Set.range (L.one s).1 ⊆ {(L.one (𝟙 _)).1 (IsLocalRing.closedPoint K)} := by
  rw [one_coe_eq L s]
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Hom.comp_apply]
  rw [show s z = IsLocalRing.closedPoint K from Subsingleton.elim _ _]
  exact Set.mem_singleton _

end Maps

section OpenSet

variable {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
  [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
  {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  [IsClosedImmersion ι]


abbrev p : pullback g ι ⟶ B := pullback.fst g ι

abbrev Lι : RelativeGroupLaw K (pullback.snd g ι) := LB.baseChange ι

abbrev eι : ↥(pullback g ι) := ((Lι LB ι).one (𝟙 (Spec (CommRingCat.of K)))).1 (IsLocalRing.closedPoint K)

def idC : Set ↥(pullback g ι) := connectedComponent (eι LB ι)

omit [IsClosedImmersion ι] in
theorem exists_idComp :
    ∃ (G₀ : Scheme.{u}) (i₀ : G₀ ⟶ pullback g ι) (L₀ : RelativeGroupLaw K (i₀ ≫ pullback.snd g ι)),
      IsOpenImmersion i₀ ∧ Set.range i₀ = idC LB ι ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
        (x y : SchemeHomOver t (i₀ ≫ pullback.snd g ι)),
        NeronModelInfra.schemeHomOverComp (L₀.mul t x y)
            (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)) =
          (Lι LB ι).mul t
            (NeronModelInfra.schemeHomOverComp x
              (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)))
            (NeronModelInfra.schemeHomOverComp y
              (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)))) := by
  obtain ⟨G₀, i₀, L₀, hopen, -, -, -, -, hrange, -, hhom, -⟩ :=
    exists_isOpenImmersion_geometricallyConnected_range_eq_connectedComponent
      K (Lι LB ι)
  exact ⟨G₀, i₀, L₀, hopen, hrange, fun t x y => hhom t x y⟩

omit [IsClosedImmersion ι] in
theorem isOpen_idC : IsOpen (idC LB ι) := by
  obtain ⟨G₀, i₀, -, hopen, hrange, -⟩ := exists_idComp LB ι
  rw [← hrange]
  exact i₀.isOpenEmbedding.isOpen_range

omit [LocallyOfFiniteType g] [QuasiCompact g] [IsClosedImmersion ι] in
theorem eι_mem_idC : eι LB ι ∈ idC LB ι := mem_connectedComponent

def W : Set B := (p ι '' (idC LB ι)ᶜ)ᶜ

theorem isOpen_W : IsOpen (W LB ι) := by
  rw [W, isOpen_compl_iff]
  exact (p ι).isClosedMap _ (isOpen_idC LB ι).isClosed_compl

omit [LocallyOfFiniteType g] [QuasiCompact g] [IsClosedImmersion ι] in
theorem mem_W_iff (b : B) : b ∈ W LB ι ↔ ∀ c : ↥(pullback g ι), p ι c = b → c ∈ idC LB ι := by
  simp only [W, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
  exact ⟨fun h c hc => by_contra fun hn => h c hn hc, fun h c hn hc => hn (h c hc)⟩

omit [LocallyOfFiniteType g] [QuasiCompact g] in
theorem preimage_W : p ι ⁻¹' W LB ι = idC LB ι := by
  ext c
  rw [Set.mem_preimage, mem_W_iff]
  constructor
  · intro h; exact h c rfl
  · intro hc c' hc'
    rw [(p ι).isClosedEmbedding.injective hc']
    exact hc

omit [LocallyOfFiniteType g] [QuasiCompact g] [IsClosedImmersion ι] in
theorem compl_range_subset_W : (Set.range (p (g := g) ι))ᶜ ⊆ W LB ι := by
  intro b hb
  rw [mem_W_iff]
  intro c hc
  exact absurd ⟨c, hc⟩ hb

def U₀ : B.Opens := ⟨W LB ι, isOpen_W LB ι⟩

abbrev U : Scheme.{u} := (U₀ LB ι : Scheme.{u})

abbrev ιU : U LB ι ⟶ B := (U₀ LB ι).ι

abbrev gU : U LB ι ⟶ Spec (CommRingCat.of R) := ιU LB ι ≫ g

theorem range_ιU : Set.range (ιU LB ι) = W LB ι := (U₀ LB ι).range_ι

end OpenSet

section Stable

variable {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
  [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
  {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  [IsClosedImmersion ι]

variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

abbrev ψ : pullback t ι ⟶ T := pullback.fst t ι

abbrev tι : pullback t ι ⟶ Spec (CommRingCat.of K) := pullback.snd t ι

omit [IsClosedImmersion ι] in
theorem ψ_t : ψ ι t ≫ t = tι ι t ≫ ι := pullback.condition

def res (x : SchemeHomOver t g) : SchemeHomOver (tι ι t) (pullback.snd g ι) :=
  RelativeGroupLaw.baseChangePointOfBase ι
    (GoodReductionJacobian.schemeHomOverComp (ψ ι t) (ψ_t ι t) x)

omit [LocallyOfFiniteType g] [QuasiCompact g] [IsClosedImmersion ι] in
theorem res_coe_p (x : SchemeHomOver t g) : (res ι t x).1 ≫ p ι = ψ ι t ≫ x.1 := by
  rw [res, RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst,
    GoodReductionJacobian.schemeHomOverComp_coe]

omit [LocallyOfFiniteType g] [QuasiCompact g] [IsClosedImmersion ι] in
theorem toBase_res (x : SchemeHomOver t g) :
    RelativeGroupLaw.baseChangePointToBase ι (res ι t x) =
      GoodReductionJacobian.schemeHomOverComp (ψ ι t) (ψ_t ι t) x :=
  RelativeGroupLaw.baseChangePointToBase_ofBase ι _

omit [LocallyOfFiniteType g] [QuasiCompact g] [IsClosedImmersion ι] in
theorem res_mul (x y : SchemeHomOver t g) :
    res ι t (LB.mul t x y) = (Lι LB ι).mul (tι ι t) (res ι t x) (res ι t y) := by
  apply (RelativeGroupLaw.baseChangePointEquiv ι (tι ι t)).injective
  change RelativeGroupLaw.baseChangePointToBase ι _ = RelativeGroupLaw.baseChangePointToBase ι _
  rw [RelativeGroupLaw.baseChangePointToBase_mul, toBase_res, toBase_res, toBase_res,
    LB.mul_natural]

omit [LocallyOfFiniteType g] [QuasiCompact g] [IsClosedImmersion ι] in
theorem res_one : res ι t (LB.one t) = (Lι LB ι).one (tι ι t) := by
  apply (RelativeGroupLaw.baseChangePointEquiv ι (tι ι t)).injective
  change RelativeGroupLaw.baseChangePointToBase ι _ = RelativeGroupLaw.baseChangePointToBase ι _
  rw [RelativeGroupLaw.baseChangePointToBase_one, toBase_res, LB.one_natural]

omit [LocallyOfFiniteType g] [QuasiCompact g] [IsClosedImmersion ι] in
theorem res_inv (x : SchemeHomOver t g) :
    res ι t (LB.inv t x) = (Lι LB ι).inv (tι ι t) (res ι t x) := by
  apply (RelativeGroupLaw.baseChangePointEquiv ι (tι ι t)).injective
  change RelativeGroupLaw.baseChangePointToBase ι _ = RelativeGroupLaw.baseChangePointToBase ι _
  rw [RelativeGroupLaw.baseChangePointToBase_inv, toBase_res, toBase_res, LB.inv_natural]

omit [LocallyOfFiniteType g] [QuasiCompact g] in
theorem range_subset_W_iff (x : SchemeHomOver t g) :
    Set.range x.1 ⊆ W LB ι ↔ Set.range (res ι t x).1 ⊆ idC LB ι := by
  constructor
  · intro h
    rintro _ ⟨w, rfl⟩
    have hw : p ι ((res ι t x).1 w) ∈ W LB ι := by
      rw [← Scheme.Hom.comp_apply, res_coe_p, Scheme.Hom.comp_apply]
      exact h ⟨_, rfl⟩
    exact (mem_W_iff LB ι _).mp hw _ rfl
  · intro h
    rintro _ ⟨z, rfl⟩
    rw [mem_W_iff]
    intro c hc
    have hz : z ∈ Set.range (ψ ι t) := by
      rw [Scheme.Pullback.range_fst]
      change t z ∈ Set.range ι
      have h1 : t z = g (x.1 z) := by rw [← Scheme.Hom.comp_apply, x.2]
      rw [h1, ← hc, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    obtain ⟨z', rfl⟩ := hz
    have h2 : p ι ((res ι t x).1 z') = x.1 (ψ ι t z') := by
      rw [← Scheme.Hom.comp_apply, res_coe_p, Scheme.Hom.comp_apply]
    rw [(p ι).isClosedEmbedding.injective (hc.trans h2.symm)]
    exact h ⟨z', rfl⟩

theorem range_mul_subset_W (x y : SchemeHomOver t g) (hx : Set.range x.1 ⊆ W LB ι)
    (hy : Set.range y.1 ⊆ W LB ι) : Set.range (LB.mul t x y).1 ⊆ W LB ι := by
  rw [range_subset_W_iff] at hx hy ⊢
  rw [res_mul]
  obtain ⟨G₀, i₀, L₀, hopen, hrange, hhom⟩ := exists_idComp LB ι
  have : IsOpenImmersion i₀ := hopen
  let a : SchemeHomOver (tι ι t) (i₀ ≫ pullback.snd g ι) :=
    ⟨IsOpenImmersion.lift i₀ (res ι t x).1 (by rw [hrange]; exact hx), by
      rw [IsOpenImmersion.lift_fac_assoc]; exact (res ι t x).2⟩
  let b : SchemeHomOver (tι ι t) (i₀ ≫ pullback.snd g ι) :=
    ⟨IsOpenImmersion.lift i₀ (res ι t y).1 (by rw [hrange]; exact hy), by
      rw [IsOpenImmersion.lift_fac_assoc]; exact (res ι t y).2⟩
  have ha : NeronModelInfra.schemeHomOverComp a
      (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)) = res ι t x :=
    Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  have hb : NeronModelInfra.schemeHomOverComp b
      (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι)) = res ι t y :=
    Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  have h := hhom (tι ι t) a b
  rw [ha, hb] at h
  rw [← h, NeronModelInfra.schemeHomOverComp_coe, Scheme.Hom.comp_base, TopCat.coe_comp,
    ← hrange]
  exact Set.range_comp_subset_range _ _

omit [LocallyOfFiniteType g] [QuasiCompact g] in
theorem range_one_subset_W : Set.range (LB.one t).1 ⊆ W LB ι := by
  rw [range_subset_W_iff, res_one]
  exact (range_one_coe_subset (Lι LB ι) _).trans (Set.singleton_subset_iff.mpr (eι_mem_idC LB ι))

theorem range_inv_subset_W (x : SchemeHomOver t g) (hx : Set.range x.1 ⊆ W LB ι) :
    Set.range (LB.inv t x).1 ⊆ W LB ι := by
  rw [range_subset_W_iff] at hx ⊢
  rw [res_inv]
  obtain ⟨G₀, i₀, L₀, hopen, hrange, hhom⟩ := exists_idComp LB ι
  have : IsOpenImmersion i₀ := hopen
  let : Group (SchemeHomOver (tι ι t) (i₀ ≫ pullback.snd g ι)) := L₀.pointGroup (tι ι t)
  let : Group (SchemeHomOver (tι ι t) (pullback.snd g ι)) := (Lι LB ι).pointGroup (tι ι t)
  let a : SchemeHomOver (tι ι t) (i₀ ≫ pullback.snd g ι) :=
    ⟨IsOpenImmersion.lift i₀ (res ι t x).1 (by rw [hrange]; exact hx), by
      rw [IsOpenImmersion.lift_fac_assoc]; exact (res ι t x).2⟩
  let φ : SchemeHomOver (tι ι t) (i₀ ≫ pullback.snd g ι) →* SchemeHomOver (tι ι t) (pullback.snd g
    ι) :=
    MonoidHom.mk' (fun c => NeronModelInfra.schemeHomOverComp c
      (⟨i₀, rfl⟩ : SchemeHomOver (i₀ ≫ pullback.snd g ι) (pullback.snd g ι))) (fun c d => hhom _ c
        d)
  have ha : φ a = res ι t x := Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  have h : φ a⁻¹ = (res ι t x)⁻¹ := by rw [map_inv, ha]
  change Set.range ((res ι t x)⁻¹).1 ⊆ idC LB ι
  rw [← h]
  change Set.range ((a⁻¹).1 ≫ i₀) ⊆ idC LB ι
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, ← hrange]
  exact Set.range_comp_subset_range _ _

end Stable

section Law

variable {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
  [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
  {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  [IsClosedImmersion ι]

def toB {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t (gU LB ι)) :
    SchemeHomOver t g :=
  ⟨x.1 ≫ ιU LB ι, by rw [Category.assoc]; exact x.2⟩

@[local simp]
theorem toB_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t (gU LB ι)) : (toB LB ι x).1 = x.1 ≫ ιU LB ι := rfl

theorem toB_injective {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} :
    Function.Injective (toB LB ι (T := T) (t := t)) := by
  intro x y h
  exact Subtype.ext ((cancel_mono (ιU LB ι)).mp (congrArg Subtype.val h))

theorem toB_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (φ : T' ⟶ T) (hφ : φ ≫ t = t')
    (x : SchemeHomOver t (gU LB ι)) :
    toB LB ι (GoodReductionJacobian.schemeHomOverComp φ hφ x) =
      GoodReductionJacobian.schemeHomOverComp φ hφ (toB LB ι x) :=
  Subtype.ext (Category.assoc _ _ _)

theorem range_toB_subset {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t (gU LB ι)) : Set.range (toB LB ι x).1 ⊆ W LB ι := by
  rw [toB_coe, Scheme.Hom.comp_base, TopCat.coe_comp, ← range_ιU LB ι]
  exact Set.range_comp_subset_range _ _

def liftPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y : SchemeHomOver t g)
    (hy : Set.range y.1 ⊆ W LB ι) : SchemeHomOver t (gU LB ι) :=
  ⟨IsOpenImmersion.lift (ιU LB ι) y.1 (by rw [range_ιU]; exact hy), by
    rw [IsOpenImmersion.lift_fac_assoc]; exact y.2⟩

@[local simp]
theorem toB_liftPt {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (y : SchemeHomOver t g)
    (hy : Set.range y.1 ⊆ W LB ι) : toB LB ι (liftPt LB ι y hy) = y :=
  Subtype.ext (IsOpenImmersion.lift_fac _ _ _)

def mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (gU LB ι)) :
    SchemeHomOver t (gU LB ι) :=
  liftPt LB ι (LB.mul t (toB LB ι x) (toB LB ι y))
    (range_mul_subset_W LB ι t _ _ (range_toB_subset LB ι x) (range_toB_subset LB ι y))

def onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) : SchemeHomOver t (gU LB ι) :=
  liftPt LB ι (LB.one t) (range_one_subset_W LB ι t)

def invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t (gU LB ι)) :
    SchemeHomOver t (gU LB ι) :=
  liftPt LB ι (LB.inv t (toB LB ι x)) (range_inv_subset_W LB ι t _ (range_toB_subset LB ι x))

theorem toB_mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver t (gU LB ι)) :
    toB LB ι (mulPt LB ι t x y) = LB.mul t (toB LB ι x) (toB LB ι y) :=
  toB_liftPt _ _ _ _

theorem toB_onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    toB LB ι (onePt LB ι t) = LB.one t :=
  toB_liftPt _ _ _ _

theorem toB_invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t (gU LB ι)) : toB LB ι (invPt LB ι t x) = LB.inv t (toB LB ι x) :=
  toB_liftPt _ _ _ _

def lawU : RelativeGroupLaw R (gU LB ι) where
  mul t x y := mulPt LB ι t x y
  one t := onePt LB ι t
  inv t x := invPt LB ι t x
  mul_assoc t x y z := by
    apply toB_injective LB ι
    simp only [toB_mulPt]
    exact LB.mul_assoc t _ _ _
  one_mul t x := by
    apply toB_injective LB ι
    simp only [toB_mulPt, toB_onePt]
    exact LB.one_mul t _
  mul_one t x := by
    apply toB_injective LB ι
    simp only [toB_mulPt, toB_onePt]
    exact LB.mul_one t _
  inv_mul_cancel t x := by
    apply toB_injective LB ι
    simp only [toB_mulPt, toB_invPt, toB_onePt]
    exact LB.inv_mul_cancel t _
  mul_natural t t' φ hφ x y := by
    apply toB_injective LB ι
    rw [toB_transition]
    simp only [toB_mulPt]
    rw [LB.mul_natural t t' φ hφ, toB_transition, toB_transition]

theorem hom_ιU {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (gU LB
    ι)) :
    NeronModelInfra.schemeHomOverComp ((lawU LB ι).mul t x y)
        (⟨ιU LB ι, rfl⟩ : SchemeHomOver (gU LB ι) g) =
      LB.mul t (NeronModelInfra.schemeHomOverComp x (⟨ιU LB ι, rfl⟩ : SchemeHomOver (gU LB ι) g))
        (NeronModelInfra.schemeHomOverComp y (⟨ιU LB ι, rfl⟩ : SchemeHomOver (gU LB ι) g)) :=
  toB_mulPt LB ι t x y

theorem isCommutative_lawU (hc : LB.IsCommutative) : (lawU LB ι).IsCommutative := by
  intro T t x y
  apply toB_injective LB ι
  change toB LB ι (mulPt LB ι t x y) = toB LB ι (mulPt LB ι t y x)
  rw [toB_mulPt, toB_mulPt]
  exact hc t _ _

end Law

end ClosedFibreIdentity

end

end AbelianVarieties.NOSProofs.Subgroups

namespace GoodReductionJacobian.RelativeGroupLaw

open AbelianVarieties.NOSProofs.Subgroups.ClosedFibreIdentity

theorem
    exists_isOpenImmersion_preimage_range_eq_connectedComponent_of_isClosedImmersion
    {R : Type u} [CommRing R] {B : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of R)}
    [LocallyOfFiniteType g] [QuasiCompact g] (LB : RelativeGroupLaw R g)
    {K : Type u} [Field K] (ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [IsClosedImmersion ι] :
    ∃ (U : Scheme.{u}) (i : U ⟶ B) (LU : RelativeGroupLaw R (i ≫ g)),
      IsOpenImmersion i ∧
      Set.range i =
        (pullback.fst g ι ''
          (connectedComponent
            (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of K)))).1
              (IsLocalRing.closedPoint K)))ᶜ)ᶜ ∧
      pullback.fst g ι ⁻¹' Set.range i =
        connectedComponent
          (((LB.baseChange ι).one (𝟙 (Spec (CommRingCat.of K)))).1 (IsLocalRing.closedPoint K)) ∧
      (Set.range (pullback.fst g ι))ᶜ ⊆ Set.range i ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ g)),
        NeronModelInfra.schemeHomOverComp (LU.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g) =
          LB.mul t (NeronModelInfra.schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g))
            (NeronModelInfra.schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ g) g))) ∧
      (LB.IsCommutative → LU.IsCommutative) := by
  refine ⟨U LB ι, ιU LB ι, lawU LB ι, inferInstance, range_ιU LB ι, ?_, ?_,
    fun t x y => hom_ιU LB ι t x y, isCommutative_lawU LB ι⟩
  · rw [range_ιU]; exact preimage_W LB ι
  · rw [range_ιU]; exact compl_range_subset_W LB ι

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoClosedFibreIdentityOpen

section Src_DotTwoNYLLUFD11

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsRegularRing_uniqueFactorizationMonoid_of_isLocalRing

open IsLocalRing RingTheory.Sequence
open scoped TensorProduct

universe u v w

namespace P2mAB.StablyFree

open SchemeTheory.RegularLocalResolution.P2mAB.StablyFree

variable {R : Type u} [CommRing R]

section stablyFree

variable (S : Type v) [CommRing S] [Algebra R S]

variable {S} in
lemma step [Module.Flat R S] {K : Type w} [AddCommGroup K] [Module R K] {k : ℕ}
    (f : (Fin k → R) →ₗ[R] K) (hf : Function.Surjective f)
    [Module.Projective S (S ⊗[R] K)] :
    Module.Projective S (S ⊗[R] (LinearMap.ker f)) ∧
      (Module.IsStablyFree S (S ⊗[R] (LinearMap.ker f)) → Module.IsStablyFree S (S ⊗[R] K)) := by
  let e : S ⊗[R] (LinearMap.ker f) ≃ₗ[S] LinearMap.ker (f.baseChange S) :=
    LinearMap.tensorKerEquiv S S f
  let ι : S ⊗[R] (LinearMap.ker f) →ₗ[S] S ⊗[R] (Fin k → R) :=
    (LinearMap.ker (f.baseChange S)).subtype ∘ₗ e.toLinearMap
  let π : S ⊗[R] (Fin k → R) →ₗ[S] S ⊗[R] K := f.baseChange S
  have hι : Function.Injective ι := (Submodule.injective_subtype _).comp e.injective
  have hπ : Function.Surjective π := by
    simpa only [π, LinearMap.baseChange_eq_lTensor] using LinearMap.lTensor_surjective S hf
  have hιπ : Function.Exact ι π := by
    have h0 : Function.Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
    intro y
    rw [h0 y]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.symm z, congrArg (LinearMap.ker π).subtype (e.apply_symm_apply z)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π (LinearMap.id) hπ
  obtain ⟨E, -, -⟩ := (hιπ.splitSurjectiveEquiv hι) ⟨σ, hσ⟩
  have hproj : Module.Projective S (S ⊗[R] (LinearMap.ker f)) := by
    refine Module.Projective.of_split (E.symm.toLinearMap ∘ₗ LinearMap.inl S _ _)
      (LinearMap.fst S _ _ ∘ₗ E.toLinearMap) ?_
    apply LinearMap.ext
    intro x
    exact congrArg Prod.fst (E.apply_symm_apply (x, 0))
  refine ⟨hproj, fun hsf => ?_⟩
  obtain ⟨N, _, _, _, _, hfree⟩ := Module.IsStablyFree.exist_free_prod S (S ⊗[R] (LinearMap.ker f))
  have : Module.Finite S (S ⊗[R] (LinearMap.ker f)) :=
    Module.Finite.of_surjective
      (LinearMap.fst S (S ⊗[R] (LinearMap.ker f)) (S ⊗[R] K) ∘ₗ E.toLinearMap)
      (fun x => ⟨E.symm (x, 0), congrArg Prod.fst (E.apply_symm_apply (x, 0))⟩)
  let E' : ((S ⊗[R] K) × ((S ⊗[R] (LinearMap.ker f)) × N)) ≃ₗ[S]
      ((S ⊗[R] (Fin k → R)) × N) :=
    (LinearEquiv.prodAssoc S (S ⊗[R] K) (S ⊗[R] (LinearMap.ker f)) N).symm ≪≫ₗ
      ((LinearEquiv.prodComm S (S ⊗[R] K) (S ⊗[R] (LinearMap.ker f))).prodCongr
        (LinearEquiv.refl S N)) ≪≫ₗ
      (E.symm.prodCongr (LinearEquiv.refl S N))
  have : Module.Free S ((S ⊗[R] K) × ((S ⊗[R] (LinearMap.ker f)) × N)) := Module.Free.of_equiv
    E'.symm
  exact Module.IsStablyFree.of_free_prod S (S ⊗[R] K) ((S ⊗[R] (LinearMap.ker f)) × N)

theorem isStablyFree_of_hasFFR [Module.Flat R S] :
    ∀ (n : ℕ) (K : Type u) [AddCommGroup K] [Module R K] [Module.Projective S (S ⊗[R] K)],
      HasFFR R n K → Module.IsStablyFree S (S ⊗[R] K) := by
  intro n
  induction n with
  | zero =>
    intro K _ _ _ hK
    rw [hasFFR_zero_iff] at hK
    obtain ⟨_, _⟩ := hK
    infer_instance
  | succ n ih =>
    intro K _ _ _ hK
    rw [hasFFR_succ_iff] at hK
    obtain ⟨k, f, hf, hK'⟩ := hK
    obtain ⟨hproj, hstep⟩ := step (S := S) f hf
    exact hstep (ih _ hK')

end stablyFree

theorem isStablyFree_baseChange (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (S : Type v) [CommRing S] [Algebra R S] [Module.Flat R S]
    (M : Type w) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective S (S ⊗[R] M)] :
    Module.IsStablyFree S (S ⊗[R] M) := by
  let d : ℕ := (maximalIdeal R).spanFinrank
  have hdim : ringKrullDim R = d := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨hproj, hstep⟩ := step (S := S) f hf
  refine hstep (isStablyFree_of_hasFFR S d _ ?_)
  exact hasFFR d hdim _

end P2mAB.StablyFree

namespace P2mAB

section idealLoc

variable {A : Type*} [CommRing A] (M : Submonoid A) (B : Type*) [CommRing B] [Algebra A B]
  [IsLocalization M B]

noncomputable def tensorIdealEquivMap (I : Ideal A) :
    B ⊗[A] I ≃ₗ[B] (I.map (algebraMap A B) : Ideal B) :=
  have hbc : IsBaseChange B (I.toLocalized' B M (Algebra.linearMap A B)) :=
    IsLocalizedModule.isBaseChange M B _
  hbc.equiv ≪≫ₗ LinearEquiv.ofEq _ _ (Ideal.localized'_eq_map B M I)

end idealLoc

section principal

variable {S : Type*} [CommRing S]

lemma isPrincipal_of_linearEquiv (P : Ideal S) (e : P ≃ₗ[S] S) : P.IsPrincipal := by
  refine ⟨⟨(e.symm 1 : S), le_antisymm ?_ ?_⟩⟩
  · intro p hp
    have : (⟨p, hp⟩ : P) = e ⟨p, hp⟩ • e.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    have h2 : p = e ⟨p, hp⟩ * (e.symm 1 : S) := by
      exact congrArg Subtype.val this
    rw [h2]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · rw [Ideal.span_le (α := S) (I := P) (s := {(e.symm 1 : S)}), Set.singleton_subset_iff]
    exact (e.symm 1).2

end principal

theorem ufd_of_heightOne_principal (S : Type*) [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (h : ∀ P : Ideal S, P.IsPrime → P ≠ ⊥ → P.height ≤ 1 → P.IsPrincipal) :
    UniqueFactorizationMonoid S := by
  refine (UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime).mpr fun I hI hIp => ?_
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨P, hPmin, hPI⟩ := Ideal.exists_minimalPrimes_le (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr haI) : Ideal.span {a} ≤ I)
  have hPp : P.IsPrime := hPmin.1.1
  have haP : a ∈ P := hPmin.1.2 (Ideal.subset_span rfl)
  have hP0 : P ≠ ⊥ := fun h0 => ha0 (by simpa only [h0, Submodule.mem_bot] using haP)
  have hPh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hPmin
  obtain ⟨π, hπ⟩ := (h P hPp hP0 hPh).principal
  have hπP : P = Ideal.span {π} := hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact hP0 (hπP.trans (Submodule.span_singleton_eq_bot.mpr rfl))
  refine ⟨π, hPI (hπP ▸ Ideal.subset_span rfl), ?_⟩
  exact (Ideal.span_singleton_prime hπ0).mp (hπP ▸ hPp)

section locallyPrincipal

variable {S : Type u} [CommRing S] [IsDomain S] (P : Ideal S) (hP0 : P ≠ ⊥)
  (hloc : ∀ (Q : Ideal S) [Q.IsPrime], (P.map (algebraMap S (Localization.AtPrime Q))).IsPrincipal)

include hP0 hloc

lemma nonempty_linearEquiv_localization (Q : Ideal S) [Q.IsPrime] :
    Nonempty ((P.map (algebraMap S (Localization.AtPrime Q)) : Ideal (Localization.AtPrime Q))
      ≃ₗ[Localization.AtPrime Q] Localization.AtPrime Q) := by
  obtain ⟨π, hπ⟩ := (hloc Q).principal
  have hinj : Function.Injective (algebraMap S (Localization.AtPrime Q)) :=
    IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
  have hπ0 : π ≠ 0 := by
    rintro rfl
    obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    have : algebraMap S (Localization.AtPrime Q) a ∈ P.map (algebraMap S _) := Ideal.mem_map_of_mem
      _ haP
    rw [hπ, Submodule.span_singleton_eq_bot.mpr rfl] at this
    exact ha0 (hinj (by simpa only [Submodule.mem_bot, map_zero] using this))
  rw [show P.map (algebraMap S (Localization.AtPrime Q)) = Ideal.span {π} from hπ]
  exact ⟨(LinearEquiv.toSpanNonzeroSingleton _ _ π hπ0).symm⟩

lemma projective [IsNoetherianRing S] : Module.Projective S P := by
  have : Module.FinitePresentation S P := Module.finitePresentation_of_finite S P
  refine Module.projective_of_localization_maximal fun Q hQ => ?_
  have := hQ
  obtain ⟨e⟩ := nonempty_linearEquiv_localization P hP0 hloc Q
  let Sq := Localization.AtPrime Q
  have eL : Sq ⊗[S] P ≃ₗ[Sq] LocalizedModule Q.primeCompl P :=
    (IsLocalizedModule.isBaseChange Q.primeCompl Sq (LocalizedModule.mkLinearMap Q.primeCompl
      P)).equiv
  exact Module.Projective.of_equiv (eL.symm ≪≫ₗ tensorIdealEquivMap Q.primeCompl Sq P ≪≫ₗ e).symm

lemma invertible [IsNoetherianRing S] : Module.Invertible S P := by
  have := projective P hP0 hloc
  refine Module.Invertible.of_projective_of_forall_finrank_eq_one P fun K _ _ => ?_
  let q : Ideal S := RingHom.ker (algebraMap S K)
  have : q.IsPrime := RingHom.ker_isPrime _
  let Sq := Localization.AtPrime q
  have hunit : ∀ y : q.primeCompl, IsUnit (algebraMap S K y) := by
    intro y
    have : algebraMap S K y ≠ 0 := fun h => y.2 (RingHom.mem_ker.mpr h)
    exact isUnit_iff_ne_zero.mpr this
  let : Algebra Sq K := (IsLocalization.lift (M := q.primeCompl) hunit).toAlgebra
  have : IsScalarTower S Sq K := IsScalarTower.of_algebraMap_eq fun s => by
    simp only [RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq]
  obtain ⟨e⟩ := nonempty_linearEquiv_localization P hP0 hloc q
  let e₁ : Sq ⊗[S] P ≃ₗ[Sq] Sq := tensorIdealEquivMap q.primeCompl Sq P ≪≫ₗ e
  let e₂ : K ⊗[S] P ≃ₗ[K] K :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange S Sq K K P).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e₁ ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid Sq K K
  rw [e₂.finrank_eq, Module.finrank_self]

lemma isPrincipal_of_isStablyFree [IsNoetherianRing S] [Module.IsStablyFree S P] : P.IsPrincipal :=
  by
  have := invertible P hP0 hloc
  have := Module.free_of_isStablyFree_of_invertible S P
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := S) (M := P)).mp inferInstance
  exact isPrincipal_of_linearEquiv P e

end locallyPrincipal

section regular

variable {R : Type u} [CommRing R]

lemma isRegularRing_localization [IsRegularRing R] (M : Submonoid R) :
    IsRegularRing (Localization M) := by
  have : IsNoetherianRing (Localization M) := IsLocalization.isNoetherianRing M _ inferInstance
  refine (isRegularRing_iff).mpr fun p hp => ?_
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M p).toRingEquiv

end regular

section induction

lemma exists_prime_mem_maximalIdeal (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (h : maximalIdeal R ≠ ⊥) : ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ Prime x := by
  have hlt : maximalIdeal R ^ 2 < maximalIdeal R := by
    refine lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) fun heq => h ?_
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) (maximalIdeal R)
      (IsNoetherian.noetherian _) (le_of_eq ?_) (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    rw [Ideal.smul_eq_mul, ← pow_two, heq]
  obtain ⟨x, hxm, hx2⟩ := IsConcreteLE.exists_of_lt hlt
  refine ⟨x, hxm, hx2, ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact hx2 (zero_mem _)
  have hxu : ¬ IsUnit x := (IsLocalRing.mem_maximalIdeal x).mp hxm
  have : Nontrivial (R ⧸ Ideal.span {x}) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun h => hxu (Ideal.span_singleton_eq_top.mp h))
  have : IsLocalRing (R ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hmin : ∀ p ∈ minimalPrimes R, x ∉ p := by
    intro p hp
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hp
    subst hp
    simpa only [Submodule.mem_bot] using hx0
  have hreg :=
    (IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
    R hxm hx2 hmin).1
  have := IsRegularLocalRing.isDomain (R ⧸ Ideal.span {x})
  have : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  exact (Ideal.span_singleton_prime hx0).mp this

theorem ufd_of_ringKrullDim_le (d : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularRing R],
      ringKrullDim R ≤ d → UniqueFactorizationMonoid R := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro R _ _ _ hd
  have : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  have : IsDomain R := IsRegularLocalRing.isDomain R
  by_cases hm : maximalIdeal R = ⊥
  · refine UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr fun I hI hIp => ?_
    exact absurd (le_bot_iff.mp (hm ▸ IsLocalRing.le_maximalIdeal hIp.ne_top)) hI
  obtain ⟨x, hxm, -, hx⟩ := exists_prime_mem_maximalIdeal R hm
  have hx0 : x ≠ 0 := hx.ne_zero
  let S := Localization.Away x
  have : IsDomain S :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers x) S inferInstance
  have : Module.Flat R S := IsLocalization.flat S (Submonoid.powers x)
  suffices UniqueFactorizationMonoid S from
    UniqueFactorizationMonoid.of_isLocalization_away_of_prime hx S
  have hdimR : ((maximalIdeal R).height : WithBot ℕ∞) ≤ d := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim]; exact hd
  have hdimR' : (maximalIdeal R).height ≤ d := by exact_mod_cast hdimR
  have hSQ : ∀ (Q : Ideal S) [Q.IsPrime], UniqueFactorizationMonoid (Localization.AtPrime Q) := by
    intro Q hQ
    let q : Ideal R := Q.comap (algebraMap R S)
    have hq : q.IsPrime := Ideal.comap_isPrime _ Q
    have hxq : x ∉ q := fun hxq =>
      hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hxq (IsLocalization.Away.algebraMap_isUnit x))
    have hqm : q < maximalIdeal R :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hq.ne_top) fun h => hxq (h ▸ hxm)
    have hlt : q.height < (maximalIdeal R).height :=
      Ideal.height_strict_mono_of_isPrime_of_isPrime hqm
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := q))
    have hnd : n < d := by
      have : (n : ℕ∞) < d := by rw [hn]; exact lt_of_lt_of_le hlt hdimR'
      exact_mod_cast this
    have : IsRegularRing (Localization.AtPrime q) := isRegularRing_localization q.primeCompl
    have hdimq : ringKrullDim (Localization.AtPrime q) ≤ n := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q), ← hn]
      rfl
    have hufd := ih n hnd (Localization.AtPrime q) hdimq
    exact MulEquiv.uniqueFactorizationMonoid
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers x)
        Q).toMulEquiv
      hufd
  refine ufd_of_heightOne_principal S fun P hPp hP0 hPh => ?_
  have hloc : ∀ (Q : Ideal S) [Q.IsPrime],
      (P.map (algebraMap S (Localization.AtPrime Q))).IsPrincipal := by
    intro Q hQ
    by_cases hPQ : P ≤ Q
    · have := hSQ Q
      have hdisj : Disjoint (Q.primeCompl : Set S) (P : Set S) := by
        rw [Set.disjoint_left]
        intro s hs hsP
        exact hs (hPQ hsP)
      have hP' : (P.map (algebraMap S (Localization.AtPrime Q))).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl _ P hPp hdisj
      have hinj : Function.Injective (algebraMap S (Localization.AtPrime Q)) :=
        IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
      have hP'0 : P.map (algebraMap S (Localization.AtPrime Q)) ≠ ⊥ := by
        obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
        intro h0
        have : algebraMap S (Localization.AtPrime Q) a ∈ P.map (algebraMap S _) :=
          Ideal.mem_map_of_mem _ haP
        rw [h0, Ideal.mem_bot] at this
        exact ha0 (hinj (by simpa only [Submodule.mem_bot, map_zero] using this))
      obtain ⟨π, hπP, hπ⟩ := hP'.exists_mem_prime_of_ne_bot hP'0
      have hle : Ideal.span {π} ≤ P.map (algebraMap S (Localization.AtPrime Q)) :=
        (Ideal.span_singleton_le_iff_mem _).mpr hπP
      have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
      have hh : (P.map (algebraMap S (Localization.AtPrime Q))).height ≤ (Ideal.span {π}).height :=
        by
        rw [IsLocalization.height_map_of_disjoint Q.primeCompl P hdisj]
        refine hPh.trans ?_
        exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
      have heq := Ideal.eq_of_le_of_height_le (I := Ideal.span {π}) hle hh
      exact ⟨⟨π, heq.symm⟩⟩
    · obtain ⟨s, hsP, hsQ⟩ := Set.not_subset.mp hPQ
      have htop : P.map (algebraMap S (Localization.AtPrime Q)) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hsP)
          (IsLocalization.map_units (M := Q.primeCompl) _ ⟨s, hsQ⟩)
      rw [htop]
      exact ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩
  let 𝔭 : Ideal R := P.comap (algebraMap R S)
  have hmap : 𝔭.map (algebraMap R S) = P := IsLocalization.map_under (Submonoid.powers x) S P
  have := projective P hP0 hloc
  let eP : S ⊗[R] 𝔭 ≃ₗ[S] P :=
    tensorIdealEquivMap (Submonoid.powers x) S 𝔭 ≪≫ₗ LinearEquiv.ofEq _ _ (by rw [hmap])
  have : Module.Projective S (S ⊗[R] 𝔭) := Module.Projective.of_equiv eP.symm
  have : Module.IsStablyFree S (S ⊗[R] 𝔭) :=
    P2mAB.StablyFree.isStablyFree_baseChange R S 𝔭
  have : Module.IsStablyFree S P := Module.IsStablyFree.equiv eP
  exact isPrincipal_of_isStablyFree P hP0 hloc

end induction

end P2mAB

end IsRegularRing_uniqueFactorizationMonoid_of_isLocalRing
end Proofs
end CommutativeAlgebra
end Foundations
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Foundations AlgebraicCurves.Foundations.CommutativeAlgebra AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.IsRegularRing_uniqueFactorizationMonoid_of_isLocalRing
open IsLocalRing RingTheory.Sequence
open scoped TensorProduct
universe u v w
open P2mAB IsLocalRing in
theorem IsRegularRing.uniqueFactorizationMonoid_of_isLocalRing
    (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R] [IsRegularRing R] :
    UniqueFactorizationMonoid R := by
  have : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  refine ufd_of_ringKrullDim_le (maximalIdeal R).spanFinrank R (le_of_eq ?_)
  exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
end
end ProofImplementation

end Src_DotTwoNYLLUFD11

section Src_DotTwoNeronPort116

section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DVRNeighborhoods

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

def FibreMax (x : X) : Prop := ∀ y : X, y ⤳ x → f.base y = f.base x → y = x

lemma eq_of_specializes_of_ne_closedPoint {p q : PrimeSpectrum R}
    (hq : q ≠ IsLocalRing.closedPoint R) (h : p ⤳ q) : p = q := by
  have hle : p.asIdeal ≤ q.asIdeal :=
    (PrimeSpectrum.asIdeal_le_asIdeal p q).mpr ((PrimeSpectrum.le_iff_specializes p q).mpr h)
  have hqbot : q.asIdeal = ⊥ := by
    by_contra hne
    apply hq
    have hmax : q.asIdeal.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot q.2 hne
    ext1
    exact IsLocalRing.eq_maximalIdeal hmax
  ext1
  apply le_antisymm
  · exact hqbot ▸ hle
  · rw [hqbot]; exact bot_le

lemma eq_of_specializes_of_fibreMax_of_ne {x : X} (hx : FibreMax f x)
    (hxs : f.base x ≠ IsLocalRing.closedPoint R) (y : X) (h : y ⤳ x) : y = x := by
  apply hx y h
  exact eq_of_specializes_of_ne_closedPoint hxs (h.map f.base.hom.continuous)

section Noetherian

variable [Smooth f] [IsSeparated f] [QuasiCompact f]
include f

omit [IsSeparated f] [QuasiCompact f] in
private lemma locallyNoetherian : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

omit [Smooth f] [IsSeparated f] in
lemma compactSpace : CompactSpace X :=
  QuasiCompact.compactSpace_of_compactSpace f

omit [IsSeparated f] in
lemma isNoetherian : IsNoetherian X := by
  have : IsLocallyNoetherian X := locallyNoetherian f
  have : CompactSpace X := compactSpace f
  exact {}

omit [IsSeparated f] [QuasiCompact f] in
lemma isDomain_stalk (x : X) : IsDomain (X.presheaf.stalk x) :=
  (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing
    R f x).1

omit [IsSeparated f] [QuasiCompact f] in
lemma isReduced : IsReduced X := by
  exact @isReduced_of_isReduced_stalk X fun x =>
    have : IsDomain (X.presheaf.stalk x) := isDomain_stalk f x
    inferInstance

omit [IsSeparated f] [QuasiCompact f] in
lemma isOpen_irreducibleComponent (x : X) :
    IsOpen (irreducibleComponent x) ∧
      ∀ Z ∈ irreducibleComponents X, x ∈ Z → Z = irreducibleComponent x := by
  have : IsLocallyNoetherian X := locallyNoetherian f
  exact AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk (isDomain_stalk f) x

omit [IsSeparated f] [QuasiCompact f] in
lemma isOpen_of_mem_irreducibleComponents {Z : Set X} (hZ : Z ∈ irreducibleComponents X) :
    IsOpen Z := by
  obtain ⟨x, hx⟩ := hZ.1.nonempty
  rw [(isOpen_irreducibleComponent f x).2 Z hZ hx]
  exact (isOpen_irreducibleComponent f x).1

omit [IsSeparated f] [QuasiCompact f] in
lemma eq_of_mem_irreducibleComponents_of_mem {Z Z' : Set X} (hZ : Z ∈ irreducibleComponents X)
    (hZ' : Z' ∈ irreducibleComponents X) {x : X} (hx : x ∈ Z) (hx' : x ∈ Z') : Z = Z' := by
  rw [(isOpen_irreducibleComponent f x).2 Z hZ hx, (isOpen_irreducibleComponent f x).2 Z' hZ' hx']

omit [IsSeparated f] in
lemma finite_setOf_fibreMax_closed :
    {x : X | FibreMax f x ∧ f.base x = IsLocalRing.closedPoint R}.Finite := by
  classical
  have : IsNoetherian X := isNoetherian f
  let Xs : Closeds X := ⟨f.base ⁻¹' {IsLocalRing.closedPoint R},
    (IsLocalRing.isClosed_singleton_closedPoint R).preimage f.base.hom.continuous⟩
  obtain ⟨S, hSirr, hXs⟩ := NoetherianSpace.exists_finset_irreducible Xs
  have hXs' : (Xs : Set X) = ⋃ k ∈ S, (k : Set X) := by
    rw [hXs, Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion]
    rfl
  let η : S → X := fun k => (hSirr k).genericPoint
  refine (Set.finite_range η).subset ?_
  rintro x ⟨hxmax, hxs⟩
  have hxXs : x ∈ (Xs : Set X) := hxs
  rw [hXs'] at hxXs
  obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp hxXs
  have hk : IsGenericPoint (η ⟨k, hkS⟩) (k : Set X) :=
    (hSirr ⟨k, hkS⟩).isGenericPoint_genericPoint k.2
  refine ⟨⟨k, hkS⟩, ?_⟩
  have h1 : η ⟨k, hkS⟩ ⤳ x := hk.specializes hxk
  have h2 : f.base (η ⟨k, hkS⟩) = IsLocalRing.closedPoint R := by
    have hηk : η ⟨k, hkS⟩ ∈ (k : Set X) := hk.mem
    have : η ⟨k, hkS⟩ ∈ (Xs : Set X) := by
      rw [hXs']
      exact Set.mem_iUnion₂.mpr ⟨k, hkS, hηk⟩
    exact this
  exact hxmax _ h1 (h2.trans hxs.symm)

lemma component_case {Z : Set X} (hZ : Z ∈ irreducibleComponents X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X) ⊆ Z ∧ ∀ x ∈ Z, FibreMax f x → x ∈ U := by
  classical
  have : IsNoetherian X := isNoetherian f
  have : IsReduced X := isReduced f
  let V : X.Opens := ⟨Z, isOpen_of_mem_irreducibleComponents f hZ⟩
  have hirr : IrreducibleSpace V := (isIrreducible_iff_irreducibleSpace (s := Z)).mp hZ.1
  have : IsIntegral V := isIntegral_of_irreducibleSpace_of_isReduced _
  let g : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of R) := V.ι ≫ f
  have : LocallyOfFiniteType g := inferInstance
  have : IsSeparated g := inferInstance
  have hTfin := finite_setOf_fibreMax_closed f
  let T : Set V :=
    Subtype.val ⁻¹' {x : X | FibreMax f x ∧ f.base x = IsLocalRing.closedPoint R}
  have hT : T.Finite := hTfin.preimage Subtype.val_injective.injOn
  let S : Finset V := hT.toFinset
  have hS : ∀ v ∈ S, IsDiscreteValuationRing ((V : Scheme.{u}).presheaf.stalk v) := by
    intro v hv
    obtain ⟨hvmax, hvs⟩ := hT.mem_toFinset.mp hv
    obtain ⟨hdom, hdvr⟩ :=
      AlgebraicGeometry.Smooth.isDiscreteValuationRing_stalk_of_forall_specializes R f v.1 hvs
        (fun y hy hys => hvmax y hy (hys.trans hvs.symm))
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (V.stalkIso
      v).symm.commRingCatIsoToRingEquiv
  obtain ⟨U', hU'aff, hU'S⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_isDiscreteValuationRing_stalk g S hS
  obtain ⟨U'', hU''aff, hU''S, hU''ne⟩ : ∃ U'' : (V : Scheme.{u}).Opens, IsAffineOpen U'' ∧
      (∀ v ∈ S, v ∈ U'') ∧ (U'' : Set V).Nonempty := by
    by_cases hne : (U' : Set V).Nonempty
    · exact ⟨U', hU'aff, hU'S, hne⟩
    · let v0 : V := genericPoint (V : Scheme.{u})
      obtain ⟨W, hW, hvW, -⟩ := exists_isAffineOpen_mem_and_subset
        (show v0 ∈ (⊤ : (V : Scheme.{u}).Opens) from trivial)
      refine ⟨W, hW, ?_, ⟨v0, hvW⟩⟩
      intro v hv
      exact absurd ⟨v, hU'S v hv⟩ hne
  refine ⟨V.ι ''ᵁ U'', hU''aff.image_of_isOpenImmersion V.ι, ?_, ?_⟩
  · intro y hy
    exact V.ι_image_le U'' hy
  · intro x hxZ hxmax
    let v : V := ⟨x, hxZ⟩
    suffices hv : v ∈ U'' by
      change x ∈ (V.ι ''ᵁ U'' : Set X)
      rw [Scheme.Hom.coe_image]
      exact ⟨v, hv, rfl⟩
    by_cases hxs : f.base x = IsLocalRing.closedPoint R
    · exact hU''S v (hT.mem_toFinset.mpr ⟨hxmax, hxs⟩)
    · have hgen : genericPoint (V : Scheme.{u}) = v := by
        have h1 : (genericPoint (V : Scheme.{u})) ⤳ v :=
          genericPoint_specializes (α := (V : Scheme.{u})) v
        have h2 : (genericPoint (V : Scheme.{u})).1 ⤳ x := h1.map continuous_subtype_val
        exact Subtype.ext (eq_of_specializes_of_fibreMax_of_ne f hxmax hxs _ h2)
      rw [← hgen]
      refine ((genericPoint_spec (V : Scheme.{u})).mem_open_set_iff U''.isOpen).mpr ?_
      simpa only [Set.univ_inter] using hU''ne

theorem main : ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x : X, FibreMax f x → x ∈ U := by
  classical
  have : IsNoetherian X := isNoetherian f
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  have key : ∀ Z ∈ irreducibleComponents X, ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X) ⊆ Z ∧
      ∀ x ∈ Z, FibreMax f x → x ∈ U := fun Z hZ => component_case f hZ
  choose! UZ hUZaff hUZle hUZmem using key
  refine ⟨⨆ Z ∈ irreducibleComponents X, UZ Z, ?_, ?_⟩
  · apply IsAffineOpen.biSup_of_disjoint hfin hUZaff
    intro Z hZ Z' hZ' hne
    change Disjoint (UZ Z) (UZ Z')
    rw [← Opens.coe_disjoint, Set.disjoint_left]
    intro y hy hy'
    exact hne (eq_of_mem_irreducibleComponents_of_mem f hZ hZ' (hUZle Z hZ hy) (hUZle Z' hZ' hy'))
  · intro x hx
    have hZ := irreducibleComponent_mem_irreducibleComponents x
    have := hUZmem _ hZ x mem_irreducibleComponent hx
    exact Opens.mem_iSup.mpr ⟨_, Opens.mem_iSup.mpr ⟨hZ, this⟩⟩

end Noetherian

end DVRNeighborhoods

theorem exists_isAffineOpen_forall_mem_of_forall_specializes_of_smooth_of_isDiscreteValuationRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsSeparated f] [QuasiCompact f] :
    ∃ U : X.Opens, IsAffineOpen U ∧
      ∀ x : X, (∀ y : X, y ⤳ x → f.base y = f.base x → y = x) → x ∈ U :=
  DVRNeighborhoods.main f

end AlgebraicGeometry
end

section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem Smooth.exists_finite_etale_dvr_specMap_comp_eq_of_isSeparable_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (k' : Type u) [Field k'] [Algebra (IsLocalRing.ResidueField R) k']
    [FiniteDimensional (IsLocalRing.ResidueField R) k'] [Algebra.IsSeparable
      (IsLocalRing.ResidueField R) k']
    (x₀ : Spec (CommRingCat.of k') ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom
      ((algebraMap (IsLocalRing.ResidueField R) k').comp (IsLocalRing.residue R)))) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
      Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : HenselianLocalRing R')
      (φ : k' ≃ₐ[IsLocalRing.ResidueField R] IsLocalRing.ResidueField R')
      (s : Spec (CommRingCat.of R') ⟶ X),
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' ∧
      s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) ∧
      Spec.map (CommRingCat.ofHom (algebraMap R' (IsLocalRing.ResidueField R'))) ≫ s =
        Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) ≫ x₀ := by
  obtain ⟨R', i1, i2, i3, i4, i5, i6, i7, i8, hmap, ⟨φ⟩⟩ :=
    IsDiscreteValuationRing.exists_finite_etale_dvr_map_maximalIdeal_eq_residueField_algEquiv R k'
  have i9 : HenselianLocalRing R' := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := R) (S
    := R')
  have hring : (algebraMap R' (IsLocalRing.ResidueField R')).comp (algebraMap R R') =
      φ.toRingEquiv.toRingHom.comp ((algebraMap (IsLocalRing.ResidueField R) k').comp
        (IsLocalRing.residue R)) := by
    ext r
    change algebraMap R' (IsLocalRing.ResidueField R') (algebraMap R R' r) =
      φ (algebraMap (IsLocalRing.ResidueField R) k' (IsLocalRing.residue R r))
    rw [AlgEquiv.commutes, IsLocalRing.ResidueField.algebraMap_residue]
    rfl
  have hcomm : (Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) ≫ x₀) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R' (IsLocalRing.ResidueField R'))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    rw [Category.assoc, hx₀, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hring]
  have hx₀' : pullback.lift _ _ hcomm ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R
    R'))) =
      Spec.map (CommRingCat.ofHom (algebraMap R' (IsLocalRing.ResidueField R'))) :=
        pullback.lift_snd _ _ _
  obtain ⟨s', hs'₁, hs'₂⟩ :=
    AlgebraicGeometry.Smooth.exists_comp_eq_id_and_specMap_comp_eq_of_henselianLocalRing
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) _ hx₀'
  have h₁ : (s' ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs'₁, Category.id_comp]
  have h₂ : Spec.map (CommRingCat.ofHom (algebraMap R' (IsLocalRing.ResidueField R'))) ≫
      (s' ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) =
        Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) ≫ x₀ := by
    rw [← Category.assoc, hs'₂]
    exact pullback.lift_fst _ _ _
  exact ⟨R', i1, i2, i3, i4, i5, i6, i7, i8, i9, φ, _, hmap, h₁, h₂⟩

end AlgebraicGeometry
end

section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem Smooth.exists_finite_etale_dvr_specMap_comp_eq_apply_closedPoint_mem_of_henselianLocalRing
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (V : X.Opens) (x : X) (hx : f.base x = IsLocalRing.closedPoint R) (hxV : x ∈ V) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
      Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (_ : IsLocalHom (algebraMap R R')) (_ : HenselianLocalRing R')
      (a : Spec (CommRingCat.of R') ⟶ X),
      Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R' ∧
      a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) ∧
      a.base (IsLocalRing.closedPoint R') ∈ V := by
  classical
  let k : Type u := IsLocalRing.ResidueField R
  let ρ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom
    (IsLocalRing.residue R))
  let j : pullback f ρ ⟶ X := pullback.fst f ρ
  let fk : pullback f ρ ⟶ Spec (CommRingCat.of k) := pullback.snd f ρ
  have : Smooth fk := inferInstance
  have hρ : ρ.base (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R := by
    change PrimeSpectrum.comap (IsLocalRing.residue R) _ = _
    exact IsLocalRing.PrimeSpectrum.comap_residue R _
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := ρ) x
    (IsLocalRing.closedPoint k)
    (hx.trans hρ.symm)
  let O : (pullback f ρ).Opens := j ⁻¹ᵁ V
  have hzO : z ∈ O := show j.base z ∈ V by rw [hz]; exact hxV
  have : Nonempty (O : Scheme.{u}) := ⟨⟨z, hzO⟩⟩
  have : Smooth (O.ι ≫ fk) := inferInstance
  obtain ⟨k', instF, instA, instFin, instSep, P, hP⟩ :=
    AlgebraicGeometry.exists_isSeparable_specMap_comp_eq_of_smooth_of_nonempty k (O.ι ≫ fk)
  let x₁ : Spec (CommRingCat.of k') ⟶ pullback f ρ := P ≫ O.ι
  have hx₁ : x₁ ≫ fk = Spec.map (CommRingCat.ofHom (algebraMap k k')) := by
    change (P ≫ O.ι) ≫ fk = _
    rw [Category.assoc, hP]
  let x₀ : Spec (CommRingCat.of k') ⟶ X := x₁ ≫ j
  have hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom
      ((algebraMap (IsLocalRing.ResidueField R) k').comp (IsLocalRing.residue R))) := by
    change (x₁ ≫ pullback.fst f ρ) ≫ f = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx₁, ← Spec.map_comp, ←
      CommRingCat.ofHom_comp]
  obtain ⟨R', instCR, instDom, instDVR, instAlg, instFinR, instEt, instFF, instLoc, instHens, φ,
    s, hmap, hs, hcl⟩ :=
    Smooth.exists_finite_etale_dvr_specMap_comp_eq_of_isSeparable_of_henselianLocalRing
      f k' x₀ hx₀
  refine ⟨R', instCR, instDom, instDVR, instAlg, instFinR, instEt, instFF, instLoc, instHens, s,
    hmap, hs, ?_⟩
  let q : Spec (CommRingCat.of (IsLocalRing.ResidueField R')) :=
    IsLocalRing.closedPoint (IsLocalRing.ResidueField R')
  let pt : Spec (CommRingCat.of k') := Spec.map (CommRingCat.ofHom φ.toRingEquiv.toRingHom) q
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap R' (IsLocalRing.ResidueField R'))) q =
      (IsLocalRing.closedPoint R' : Spec (CommRingCat.of R')) := by
    change PrimeSpectrum.comap (algebraMap R' (IsLocalRing.ResidueField R')) _ = _
    rw [IsLocalRing.ResidueField.algebraMap_eq]
    exact IsLocalRing.PrimeSpectrum.comap_residue R' _
  have h2 : s (IsLocalRing.closedPoint R' : Spec (CommRingCat.of R')) = x₀ pt :=
    (congrArg (fun r : Spec (CommRingCat.of R') => s r) h1).symm.trans
      (congrArg (fun t : Spec (CommRingCat.of (IsLocalRing.ResidueField R')) ⟶ X => t q) hcl)
  have hO : x₁ pt ∈ O := (P pt).property
  have hV : x₀ pt ∈ V := hO
  exact h2.symm ▸ hV

end AlgebraicGeometry
end

end Src_DotTwoNeronPort116

section Src_DotTwoNeronPort158

section FrameLocality

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_bijective_smul_of_forall_exists_bijective_smul

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace FrameLocalSol

variable {X : Scheme.{u}} (M : X.Modules) (σ : Γ(M, ⊤))

noncomputable abbrev res (W : X.Opens) : Γ(M, W) := M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ

theorem res_map {W W' : X.Opens} (i : W' ⟶ W) : M.presheaf.map i.op (res M σ W) = res M σ W' := by
  simp only [res, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  rfl

theorem smul_res {W W' : X.Opens} (i : W' ⟶ W) (g : Γ(X, W)) :
    M.presheaf.map i.op (g • res M σ W) = X.presheaf.map i.op g • res M σ W' := by
  rw [Scheme.Modules.map_smul, res_map]

noncomputable def abSheaf : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩

theorem main (V : X.Opens)
    (h : ∀ x ∈ V, ∃ U : X.Opens, x ∈ U ∧ ∀ W : X.Opens, W ≤ U →
      Function.Bijective fun g : Γ(X, W) => g • res M σ W) :
    Function.Bijective fun g : Γ(X, V) => g • res M σ V := by
  classical
  choose U hxU hU using fun x : V => h x.1 x.2
  let W : V → X.Opens := fun x => V ⊓ U x
  have hWV : ∀ x, W x ≤ V := fun x => inf_le_left
  have hWU : ∀ x, W x ≤ U x := fun x => inf_le_right
  have hcover : V ≤ iSup W := fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, ⟨hy, hxU ⟨y, hy⟩⟩⟩
  constructor
  · intro g₁ g₂ hg
    have hg' : g₁ • res M σ V = g₂ • res M σ V := hg
    apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf W V (fun x => homOfLE (hWV x)) hcover
    intro x
    apply (hU x (W x) (hWU x)).1
    change X.presheaf.map (homOfLE (hWV x)).op g₁ • res M σ (W x) =
      X.presheaf.map (homOfLE (hWV x)).op g₂ • res M σ (W x)
    rw [← smul_res, ← smul_res, hg']
  · intro s
    have hloc : ∀ x, ∃! g : Γ(X, W x), g • res M σ (W x) = M.presheaf.map (homOfLE (hWV x)).op s :=
      fun x => (Function.bijective_iff_existsUnique _).1 (hU x (W x) (hWU x)) _
    choose gx hgx hgx_uniq using hloc
    have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.obj W gx := by
      intro x y
      apply (hU x (W x ⊓ W y) (inf_le_left.trans (hWU x))).1
      change X.presheaf.map (Opens.infLELeft (W x) (W y)).op (gx x) • res M σ (W x ⊓ W y) =
        X.presheaf.map (Opens.infLERight (W x) (W y)).op (gx y) • res M σ (W x ⊓ W y)
      rw [← smul_res M σ (Opens.infLELeft (W x) (W y)), hgx x, ← smul_res M σ (Opens.infLERight
          (W x) (W y)),
        hgx y, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, ← op_comp, ← op_comp]
      rfl
    obtain ⟨g, hg, -⟩ : ∃! g : Γ(X, V), ∀ x, X.presheaf.map (homOfLE (hWV x)).op g = gx x :=
      TopCat.Sheaf.existsUnique_gluing' X.sheaf W V (fun x => homOfLE (hWV x)) hcover gx hcompat
    refine ⟨g, ?_⟩
    apply TopCat.Sheaf.eq_of_locally_eq' (abSheaf M) W V (fun x => homOfLE (hWV x)) hcover
    intro x
    change M.presheaf.map (homOfLE (hWV x)).op (g • res M σ V) = M.presheaf.map (homOfLE (hWV
        x)).op s
    rw [smul_res, ← hgx x]
    exact congrArg (· • res M σ (W x)) (hg x)

end FrameLocalSol

end Scheme_Modules_bijective_smul_of_forall_exists_bijective_smul
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_of_forall_exists_bijective_smul
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
theorem AlgebraicGeometry.Scheme.Modules.bijective_smul_of_forall_exists_bijective_smul
    {X : Scheme.{u}} (M : X.Modules) (σ : Γ(M, ⊤)) (V : X.Opens)
    (h : ∀ x ∈ V, ∃ U : X.Opens, x ∈ U ∧ ∀ W : X.Opens, W ≤ U →
      Function.Bijective fun g : Γ(X, W) => g • (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ
          : Γ(M, W))) :
    Function.Bijective fun g : Γ(X, V) => g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ :
        Γ(M, V)) :=
  FrameLocalSol.main M σ V h
end
end ProofImplementation

end FrameLocality

section IsFrameOn_of_iSup

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_of_iSup

universe u v

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace FrameL1Aux
variable {X : Scheme.{u}} {M : X.Modules}
theorem map_map {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (y : Γ(M, V₁)) :
    M.presheaf.map (homOfLE h₃₂).op (M.presheaf.map (homOfLE h₂₁).op y) =
      M.presheaf.map (homOfLE (h₃₂.trans h₂₁)).op y := by
  change (M.presheaf.map (homOfLE h₂₁).op ≫ M.presheaf.map (homOfLE h₃₂).op) y = _
  rw [← Functor.map_comp]; rfl

end FrameL1Aux

end Scheme_Modules_IsFrameOn_of_iSup
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_of_iSup
universe u v
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules FrameL1Aux in
theorem AlgebraicGeometry.Scheme.Modules.IsFrameOn.of_iSup
    {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {ι : Type v} {s : Γ(M, U)}
    (V : ι → X.Opens) (h : ∀ i, Scheme.Modules.IsFrameOn s (V i)) :
    Scheme.Modules.IsFrameOn s (⨆ i, V i) := by
  intro W hWU hWV
  let Wi : ι → X.Opens := fun i => W ⊓ V i
  have hcov : W ≤ ⨆ i, Wi i := by
    intro x hx
    have hx' : x ∈ (⨆ i, V i : X.Opens) := hWV hx
    rw [Opens.mem_iSup] at hx' ⊢
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, ⟨hx, hi⟩⟩
  let FM : TopCat.Sheaf Ab X.carrier := ⟨M.presheaf, M.isSheaf⟩
  set sW : Γ(M, W) := M.presheaf.map (homOfLE hWU).op s with hsW
  have key : ∀ i, Function.Bijective fun g : Γ(X, Wi i) =>
      g • (M.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op sW : Γ(M, Wi i)) := by
    intro i
    have := h i (W := Wi i) (inf_le_left.trans hWU) inf_le_right
    rw [hsW, map_map]
    exact this
  constructor
  · intro g g' hgg'
    simp only at hgg'
    apply X.sheaf.eq_of_locally_eq' Wi W (fun i => homOfLE inf_le_left) hcov
    intro i
    apply (key i).1
    change X.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op g • _ =
      X.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op g' • _
    rw [← M.map_smul, ← M.map_smul]
    exact congrArg _ hgg'
  · intro x
    have hloc : ∀ i, ∃! g : Γ(X, Wi i),
        g • (M.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op sW : Γ(M, Wi i)) =
          M.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op x :=
      fun i => (Function.bijective_iff_existsUnique _).1 (key i) _
    choose g hg hguniq using hloc
    have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 Wi g := by
      intro i j
      have hb := h i (W := Wi i ⊓ Wi j) ((inf_le_left.trans inf_le_left).trans hWU)
        (inf_le_left.trans inf_le_right)
      apply hb.1
      simp only
      have e1 : M.presheaf.map (homOfLE ((inf_le_left.trans inf_le_left).trans hWU)).op s =
          M.presheaf.map (homOfLE (inf_le_left : Wi i ⊓ Wi j ≤ Wi i)).op
            (M.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op sW) := by
        rw [hsW, map_map, map_map]
      have e2 : M.presheaf.map (homOfLE ((inf_le_left.trans inf_le_left).trans hWU)).op s =
          M.presheaf.map (homOfLE (inf_le_right : Wi i ⊓ Wi j ≤ Wi j)).op
            (M.presheaf.map (homOfLE (inf_le_left : Wi j ≤ W)).op sW) := by
        rw [hsW, map_map, map_map]
      conv_lhs => rw [e1]
      conv_rhs => rw [e2]
      change X.presheaf.map (homOfLE inf_le_left).op (g i) • _ =
        X.presheaf.map (homOfLE inf_le_right).op (g j) • _
      rw [← M.map_smul, ← M.map_smul, hg i, hg j, map_map, map_map]
    obtain ⟨G, hG, -⟩ := X.sheaf.existsUnique_gluing' Wi W (fun i => homOfLE inf_le_left) hcov g
      hcomp
    let G' : Γ(X, W) := G
    refine ⟨G', ?_⟩
    simp only
    apply FM.eq_of_locally_eq' Wi W (fun i => homOfLE inf_le_left) hcov
    intro i
    change M.presheaf.map (homOfLE inf_le_left).op (G' • sW) = M.presheaf.map (homOfLE
      inf_le_left).op x
    rw [M.map_smul]
    have : X.presheaf.map (homOfLE (inf_le_left : Wi i ≤ W)).op G' = g i := hG i
    rw [this, hg i]
end
end ProofImplementation

end IsFrameOn_of_iSup

section IsFrameOn_exists_isUnit_smul_eq

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_exists_isUnit_smul_eq

universe u v

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

end Scheme_Modules_IsFrameOn_exists_isUnit_smul_eq
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_IsFrameOn_exists_isUnit_smul_eq
universe u v
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.Modules.IsFrameOn.exists_isUnit_smul_eq
    {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} {s s' : Γ(M, U)} {V : X.Opens}
    (hs : Scheme.Modules.IsFrameOn s V) (hs' : Scheme.Modules.IsFrameOn s' V)
    {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) :
    ∃ u : Γ(X, W), IsUnit u ∧
      u • M.presheaf.map (homOfLE hWU).op s = M.presheaf.map (homOfLE hWU).op s' := by
  obtain ⟨u, hu⟩ := (hs hWU hWV).2 (M.presheaf.map (homOfLE hWU).op s')
  obtain ⟨w, hw⟩ := (hs' hWU hWV).2 (M.presheaf.map (homOfLE hWU).op s)
  refine ⟨u, ?_, hu⟩
  have h1 : (w * u) • M.presheaf.map (homOfLE hWU).op s =
      (1 : Γ(X, W)) • M.presheaf.map (homOfLE hWU).op s := by
    rw [mul_smul, one_smul]
    simp only at hu hw
    rw [hu, hw]
  have hwu : w * u = 1 := (hs hWU hWV).1 h1
  exact ⟨⟨u, w, (mul_comm u w).trans hwu, hwu⟩, rfl⟩
end
end ProofImplementation

end IsFrameOn_exists_isUnit_smul_eq

section isIso_of_isFrameOn_of_iSup_eq_top

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isIso_of_isFrameOn_of_iSup_eq_top

universe u v

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace N2P4

open AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {P Q : X.Modules}

theorem map_map (M : X.Modules) {V₁ V₂ V₃ : X.Opens} (h₂₁ : V₂ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (y : Γ(M,
  V₁)) :
    M.presheaf.map (homOfLE h₃₂).op (M.presheaf.map (homOfLE h₂₁).op y) =
      M.presheaf.map (homOfLE (h₃₂.trans h₂₁)).op y := by
  change (M.presheaf.map (homOfLE h₂₁).op ≫ M.presheaf.map (homOfLE h₃₂).op) y = _
  rw [← Functor.map_comp]; rfl

theorem app_map (μ : P ⟶ Q) {V W : X.Opens} (h : W ≤ V) (x : Γ(P, V)) :
    μ.app W (P.presheaf.map (homOfLE h).op x) = Q.presheaf.map (homOfLE h).op (μ.app V x) := by
  have := (μ.mapPresheaf).naturality (homOfLE h).op
  exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(P, V) → Γ(Q, W))) this) x

theorem app_injective_of_le (μ : P ⟶ Q) {V : X.Opens} (p : Γ(P, V)) (q : Γ(Q, V))
    (hp : IsFrameOn p V) (hq : IsFrameOn q V) (hμ : μ.app V p = q) {W : X.Opens} (hW : W ≤ V) :
    Function.Injective (μ.app W) := by
  intro x x' hxx'
  obtain ⟨g, rfl⟩ := (hp hW hW).2 x
  obtain ⟨g', rfl⟩ := (hp hW hW).2 x'
  simp only [Scheme.Modules.Hom.app_smul, app_map, hμ] at hxx'
  have := (hq hW hW).1 hxx'
  rw [this]

theorem isIso_of_frames (μ : P ⟶ Q) {ι : Type v} (𝒱 : ι → X.Opens) (hcov : ⨆ i, 𝒱 i = ⊤)
    (p : ∀ i, Γ(P, 𝒱 i)) (q : ∀ i, Γ(Q, 𝒱 i))
    (hp : ∀ i, IsFrameOn (p i) (𝒱 i)) (hq : ∀ i, IsFrameOn (q i) (𝒱 i))
    (hμ : ∀ i, μ.app (𝒱 i) (p i) = q i) : IsIso μ := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro W
  rw [ConcreteCategory.isIso_iff_bijective]
  let Wi : ι → X.Opens := fun i => W ⊓ 𝒱 i
  have hcovW : W ≤ ⨆ i, Wi i := by
    intro x hx
    have hx' : x ∈ (⨆ i, 𝒱 i : X.Opens) := by rw [hcov]; trivial
    rw [Opens.mem_iSup] at hx' ⊢
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, ⟨hx, hi⟩⟩
  let FP : TopCat.Sheaf Ab X.carrier := ⟨P.presheaf, P.isSheaf⟩
  let FQ : TopCat.Sheaf Ab X.carrier := ⟨Q.presheaf, Q.isSheaf⟩
  have hinjW : ∀ {W' : X.Opens} (i : ι), W' ≤ 𝒱 i → Function.Injective (μ.app W') :=
    fun i h => app_injective_of_le μ (p i) (q i) (hp i) (hq i) (hμ i) h
  constructor
  · intro x x' h
    apply FP.eq_of_locally_eq' Wi W (fun i => homOfLE inf_le_left) hcovW
    intro i
    apply hinjW i inf_le_right
    change μ.app (Wi i) (P.presheaf.map (homOfLE inf_le_left).op x) =
      μ.app (Wi i) (P.presheaf.map (homOfLE inf_le_left).op x')
    rw [app_map, app_map]
    exact congrArg _ h
  · intro y
    have hloc : ∀ i, ∃ x : Γ(P, Wi i), μ.app (Wi i) x = Q.presheaf.map (homOfLE inf_le_left).op y
      := by
      intro i
      obtain ⟨g, hg⟩ := (hq i (inf_le_right : Wi i ≤ 𝒱 i) inf_le_right).2
        (Q.presheaf.map (homOfLE inf_le_left).op y)
      refine ⟨g • P.presheaf.map (homOfLE (inf_le_right : Wi i ≤ 𝒱 i)).op (p i), ?_⟩
      rw [Scheme.Modules.Hom.app_smul, app_map, hμ i]
      exact hg
    choose x hx using hloc
    have hcomp : TopCat.Presheaf.IsCompatible FP.1 Wi x := by
      intro i j
      apply hinjW i (inf_le_left.trans inf_le_right)
      change μ.app (Wi i ⊓ Wi j) (P.presheaf.map (homOfLE inf_le_left).op (x i)) =
        μ.app (Wi i ⊓ Wi j) (P.presheaf.map (homOfLE inf_le_right).op (x j))
      rw [app_map, app_map, hx i, hx j, map_map, map_map]
    obtain ⟨s, hs, -⟩ := FP.existsUnique_gluing' Wi W (fun i => homOfLE inf_le_left) hcovW x hcomp
    refine ⟨show Γ(P, W) from s, ?_⟩
    apply FQ.eq_of_locally_eq' Wi W (fun i => homOfLE inf_le_left) hcovW
    intro i
    change Q.presheaf.map (homOfLE inf_le_left).op (μ.app W s) = Q.presheaf.map (homOfLE
      inf_le_left).op y
    rw [← app_map, ← hx i]
    exact congrArg _ (hs i)

end N2P4

end Scheme_Modules_isIso_of_isFrameOn_of_iSup_eq_top
end Proofs
end Sheaves
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Sheaves AlgebraicCurves.Geometry.Sheaves.Proofs AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_isIso_of_isFrameOn_of_iSup_eq_top
universe u v
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry in
theorem AlgebraicGeometry.Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top {X : Scheme.{u}}
  {P Q : X.Modules} (μ : P ⟶ Q) {ι : Type v} (𝒱 : ι → X.Opens) (hcov : ⨆ i, 𝒱 i = ⊤)
    (p : ∀ i, Γ(P, 𝒱 i)) (q : ∀ i, Γ(Q, 𝒱 i))
    (hp : ∀ i, Scheme.Modules.IsFrameOn (p i) (𝒱 i)) (hq : ∀ i, Scheme.Modules.IsFrameOn (q i) (𝒱
      i))
    (hμ : ∀ i, μ.app (𝒱 i) (p i) = q i) : IsIso μ :=
  N2P4.isIso_of_frames μ 𝒱 hcov p q hp hq hμ
end
end ProofImplementation

end isIso_of_isFrameOn_of_iSup_eq_top

end Src_DotTwoNeronPort158

section Src_DotTwoNeronPort236

noncomputable section

namespace AlgebraicGeometry.OModulePresheaf.Leray

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits

section FiberAffine

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}

end FiberAffine
end Leray
end OModulePresheaf
end AlgebraicGeometry
section
open AlgebraicGeometry AlgebraicGeometry.OModulePresheaf AlgebraicGeometry.OModulePresheaf.Leray
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
theorem AlgebraicGeometry.Scheme.OrderedAffineCover.fiberAffineOpen
    (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ]
    {W : V'.Opens} (hW : IsAffineOpen W) {U : Z.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (W ⊓ (Opens.map p.base).obj U) := by
  have hpb₁ := isPullback_opens_inf W ((Opens.map p.base).obj U)
  have hpb₂ := isPullback_morphismRestrict p U
  have hpb : IsPullback (V'.homOfLE (inf_le_left : W ⊓ (Opens.map p.base).obj U ≤ W))
      (V'.homOfLE inf_le_right ≫ (p ∣_ U)) (W.ι ≫ p) U.ι :=
    (hpb₁.flip.paste_horiz hpb₂).flip
  have : IsAffine (W : Scheme.{u}) := hW
  have : IsAffine (U : Scheme.{u}) := hU
  have haffSR : IsAffine (pullback ((W.ι ≫ p) ≫ πZ) (U.ι ≫ πZ)) := inferInstance
  have hcl : IsClosedImmersion (pullback.mapDesc (W.ι ≫ p) U.ι πZ) := inferInstance
  have : IsAffine (pullback (W.ι ≫ p) U.ι) :=
    isAffine_of_isAffineHom (pullback.mapDesc (W.ι ≫ p) U.ι πZ)
  exact .of_isIso hpb.isoPullback.hom
end
namespace AlgebraicGeometry
namespace OModulePresheaf
namespace Leray
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
section FiberAffine
variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}

def restrictToPreimage
    (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ]
    (K' : Scheme.OrderedAffineCover V') {U : Z.Opens} (hU : IsAffineOpen U) :
    Scheme.OrderedAffineCoverOf ((Opens.map p.base).obj U) where
  ι := K'.ι
  U := fun i => K'.U i ⊓ (Opens.map p.base).obj U
  isAffineOpen := fun i => Scheme.OrderedAffineCover.fiberAffineOpen p πZ (K'.isAffineOpen i) hU
  le := fun _ => inf_le_right
  iSup_eq := by rw [← iSup_inf_eq, K'.iSup_eq_top, top_inf_eq]

@[simp] theorem restrictToPreimage_U
    (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ]
    (K' : Scheme.OrderedAffineCover V') {U : Z.Opens} (hU : IsAffineOpen U) (i : K'.ι) :
    (restrictToPreimage p πZ K' hU).U i = K'.U i ⊓ (Opens.map p.base).obj U := rfl

end FiberAffine

section LerayDC

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

abbrev HIdx (a : ℕ) := K.Idx a

abbrev VIdx (b : ℕ) := K'.Idx b

abbrev biOpen (a b : ℕ)
    (σ : HIdx K a) (τ : VIdx K' b) : V'.Opens :=
  K'.inter τ ⊓ (Opens.map p.base).obj (K.inter σ)

abbrev BiIdx (a b : ℕ) : Type u :=
  HIdx K a × VIdx K' b

abbrev biC (a b : ℕ) : Type u :=
  ∀ στ : BiIdx K K' a b,
    (OModulePresheaf.unit (p ≫ πZ)).obj (biOpen p K K' a b στ.1 στ.2)

instance biC_abGrp (a b : ℕ) :
    AddCommGroup (biC p πZ K K' a b) :=
  inferInstanceAs (AddCommGroup (∀ στ : BiIdx K K' a b,
    (OModulePresheaf.unit (p ≫ πZ)).obj (biOpen p K K' a b στ.1 στ.2)))

instance biC_module (a b : ℕ) :
    Module R (biC p πZ K K' a b) :=
  inferInstanceAs (Module R (∀ στ : BiIdx K K' a b,
    (OModulePresheaf.unit (p ≫ πZ)).obj (biOpen p K K' a b στ.1 στ.2)))

def dH (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    biC p πZ K K' a b →ₗ[R] biC p πZ K K' (a + 1) b :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.pi fun στ => ∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((Scheme.OrderedAffineCoverOf.res (p ≫ πZ)
      (inf_le_inf_left _ ((Opens.map p.base).monotone
        (K.inter_le_inter_face στ.1 j)))).comp
      (LinearMap.proj (R := R) (⟨K.face στ.1 j, στ.2⟩ :
        BiIdx K K' a b)))

def dV (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    biC p πZ K K' a b →ₗ[R] biC p πZ K K' a (b + 1) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.pi fun στ => ∑ j : Fin (b + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((Scheme.OrderedAffineCoverOf.res (p ≫ πZ)
      (inf_le_inf_right _ (K'.inter_le_inter_face στ.2 j))).comp
      (LinearMap.proj (R := R) (⟨στ.1, K'.face στ.2 j⟩ :
        BiIdx K K' a b)))

theorem dH_apply (a b : ℕ) (f : biC p πZ K K' a b)
    (στ : BiIdx K K' (a + 1) b) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    dH p πZ K K' a b f στ
      = ∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Scheme.OrderedAffineCoverOf.res (p ≫ πZ)
            (inf_le_inf_left _ ((Opens.map p.base).monotone
              (K.inter_le_inter_face στ.1 j)))
            (f ⟨K.face στ.1 j, στ.2⟩) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  simp only [dH, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem dH_apply' (a b : ℕ) (f : biC p πZ K K' a b)
    (στ : BiIdx K K' (a + 1) b) :
    dH p πZ K K' a b f στ
      = ∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V'.presheaf.map (homOfLE (inf_le_inf_left (K'.inter στ.2)
            ((Opens.map p.base).monotone (K.inter_le_inter_face στ.1 j)))).op).hom
            (f ⟨K.face στ.1 j, στ.2⟩) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  simp only [dH, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem dV_apply (a b : ℕ) (f : biC p πZ K K' a b)
    (στ : BiIdx K K' a (b + 1)) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    dV p πZ K K' a b f στ
      = ∑ j : Fin (b + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Scheme.OrderedAffineCoverOf.res (p ≫ πZ)
            (inf_le_inf_right _ (K'.inter_le_inter_face στ.2 j))
            (f ⟨στ.1, K'.face στ.2 j⟩) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  simp only [dV, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem dV_apply' (a b : ℕ) (f : biC p πZ K K' a b)
    (στ : BiIdx K K' a (b + 1)) :
    dV p πZ K K' a b f στ
      = ∑ j : Fin (b + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V'.presheaf.map (homOfLE (inf_le_inf_right
            ((Opens.map p.base).obj (K.inter στ.1))
            (K'.inter_le_inter_face στ.2 j))).op).hom
            (f ⟨στ.1, K'.face στ.2 j⟩) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  simp only [dV, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

theorem biC_subsingleton (a b : ℕ)
    (h : max (Fintype.card K.ι) (Fintype.card K'.ι) ≤ a
          ∨ max (Fintype.card K.ι) (Fintype.card K'.ι) ≤ b) :
    Subsingleton (biC p πZ K K' a b) := by
  have hempty : IsEmpty (BiIdx K K' a b) := by
    rcases h with ha | hb
    · exact ⟨fun στ => absurd
        (Fintype.card_fin (a + 1) ▸ Fintype.card_le_of_injective στ.1.1 στ.1.2.injective)
        (by omega)⟩
    · exact ⟨fun στ => absurd
        (Fintype.card_fin (b + 1) ▸ Fintype.card_le_of_injective στ.2.1 στ.2.2.injective)
        (by omega)⟩
  exact ⟨fun f g => funext fun στ => (hempty.false στ).elim⟩

end LerayDC

section RelAlt

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K' : Scheme.OrderedAffineCover V')

abbrev relAltC (U : Z.Opens) (b : ℕ) : Type u :=
  ∀ τ : K'.Idx b,
    (OModulePresheaf.unit (p ≫ πZ)).obj (K'.inter τ ⊓ (Opens.map p.base).obj U)

def relAltd (U : Z.Opens) (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAltC p πZ K' U b →ₗ[R] relAltC p πZ K' U (b + 1) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.pi fun τ => ∑ j : Fin (b + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((Scheme.OrderedAffineCoverOf.res (p ≫ πZ)
      (inf_le_inf_right _ (K'.inter_le_inter_face τ j))).comp
      (LinearMap.proj (R := R) (K'.face τ j)))

theorem relAltd_apply' (U : Z.Opens) (b : ℕ)
    (f : relAltC p πZ K' U b) (τ : K'.Idx (b + 1)) :
    relAltd p πZ K' U b f τ
      = ∑ j : Fin (b + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U)
            (K'.inter_le_inter_face τ j))).op).hom
            (f (K'.face τ j)) := by
  simp only [relAltd, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

def relAltHB (U : Z.Opens) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (b : ℕ) → Submodule R (LinearMap.ker (relAltd p πZ K' U b)) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  fun b => match b with
  | 0 => ⊥
  | b' + 1 => (LinearMap.range (relAltd p πZ K' U b')).comap
      (LinearMap.ker (relAltd p πZ K' U (b' + 1))).subtype

abbrev relAltH (U : Z.Opens) (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    Type u :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.ker (relAltd p πZ K' U b) ⧸ relAltHB p πZ K' U b

def pushOpen (U : Z.Opens) : OModulePresheaf (p ≫ πZ) where
  obj W := Γ(V', W ⊓ (Opens.map p.base).obj U)
  addCommGroup _ := inferInstance
  module W := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ) _
  moduleSections W := Module.compHom _
    (V'.presheaf.map (homOfLE (inf_le_left : W ⊓ (Opens.map p.base).obj U ≤ W)).op).hom
  isScalarTower W := by
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ) W
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ) (W ⊓ (Opens.map p.base).obj U)
    let : Module Γ(V', W) Γ(V', W ⊓ (Opens.map p.base).obj U) := Module.compHom _
      (V'.presheaf.map (homOfLE (inf_le_left : W ⊓ (Opens.map p.base).obj U ≤ W)).op).hom
    refine ⟨fun r a x => ?_⟩
    change (V'.presheaf.map (homOfLE (inf_le_left (b := (Opens.map p.base).obj U))).op).hom
          ((V'.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
            ((p ≫ πZ).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) * a) * x
      = (V'.presheaf.map (homOfLE (le_top : W ⊓ (Opens.map p.base).obj U ≤ ⊤)).op).hom
            ((p ≫ πZ).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))
          * ((V'.presheaf.map (homOfLE inf_le_left).op).hom a * x)
    rw [map_mul, ← mul_assoc, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp]
  res h := Scheme.OrderedAffineCoverOf.res (p ≫ πZ) (inf_le_inf_right _ h)
  res_smul {W W'} h a x := by
    change (V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U) h)).op).hom
          ((V'.presheaf.map (homOfLE inf_le_left).op).hom a * x)
      = (V'.presheaf.map (homOfLE inf_le_left).op).hom ((V'.presheaf.map (homOfLE h).op).hom a)
          * (V'.presheaf.map (homOfLE (inf_le_inf_right _ h)).op).hom x
    rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp, homOfLE_comp, homOfLE_comp]
  res_refl W := (OModulePresheaf.unit (p ≫ πZ)).res_refl _
  res_comp h h' := (OModulePresheaf.unit (p ≫ πZ)).res_comp _ _

theorem relAltd_eq_d (U : Z.Opens) (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAltd p πZ K' U b
      = OModulePresheaf.d (pushOpen p πZ U) K' b := rfl

def pullOpen (W : V'.Opens) : OModulePresheaf πZ where
  obj U := Γ(V', W ⊓ (Opens.map p.base).obj U)
  addCommGroup _ := inferInstance
  module U := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ) _
  moduleSections U := Module.compHom _
    (p.appLE U (W ⊓ (Opens.map p.base).obj U) inf_le_right).hom
  isScalarTower U := by
    let := Scheme.OrderedAffineCoverOf.moduleSections πZ U
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ) (W ⊓ (Opens.map p.base).obj U)
    let : Module Γ(Z, U) Γ(V', W ⊓ (Opens.map p.base).obj U) :=
      Module.compHom _ (p.appLE U (W ⊓ (Opens.map p.base).obj U) inf_le_right).hom
    refine ⟨fun r a x => ?_⟩
    change (p.appLE U (W ⊓ (Opens.map p.base).obj U) inf_le_right).hom
          ((Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
            ((πZ.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) * a) * x
      = (V'.presheaf.map (homOfLE (le_top : W ⊓ (Opens.map p.base).obj U ≤ ⊤)).op).hom
            (((p ≫ πZ).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))
          * ((p.appLE U (W ⊓ (Opens.map p.base).obj U) inf_le_right).hom a * x)
    rw [map_mul, ← mul_assoc]
    congr 2
    erw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    rfl
  res h := Scheme.OrderedAffineCoverOf.res (p ≫ πZ) (inf_le_inf_left W ((Opens.map
    p.base).monotone h))
  res_smul {U U'} h a x := by
    change (V'.presheaf.map (homOfLE (inf_le_inf_left W ((Opens.map p.base).monotone h))).op).hom
          ((p.appLE U' (W ⊓ (Opens.map p.base).obj U') inf_le_right).hom a * x)
      = (p.appLE U (W ⊓ (Opens.map p.base).obj U) inf_le_right).hom
            ((Z.presheaf.map (homOfLE h).op).hom a)
          * (V'.presheaf.map (homOfLE (inf_le_inf_left W ((Opens.map p.base).monotone h))).op).hom x
    rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply (f := Z.presheaf.map _),
      Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  res_refl U := (OModulePresheaf.unit (p ≫ πZ)).res_refl _
  res_comp h h' := (OModulePresheaf.unit (p ≫ πZ)).res_comp _ _

instance relAltC_modΓ (U : Z.Opens) (b : ℕ) :
    Module Γ(Z, U) (relAltC p πZ K' U b) :=
  @Pi.module _ _ _ _ _ fun τ => (pullOpen p πZ (K'.inter τ)).moduleSections U

theorem relAltd_Γsmul (U : Z.Opens) (b : ℕ) (a : Γ(Z, U))
    (f : relAltC p πZ K' U b) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAltd p πZ K' U b (a • f) = a • relAltd p πZ K' U b f := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  have hstep : ∀ (W₁ W₂ : V'.Opens) (h : W₁ ≤ W₂)
      (e₁ : W₁ ⊓ (Opens.map p.base).obj U ≤ p ⁻¹ᵁ U)
      (e₂ : W₂ ⊓ (Opens.map p.base).obj U ≤ p ⁻¹ᵁ U)
      (x : Γ(V', W₂ ⊓ (Opens.map p.base).obj U)),
      (V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U) h)).op).hom
          ((p.appLE U (W₂ ⊓ (Opens.map p.base).obj U) e₂).hom a * x)
        = (p.appLE U (W₁ ⊓ (Opens.map p.base).obj U) e₁).hom a
          * (V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U) h)).op).hom x :=
    fun _ _ _ _ _ _ => by rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  funext τ
  refine (relAltd_apply' p πZ K' U b (a • f) τ).trans
    ((Finset.sum_congr rfl fun (j : Fin (b + 2)) _ =>
      (congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·)
        (hstep (K'.inter τ) (K'.inter (K'.face τ j))
          (K'.inter_le_inter_face τ j) inf_le_right inf_le_right
          (f (K'.face τ j)))).trans (mul_smul_comm _ _ _).symm).trans ?_)
  rw [← Finset.mul_sum, ← relAltd_apply' p πZ K' U b f τ]
  rfl

instance relAltC_scalarTower (U : Z.Opens) (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections πZ U
    IsScalarTower R Γ(Z, U) (relAltC p πZ K' U b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections πZ U
  exact ⟨fun r a f => funext fun τ =>
    ((pullOpen p πZ (K'.inter τ)).isScalarTower U).smul_assoc
      r a (f τ)⟩

instance ker_relAltd_smul (U : Z.Opens) (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    SMul Γ(Z, U) ↥(LinearMap.ker (relAltd p πZ K' U b)) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  ⟨fun a x => ⟨a • x.1, LinearMap.mem_ker.mpr <| by
    rw [relAltd_Γsmul, LinearMap.mem_ker.mp x.2, smul_zero]⟩⟩

instance ker_relAltd_modΓ (U : Z.Opens) (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    Module Γ(Z, U) ↥(LinearMap.ker (relAltd p πZ K' U b)) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  Function.Injective.module Γ(Z, U) ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
    Subtype.val_injective (fun _ _ => rfl)

theorem relAltHB_Γsmul (U : Z.Opens) (b : ℕ) (a : Γ(Z, U))
    (x : letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
      ↥(LinearMap.ker (relAltd p πZ K' U b)))
    (hx : x ∈ relAltHB p πZ K' U b) :
    a • x ∈ relAltHB p πZ K' U b := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  rcases b with _ | b'
  · exact (Submodule.mem_bot R).mpr (by rw [(Submodule.mem_bot R).mp hx, smul_zero])
  · obtain ⟨y, hy⟩ := hx
    exact ⟨a • y, (relAltd_Γsmul p πZ K' U b' a y).trans
      (congrArg (a • ·) hy)⟩

instance relAltH_smul (U : Z.Opens) (b : ℕ) :
    SMul Γ(Z, U) (relAltH p πZ K' U b) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  ⟨fun a => Quotient.map' (a • ·) fun x y h => (Submodule.quotientRel_def _).mpr <| by
    change a • x - a • y ∈ _
    rw [show a • x - a • y = a • (x - y) from Subtype.ext (smul_sub a x.1 y.1).symm]
    exact relAltHB_Γsmul p πZ K' U b a (x - y)
      ((Submodule.quotientRel_def _).mp h)⟩

instance relAltH_modΓ (U : Z.Opens) (b : ℕ) :
    Module Γ(Z, U) (relAltH p πZ K' U b) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  Function.Surjective.module Γ(Z, U)
    ⟨⟨Submodule.Quotient.mk, rfl⟩, fun _ _ => rfl⟩
    (Submodule.Quotient.mk_surjective _) (fun _ _ => rfl)

instance relAltH_scalarTower (U : Z.Opens) (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections πZ U
    IsScalarTower R Γ(Z, U) (relAltH p πZ K' U b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections πZ U
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine ⟨fun r a => Quotient.ind' fun x => congrArg Submodule.Quotient.mk
    (Subtype.ext ?_)⟩
  exact (relAltC_scalarTower p πZ K' U b).smul_assoc r a x.1

def relRes {U U' : Z.Opens} (h : U ≤ U') (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAltC p πZ K' U' b →ₗ[R] relAltC p πZ K' U b :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearMap.pi fun τ => (Scheme.OrderedAffineCoverOf.res (p ≫ πZ)
    (inf_le_inf_left (K'.inter τ) ((Opens.map p.base).monotone h))).comp (LinearMap.proj τ)

theorem relRes_apply {U U' : Z.Opens} (h : U ≤ U') (b : ℕ) (f : relAltC p πZ K' U' b) (τ : K'.Idx
    b) :
    relRes p πZ K' h b f τ
      = (V'.presheaf.map (homOfLE (inf_le_inf_left (K'.inter τ) ((Opens.map p.base).monotone
        h))).op).hom
          (f τ) := rfl

theorem relRes_comm {U U' : Z.Opens} (h : U ≤ U') (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relRes p πZ K' h (b + 1) ∘ₗ relAltd p πZ K' U' b = relAltd p πZ K' U b ∘ₗ relRes p πZ K' h b
      := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine LinearMap.ext fun f => funext fun τ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, relRes_apply, relAltd_apply', relAltd_apply',
    map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, relRes_apply]
  congr 1
  have hmaps :
      V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U')
        (K'.inter_le_inter_face τ j))).op ≫
        V'.presheaf.map (homOfLE (inf_le_inf_left (K'.inter τ)
          ((Opens.map p.base).monotone h))).op =
      V'.presheaf.map (homOfLE (inf_le_inf_left (K'.inter (K'.face τ j))
        ((Opens.map p.base).monotone h))).op ≫
        V'.presheaf.map (homOfLE (inf_le_inf_right ((Opens.map p.base).obj U)
          (K'.inter_le_inter_face τ j))).op :=
    (V'.presheaf.map_comp _ _).symm.trans
      ((congrArg V'.presheaf.map (Subsingleton.elim _ _)).trans
        (V'.presheaf.map_comp _ _))
  exact ConcreteCategory.congr_hom hmaps (f (K'.face τ j))

def relResKer {U U' : Z.Opens} (h : U ≤ U') (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    LinearMap.ker (relAltd p πZ K' U' b) →ₗ[R] LinearMap.ker (relAltd p πZ K' U b) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  (relRes p πZ K' h b).restrict fun f hf => LinearMap.mem_ker.mpr <| by
    rw [← LinearMap.comp_apply, ← relRes_comm, LinearMap.comp_apply, LinearMap.mem_ker.mp hf,
      map_zero]

theorem relResKer_coe {U U' : Z.Opens} (h : U ≤ U') (b : ℕ)
    (x : letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ); ↥(LinearMap.ker (relAltd p
      πZ K' U' b))) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (relResKer p πZ K' h b x : relAltC p πZ K' U b) = relRes p πZ K' h b x := rfl

theorem relAltHB_res_le {U U' : Z.Opens} (h : U ≤ U') (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAltHB p πZ K' U' b
      ≤ (relAltHB p πZ K' U b).comap
          (relResKer p πZ K' h b) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  rcases b with _ | b'
  · exact bot_le
  · rintro x ⟨y, hy⟩
    exact ⟨relRes p πZ K' h b' y,
      (LinearMap.congr_fun (relRes_comm p πZ K' h b') y).symm.trans
        (congrArg (relRes p πZ K' h (b' + 1)) hy)⟩

def relHPresheaf (b : ℕ) : OModulePresheaf πZ where
  obj U := relAltH p πZ K' U b
  addCommGroup _ :=
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    inferInstance
  module U :=
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    inferInstance
  moduleSections U := relAltH_modΓ p πZ K' U b
  isScalarTower U := relAltH_scalarTower p πZ K' U b
  res {U U'} h :=
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    Submodule.mapQ _ _ (relResKer p πZ K' h b) (relAltHB_res_le p πZ K' h b)
  res_smul {U U'} h a z := by
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    induction z using Quotient.inductionOn' with | _ x => ?_
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun τ =>
      (pullOpen p πZ (K'.inter τ)).res_smul h a (x.1 τ)))
  res_refl U := by
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    refine LinearMap.ext fun z => z.inductionOn' fun x =>
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun τ => ?_))
    exact LinearMap.congr_fun ((OModulePresheaf.unit (p ≫ πZ)).res_refl _) (x.1 τ)
  res_comp {U U' U''} h h' := by
    let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    refine LinearMap.ext fun z => z.inductionOn' fun x =>
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun τ => ?_))
    exact LinearMap.congr_fun ((OModulePresheaf.unit (p ≫ πZ)).res_comp
      (inf_le_inf_left _ ((Opens.map p.base).monotone h))
      (inf_le_inf_left _ ((Opens.map p.base).monotone h'))) (x.1 τ)

end RelAlt

section E2Iso

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

def biC_uncurry (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    biC p πZ K K' a b ≃ₗ[R]
      ∀ σ : K.Idx a,
        relAltC p πZ K' (K.inter σ) b :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun f σ τ => f (σ, τ)
    invFun := fun g στ => g στ.1 στ.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem dV_uncurry (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    ∀ x σ, biC_uncurry p πZ K K' a (b + 1)
        (dV p πZ K K' a b x) σ
      = relAltd p πZ K' (K.inter σ) b
          (biC_uncurry p πZ K K' a b x σ) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro x σ; funext τ
  simp only [biC_uncurry, dV, relAltd,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun d _ => rfl

def biC_uncurry' (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    biC p πZ K K' a b ≃ₗ[R]
      ∀ τ : K'.Idx b,
        OModulePresheaf.cochain (pullOpen p πZ (K'.inter τ))
          K a :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun f τ σ => f (σ, τ)
    invFun := fun g στ => g στ.2 στ.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem dH_uncurry (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    ∀ x τ, biC_uncurry' p πZ K K' (a + 1) b
        (dH p πZ K K' a b x) τ
      = OModulePresheaf.d (pullOpen p πZ (K'.inter τ))
          K a (biC_uncurry' p πZ K K' a b x τ) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  intro x τ; funext σ
  change dH p πZ K K' a b x (σ, τ) =
    OModulePresheaf.d (pullOpen p πZ (K'.inter τ)) K a (fun σ => x (σ, τ)) σ
  erw [dH_apply, OModulePresheaf.d_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

end E2Iso

end AlgebraicGeometry.OModulePresheaf.Leray

end

end Src_DotTwoNeronPort236

section Src_DotTwoTamePort034

local instance s2li_finPres {R : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Algebra.FinitePresentation R S] : Module.FinitePresentation R S :=
  Module.FinitePresentation.of_finite_of_finitePresentation R S

open TensorProduct

universe u

@[simp]
lemma AlgHom.equalizerCompRightEquiv_symm_apply (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] {E F : Type*} (σ τ : E → F) (x : Function.Coequalizer σ τ → S) (i : F) :
    ((equalizerCompRightEquiv R S σ τ).symm x).val i = x (.mk _ _ i) :=
  rfl

@[simp]
lemma AlgHom.equalizerCompRightEquiv_apply (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] {E F : Type*} (σ τ : E → F) (x : equalizer (compRight R S σ) (compRight R S τ))
    (i : F) :
    (AlgHom.equalizerCompRightEquiv R S σ τ) x (Function.Coequalizer.mk σ τ i) =
      x.val i :=
  rfl

abbrev FiniteS2 (α : Sort*) : Prop := Finite α

namespace RingHom

variable (P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)

variable {P} in
lemma OfLocalizationSpan.pi (hP : OfLocalizationSpan P)
    (hPi : RespectsIso P)
    {ι : Type u} [FiniteS2 ι]
    (R : ι → Type u) (S : ι → Type u) [∀ i, CommRing (R i)]
    [∀ i, CommRing (S i)] (f : ∀ i, R i →+* S i)
    (hf : ∀ i, P (f i)) :
    P (RingHom.pi <| fun i ↦ (f i).comp <| Pi.evalRingHom R i) := by
  classical
  have := Ideal.span_single_eq_top R
  apply hP.ofIsLocalization hPi _ _ this
  rintro ⟨r, i, rfl⟩
  let i₁ : Algebra (∀ i, R i) (R i) := (Pi.evalRingHom R i).toAlgebra
  let i₂ : Algebra (∀ i, S i) (S i) := (Pi.evalRingHom S i).toAlgebra
  refine ⟨R i, S i, inferInstance, inferInstance, i₁, i₂, ?_, ?_, f i, ?_, hf i⟩
  · refine IsLocalization.away_of_isIdempotentElem ?_ (RingHom.ker_evalRingHom _ _)
      ((Pi.evalRingHom R i).surjective)
    exact (IsIdempotentElem.one (M := R i)).map (MulHom.single (α := R) i)
  · have : (RingHom.pi fun i ↦ (f i).comp <| Pi.evalRingHom R i)
        (Pi.single i 1) = Pi.single i 1 := by
      ext j
      simp only [Pi.single, RingHom.pi_apply, coe_comp, Function.comp_apply, Pi.evalRingHom_apply,
        Function.update, Pi.zero_apply]
      by_cases h : j = i
      · subst h
        simp only [dite_true, map_one]
      · simp only [dite_eq_right h, map_zero]
    change IsLocalization.Away
      ((RingHom.pi fun i ↦ (f i).comp <| Pi.evalRingHom R i) (Pi.single i 1)) (S i)
    rw [this]
    refine IsLocalization.away_of_isIdempotentElem ?_ (RingHom.ker_evalRingHom _ _)
      ((Pi.evalRingHom S i).surjective)
    exact (IsIdempotentElem.one (M := S i)).map (MulHom.single (α := S) i)
  · ext j x
    simp [RingHom.algebraMap_toAlgebra]

end RingHom

section
open RingHom
variable (P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)
lemma Pi.algebraMap_instAlgebraForall_apply {ι : Type*} (A : ι → Type*)
    [∀ i, Semiring (A i)] (S : ι → Type*) [∀ i, CommSemiring (S i)]
    [∀ i, Algebra (S i) (A i)] (x : ∀ i, S i) :
    algebraMap (∀ i, S i) (∀ i, A i) x = fun i ↦ algebraMap (S i) (A i) (x i) :=
  rfl

end

namespace RingHom
variable (P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)

instance (R M N : Type*) [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module.Flat R M] [Module.Flat R N] :
    Module.Flat R (M × N) := by
  refine ⟨fun P _ _ _ Q _ ↦ ?_⟩
  have heq :
      LinearMap.rTensor (M × N) Q.subtype =
        (TensorProduct.prodRight _ _ _ _ _).symm.toLinearMap ∘ₗ
          LinearMap.prodMap (Q.subtype.rTensor M) (Q.subtype.rTensor N) ∘ₗ
          (TensorProduct.prodRight _ _ _ _ _).toLinearMap := by
    apply TensorProduct.ext'
    intro x yz
    apply (TensorProduct.prodRight R R P M N).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.rTensor_tmul, TensorProduct.prodRight_tmul, LinearMap.prodMap_apply]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, EmbeddingLike.comp_injective,
    EquivLike.injective_comp, heq]
  apply Function.Injective.prodMap <;>
    exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective

instance {ι : Type*} (R : Type*) [CommRing R] [FiniteS2 ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Flat R (M i)] :
    Module.Flat R (∀ i, M i) := by
  refine Module.pi_induction' (ι := ι) R (motive := fun N _ _ ↦ Module.Flat R N)
    (motive' := fun N _ _ ↦ Module.Flat R N)
      ?_ ?_ ?_ ?_ M inferInstance
  · intro N N' _ _ _ _ e _
    exact Module.Flat.of_linearEquiv e.symm
  · intro N N' _ _ _ _ e _
    exact Module.Flat.of_linearEquiv e.symm
  · infer_instance
  · intros
    infer_instance

lemma CodescendsAlong.of_forall_flat {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (hPi : RespectsIso P) (hPl : OfLocalizationSpan P) (hP : CodescendsAlong P FaithfullyFlat)
    {ι : Type u} (T : ι → Type u) [∀ i, CommRing (T i)]
    [∀ i, Algebra R (T i)] [∀ i, Module.Flat R (T i)]
    (ho : ∀ i, IsOpen <| Set.range <| PrimeSpectrum.comap (algebraMap R (T i)))
    (hunion : ⋃ i, Set.range (PrimeSpectrum.comap (algebraMap R (T i))) = Set.univ)
    (H : ∀ i, P (algebraMap (T i) (T i ⊗[R] S))) :
    P (algebraMap R S) := by
  classical
  let U (i : ι) : Set (PrimeSpectrum R) :=
    Set.range <| PrimeSpectrum.comap (algebraMap R (T i))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun p ↦ ho _) (hunion ▸ le_rfl)
  let A : Type u := ∀ (p : t), T p.1
  have : Module.FaithfullyFlat R A := by
    apply Module.FaithfullyFlat.of_comap_surjective
    intro p
    obtain ⟨i, hi, q, rfl⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
    use (PrimeSpectrum.comap <| Pi.evalRingHom (fun p : t ↦ T p.1) ⟨i, hi⟩) q
    rfl
  apply hP.algebraMap_tensorProduct (R := R) (S := A) (T := S)
  · rwa [faithfullyFlat_algebraMap_iff]
  · let e : A ⊗[R] S ≃ₐ[R] ∀ i : t, T i.val ⊗[R] S :=
      (Algebra.TensorProduct.comm ..).trans <|
        (Algebra.TensorProduct.piRight R R S (fun i : t ↦ T i)).trans <|
          .piCongrRight fun i ↦ Algebra.TensorProduct.comm ..
    have : algebraMap A (A ⊗[R] S) = e.symm.toRingHom.comp
        (algebraMap A <| ∀ p : t, T p.1 ⊗[R] S) := by
      ext i x
      apply e.injective
      change e ((algebraMap A (A ⊗[R] S)) (Pi.single i x)) =
        e (e.symm ((algebraMap A (∀ p : t, T p.1 ⊗[R] S)) (Pi.single i x)))
      rw [e.apply_symm_apply]
      ext j
      rw [Pi.algebraMap_instAlgebraForall_apply]
      change
        (Algebra.TensorProduct.comm R S (T j.val))
          (((Algebra.TensorProduct.piRight R R S (fun k : t ↦ T k.val))
            ((Algebra.TensorProduct.comm R A S)
              ((algebraMap A (A ⊗[R] S)) (Pi.single i x)))) j) =
          (algebraMap (T j.val) (T j.val ⊗[R] S))
            ((Pi.single i x : ∀ k : t, T k.val) j)
      simp only [Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply, Algebra.TensorProduct.comm_tmul]
      exact (congrArg
        (fun z : ∀ k : t, S ⊗[R] T k.val =>
          (Algebra.TensorProduct.comm R S (T j.val)) (z j))
        (Algebra.TensorProduct.piRight_tmul R R S
          (fun k : t => T k.val) (1 : S)
          (Pi.single i x : ∀ k : t, T k.val))).trans
        (Algebra.TensorProduct.comm_tmul R (1 : S)
          ((Pi.single i x : ∀ k : t, T k.val) j))
    rw [this]
    apply hPi.1
    exact hPl.pi hPi _ _ _ (fun i ↦ H i.1)

lemma CodescendsAlong.of_forall_exists_flat {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (hPi : RespectsIso P) (hPl : OfLocalizationSpan P)
    (hP : CodescendsAlong P FaithfullyFlat)
    (H : ∀ (p : PrimeSpectrum R), ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R T)) ∧ Module.Flat R T ∧
      IsOpen (Set.range <| PrimeSpectrum.comap (algebraMap R T)) ∧
      P (algebraMap T (T ⊗[R] S))) :
    P (algebraMap R S) := by
  choose T h1 h2 hmem _ ho hT using H
  exact hP.of_forall_flat _ hPi hPl T ho (Set.iUnion_eq_univ_iff.mpr fun p ↦ ⟨p, hmem p⟩) hT

open AlgebraicGeometry CategoryTheory Limits in
lemma PrimeSpectrum.range_comap_tensorProduct (R S T : Type u) [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] :
    Set.range (PrimeSpectrum.comap <| algebraMap S (S ⊗[R] T)) =
      (PrimeSpectrum.comap (algebraMap R S)) ⁻¹'
        (Set.range <| PrimeSpectrum.comap (algebraMap R T)) := by
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    use PrimeSpectrum.comap Algebra.TensorProduct.includeRight.toRingHom p
    have : (algebraMap S (S ⊗[R] T)).comp (algebraMap R S) =
        Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap R T) :=
      (IsScalarTower.algebraMap_eq R S (S ⊗[R] T)).symm.trans
        Algebra.TensorProduct.includeRight.comp_algebraMap.symm
    exact (congrArg (fun zq => PrimeSpectrum.comap zq p) this).symm
  · rintro ⟨q, hp⟩
    obtain ⟨z, hz⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (X := Spec <| .of S) (Y := Spec <| .of T) (S := Spec <| .of R)
        (f := Spec.map <| CommRingCat.ofHom (algebraMap R S))
        (g := Spec.map <| CommRingCat.ofHom (algebraMap R T)) p q hp.symm
    let e : CategoryTheory.Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) ≅ Spec (.of <| S ⊗[R] T) :=
      pullbackSpecIso R S T
    use e.hom.base z
    rw [← hz.1, ← pullbackSpecIso_hom_fst]
    rfl

lemma CodescendsAlong.algHom_of_forall_exists_flat {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (hPi : RespectsIso P) (hPl : OfLocalizationSpan P)
    (hP : CodescendsAlong P FaithfullyFlat)
    (f : A →ₐ[R] B)
    (H : ∀ (p : PrimeSpectrum R), ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R T)) ∧ Module.Flat R T ∧
      IsOpen (Set.range <| PrimeSpectrum.comap (algebraMap R T)) ∧
      P (Algebra.TensorProduct.map (.id T T) f).toRingHom) :
    P f.toRingHom := by
  algebraize [f.toRingHom]
  apply hP.of_forall_exists_flat _ hPi hPl
  intro p
  obtain ⟨T, _, _, ⟨q, hq⟩, hflat, ho, hp⟩ :=
    H (PrimeSpectrum.comap (algebraMap R A) p)
  have heq : Set.range (PrimeSpectrum.comap (algebraMap A (A ⊗[R] T))) =
      (PrimeSpectrum.comap (algebraMap R A)) ⁻¹'
        (Set.range <| PrimeSpectrum.comap (algebraMap R T)) :=
    PrimeSpectrum.range_comap_tensorProduct R A T
  let e : T ⊗[R] B ≃ₐ[R] (A ⊗[R] T) ⊗[A] B :=
    .trans ((Algebra.TensorProduct.comm _ _ _).restrictScalars R)
      (.trans
        ((Algebra.TensorProduct.cancelBaseChange R A A B T).symm.restrictScalars R)
        ((Algebra.TensorProduct.comm _ _ _).restrictScalars R))
  have hdiag' :
    IsScalarTower.toAlgHom R (A ⊗[R] T) ((A ⊗[R] T) ⊗[A] B) =
      (AlgHom.comp e.toAlgHom
        ((Algebra.TensorProduct.map (AlgHom.id T T) f).restrictScalars R)).comp
        (Algebra.TensorProduct.comm _ _ _).toAlgHom := by
    ext a
    · suffices h : (a ⊗ₜ[R] (1 : T)) ⊗ₜ[A] (1 : B) = (1 ⊗ₜ[R] 1) ⊗ₜ[A] f a by
        simp [e, h]
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra, smul_eq_mul, mul_one,
        AlgHom.toRingHom_eq_coe, coe_coe]
    · simp [e]
  replace hdiag' := (congrArg (fun zq => zq.toRingHom) hdiag')
  simp only [AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom, AlgHom.comp_toRingHom] at hdiag'
  refine ⟨A ⊗[R] T, inferInstance, inferInstance, ?_, inferInstance, ?_, ?_⟩
  · rw [heq]
    use q
  · rw [heq]
    exact ho.preimage (PrimeSpectrum.continuous_comap _)
  · rw [hdiag']
    exact hPi.2 _ (Algebra.TensorProduct.comm R A T).toRingEquiv (hPi.1 _ _ hp)

end RingHom

section

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B]

def AlgHom.IsSplit (f : A →ₐ[R] B) : Prop :=
  ∃ (n m : ℕ) (eA : A ≃ₐ[R] (Fin n → R)) (eB : B ≃ₐ[R] (Fin m → R))
    (σ : Fin m → Fin n),
    f = eB.symm.toAlgHom.comp ((AlgHom.compRight R R σ).comp eA)

lemma AlgHom.IsSplit.mk (f : A →ₐ[R] B) {E F : Type*} [FiniteS2 E] [FiniteS2 F]
    (eA : A ≃ₐ[R] (E → R)) (eB : B ≃ₐ[R] (F → R)) (σ : F → E)
    (h : eB.toAlgHom.comp f = (AlgHom.compRight R R σ).comp eA.toAlgHom) :
    f.IsSplit := by
  cases nonempty_fintype E
  cases nonempty_fintype F
  let eE := Fintype.equivFin E
  let eF := Fintype.equivFin F
  refine ⟨Fintype.card E, Fintype.card F, eA.trans ?_, eB.trans ?_, eE ∘ σ ∘ eF.symm, ?_⟩
  · exact AlgEquiv.piCongrLeft R (fun _ ↦ R) eE
  · exact AlgEquiv.piCongrLeft R (fun _ ↦ R) eF
  · ext x
    apply eB.injective
    have := DFunLike.congr_fun h x
    simp only [coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply] at this
    ext i
    simp [this, AlgHom.compRight]

lemma AlgHom.compRight_apply' {E F : Type*} (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (σ : E → F) (x : F → S) :
    AlgHom.compRight R S σ x = fun i ↦ x (σ i) :=
  rfl

variable (S) in
lemma AlgHom.IsSplit.tensorProductMap {f : A →ₐ[R] B} (hf : f.IsSplit) :
    (Algebra.TensorProduct.map (.id S S) f).IsSplit := by
  obtain ⟨n, m, eA, eB, σ, hf⟩ := hf
  refine AlgHom.IsSplit.mk (E := Fin n) (F := Fin m) _
    ((Algebra.TensorProduct.congr .refl eA).trans (Algebra.TensorProduct.piScalarRight ..))
    ((Algebra.TensorProduct.congr .refl eB).trans (Algebra.TensorProduct.piScalarRight ..)) σ ?_
  ext a
  simp [hf]

variable (S) in
lemma AlgHom.IsSplit.iff_of_isScalarTower
    (T : Type u) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (f : A →ₐ[R] B) :
    (Algebra.TensorProduct.map (.id T T) f).IsSplit ↔
      (Algebra.TensorProduct.map (.id T T)
        (Algebra.TensorProduct.map (.id S S) f)).IsSplit := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, m, eA, eB, σ, hf⟩
    refine AlgHom.IsSplit.mk (E := Fin n) (F := Fin m) _ ?_ ?_ σ ?_
    · exact (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).trans eA
    · exact (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).trans eB
    · ext a i
      have := DFunLike.congr_fun hf (1 ⊗ₜ a)
      simp only [Algebra.TensorProduct.map_tmul, coe_id, id_eq, coe_comp,
        Function.comp_apply] at this
      simp [this]
  · rintro ⟨n, m, eA, eB, σ, hf⟩
    refine AlgHom.IsSplit.mk (E := Fin n) (F := Fin m) _ ?_ ?_ σ ?_
    · exact (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).symm.trans eA
    · exact (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).symm.trans eB
    · ext a i
      have := DFunLike.congr_fun hf (1 ⊗ₜ (1 ⊗ₜ a))
      simp only [Algebra.TensorProduct.map_tmul, coe_id, id_eq, coe_comp,
        Function.comp_apply] at this
      simp [this]

namespace Algebra

lemma exists_isFiniteSplit [Module.Finite R A] [Algebra.Etale R A]
    (p : PrimeSpectrum R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Module.Flat R S ∧
      IsOpenMap (PrimeSpectrum.comap (algebraMap R S)) ∧
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
      Algebra.IsFiniteSplit S (S ⊗[R] A) := by
  obtain ⟨S, _, _, _, hp, hS⟩ := exists_etale_isFiniteSplit (A := A) p
  exact ⟨S, inferInstance, inferInstance, inferInstance,
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation, hp, hS⟩

lemma exists_isSplit [Module.Finite R A] [Algebra.Etale R A]
    [Module.Finite R B] [Algebra.Etale R B] (f : A →ₐ[R] B)
    (p : PrimeSpectrum R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Module.Flat R S ∧
      IsOpenMap (PrimeSpectrum.comap (algebraMap R S)) ∧
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
      (TensorProduct.map (AlgHom.id S S) f).IsSplit := by
  classical
  wlog hA : IsFiniteSplit R A
  · obtain ⟨S, _, _, _, ho₁, ⟨p, rfl⟩, hS⟩ := exists_isFiniteSplit p (A := A)
    obtain ⟨S', _, _, _, ho₂, ⟨q, rfl⟩, hS'⟩ := this (TensorProduct.map (.id S S) f) p hS
    let _ : Algebra R S' := Algebra.compHom S' (algebraMap R S)
    have : IsScalarTower R S S' := .of_algebraMap_eq' rfl
    refine ⟨S', inferInstance, inferInstance, Module.Flat.trans R S S', ?_, ⟨q, rfl⟩, ?_⟩
    · rw [IsScalarTower.algebraMap_eq R S S', PrimeSpectrum.comap_comp]
      exact ho₁.comp ho₂
    · rwa [AlgHom.IsSplit.iff_of_isScalarTower S]
  wlog hB : IsFiniteSplit R B
  · obtain ⟨S, _, _, _, ho₁, ⟨p, rfl⟩, hS⟩ := exists_isFiniteSplit p (A := B)
    obtain ⟨S', _, _, _, ho₂, ⟨q, rfl⟩, hS'⟩ := this
      (A := S ⊗[R] A) (B := S ⊗[R] B) (R := S)
      (TensorProduct.map (.id S S) f) p inferInstance hS
    let _ : Algebra R S' := Algebra.compHom S' (algebraMap R S)
    have : IsScalarTower R S S' := .of_algebraMap_eq' rfl
    refine ⟨S', inferInstance, inferInstance, Module.Flat.trans R S S', ?_, ⟨q, rfl⟩, ?_⟩
    · rw [IsScalarTower.algebraMap_eq R S S', PrimeSpectrum.comap_comp]
      exact ho₁.comp ho₂
    · rwa [AlgHom.IsSplit.iff_of_isScalarTower S]
  obtain ⟨n, ⟨eA⟩⟩ := hA
  obtain ⟨m, ⟨eB⟩⟩ := hB
  let f' : (Fin n → R) →ₐ[R] Fin m → R := eB.toAlgHom.comp (f.comp eA.symm.toAlgHom)
  obtain ⟨r, hr, σ, hσ⟩ := AlgHom.exists_cover_eq_compRight'' f' p.asIdeal
  refine ⟨Localization.Away r, inferInstance, inferInstance, inferInstance,
      ?_, ?_, ?_⟩
  · exact (PrimeSpectrum.localization_away_isOpenEmbedding _ r).isOpenMap
  · change p ∈ Set.range (PrimeSpectrum.comap <| algebraMap R (Localization.Away r))
    rwa [PrimeSpectrum.localization_away_comap_range _ r]
  · let e := TensorProduct.piScalarRight R (Localization.Away r) (Localization.Away r) (Fin m)
    apply AlgHom.IsSplit.mk (E := Fin n) (F := Fin m) _
      (TensorProduct.congr .refl eA |>.trans (TensorProduct.piScalarRight ..))
      (TensorProduct.congr .refl eB |>.trans (TensorProduct.piScalarRight ..)) σ
    ext a i : 3
    simpa [TensorProduct.piScalarRight_tmul, f', e] using
      congrFun ((congrArg (fun zq => e (zq (1 ⊗ₜ eA a))) hσ)) i


lemma tensorEqualizer_compRight_bijective {E F : Type*} [Finite E] [Finite F]
    (σ τ : E → F) :
    Function.Bijective ((AlgHom.compRight R R σ).tensorEqualizer S S (.compRight R R τ)) := by
  classical
  cases nonempty_fintype E
  cases nonempty_fintype F
  cases nonempty_fintype (Function.Coequalizer σ τ)
  set f : (F → R) →ₐ[R] E → R := AlgHom.compRight R R σ
  set g : (F → R) →ₐ[R] E → R := AlgHom.compRight R R τ
  let eL : S ⊗[R] (F → R) ≃ₐ[S] F → S :=
    Algebra.TensorProduct.piScalarRight R S S F
  let eR : S ⊗[R] (E → R) ≃ₐ[S] E → S :=
    Algebra.TensorProduct.piScalarRight R S S E
  let eq₂ : S ⊗[R] (Function.Coequalizer σ τ → R) ≃ₐ[S] Function.Coequalizer σ τ → S :=
    Algebra.TensorProduct.piScalarRight R S S (Function.Coequalizer σ τ)
  let e₁ := AlgHom.equalizerCompRightEquiv R R σ τ
  let e₂ := AlgHom.equalizerCompRightEquiv S S σ τ
  let _ : AddCommMonoid ↥(AlgHom.equalizer f g) := AddCommGroup.toAddCommMonoid
  let eq₁ : S ⊗[R] (AlgHom.equalizer f g) ≃ₐ[S] S ⊗[R] (Function.Coequalizer σ τ → R) :=
    TensorProduct.congr AlgEquiv.refl e₁
  let eq₃ : ↥(AlgHom.equalizer (TensorProduct.map (AlgHom.id S S) f) (TensorProduct.map (AlgHom.id S S) g)) ≃ₐ[S]
      AlgHom.equalizer (AlgHom.compRight S S σ) (AlgHom.compRight S S τ) :=
    AlgHom.equalizerCongr eL eR (by ext; simp [eL, eR, f]) (by ext; simp [eL, eR, g])
  have : AlgHom.tensorEqualizer S S f g =
      AlgHom.comp (.comp (.comp eq₃.symm.toAlgHom e₂.symm.toAlgHom)
        eq₂.toAlgHom) eq₁.toAlgHom := by
    ext x
    apply (TensorProduct.piScalarRight R S S F).injective
    simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      TensorProduct.includeRight_apply, AlgHom.coe_tensorEqualizer, TensorProduct.map_tmul,
      AlgHom.coe_id, id_eq, Subalgebra.coe_val, TensorProduct.piScalarRight_tmul, smul_def, mul_one,
      AlgEquiv.coe_toAlgHom, TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom,
      AlgHom.equalizerCongr_symm_apply, AlgEquiv.apply_symm_apply, eq₃, eL, e₂, eq₂, eq₁, e₁]
    ext i
    rw [AlgHom.equalizerCompRightEquiv_symm_apply, AlgHom.equalizerCompRightEquiv_apply]
  rw [this]
  dsimp
  exact eq₃.symm.bijective.comp (e₂.symm.bijective.comp <| eq₂.bijective.comp eq₁.bijective)

lemma TensorProduct.map_bijective_of_bijective {R S A B C D : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S]
    [Semiring A] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] [Algebra S C]
    [IsScalarTower R S C] [Semiring D] [Algebra R D] {f : A →ₐ[S] C} {g : B →ₐ[R] D}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (TensorProduct.map f g) :=
  TensorProduct.congr (.ofBijective f hf) (.ofBijective g hg) |>.bijective

lemma tensorEqualizer_comp_comp {R : Type*} (S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {A A' : Type*} {B B' : Type*} [CommRing A] [CommRing A']
    [CommRing B] [CommRing B'] [Algebra R A] [Algebra R A']
    [Algebra R B] [Algebra R B'] (f g : A' →ₐ[R] B')
    (eA : A ≃ₐ[R] A') (eB : B ≃ₐ[R] B') :
    AlgHom.tensorEqualizer S T
      (eB.symm.toAlgHom.comp (f.comp eA.toAlgHom))
      (eB.symm.toAlgHom.comp (g.comp eA.toAlgHom)) =
        AlgHom.comp
          (AlgHom.equalizerCongr
            (TensorProduct.congr .refl eA.symm)
            (TensorProduct.congr .refl eB.symm)
            (by
              apply Algebra.TensorProduct.ext'
              intro t x
              simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
                Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
                AlgEquiv.coe_refl, id_eq, AlgHom.id_apply, AlgEquiv.apply_symm_apply])
            (by
              apply Algebra.TensorProduct.ext'
              intro t x
              simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
                Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
                AlgEquiv.coe_refl, id_eq, AlgHom.id_apply, AlgEquiv.apply_symm_apply])).toAlgHom
          (AlgHom.comp (AlgHom.tensorEqualizer S T f g)
          (TensorProduct.congr .refl
            (AlgHom.equalizerCongr eA eB
              (by
                ext x
                exact eB.apply_symm_apply (f (eA x)))
              (by
                ext x
                exact eB.apply_symm_apply (g (eA x))))).toAlgHom) := by
  ext t
  · simp [AlgHom.tensorEqualizer_tmul_one', AlgHom.equalizerCongr_apply]
  · simp [AlgHom.tensorEqualizer_one_tmul, AlgHom.equalizerCongr_apply]

nonrec theorem tensorEqualizer_bijective_of_finite_of_etale (f g : A →ₐ[R] B)
    [Module.Finite R A] [Algebra.Etale R A] [Module.Finite R B] [Algebra.Etale R B] :
    Function.Bijective (f.tensorEqualizer R S g) := by
  wlog hf : f.IsSplit
  · apply RingHom.FaithfullyFlat.codescendsAlong_bijective.algHom_of_forall_exists_flat
    · exact RingHom.Bijective.respectsIso
    · exact RingHom.Bijective.ofLocalizationSpan
    · intro p
      obtain ⟨T, _, _, _, ho, hmem, hf⟩ := exists_isSplit f p
      refine ⟨T, inferInstance, inferInstance, hmem, inferInstance, ho.isOpen_range, ?_⟩
      apply (TensorProduct.map_tensorEqualizer_bijective_iff_tensorEqualizer_map_bijective ..).mpr
      apply this
      exact hf
  obtain ⟨n, m, eA, eB, σ, rfl⟩ := hf
  let g' : (Fin n → R) →ₐ[R] (Fin m → R) :=
    eB.toAlgHom.comp (g.comp eA.symm.toAlgHom)
  have : g = eB.symm.toAlgHom.comp (g'.comp eA.toAlgHom) := by
    ext x
    exact ((eB.symm_apply_apply (g (eA.symm (eA x)))).trans
      (congrArg g (eA.symm_apply_apply x))).symm
  rw [this]
  have : Function.Bijective (AlgHom.tensorEqualizer R S (.compRight R R σ) g') := by
    let _ : AddCommMonoid ↥(AlgHom.equalizer (AlgHom.compRight R R σ) g') := AddCommGroup.toAddCommMonoid
    let _ : CommRing (S ⊗[R] ↥(AlgHom.equalizer (AlgHom.compRight R R σ) g')) := inferInstance
    apply RingHom.FaithfullyFlat.codescendsAlong_bijective.algHom_of_forall_exists_flat
      (B := AlgHom.equalizer (TensorProduct.map (AlgHom.id R S) (.compRight R R σ)) (TensorProduct.map (.id R S) g'))
    · exact RingHom.Bijective.respectsIso
    · exact RingHom.Bijective.ofLocalizationSpan
    · intro p
      obtain ⟨r, hr, τ, h⟩ := AlgHom.exists_cover_eq_compRight'' g' p.asIdeal
      refine ⟨Localization.Away r, inferInstance, inferInstance, ?_, inferInstance, ?_, ?_⟩
      · change p ∈ Set.range (PrimeSpectrum.comap <| algebraMap R (Localization.Away r))
        rw [PrimeSpectrum.localization_away_comap_range _ r]
        exact hr
      · change IsOpen <| Set.range (PrimeSpectrum.comap <| algebraMap R (Localization.Away r))
        rw [PrimeSpectrum.localization_away_comap_range _ r]
        exact PrimeSpectrum.isOpen_basicOpen
      · apply (TensorProduct.map_tensorEqualizer_bijective_iff_tensorEqualizer_map_bijective ..).mpr
        rw [h]
        apply (TensorProduct.map_tensorEqualizer_bijective_iff_tensorEqualizer_map_bijective ..).mp
        apply TensorProduct.map_bijective_of_bijective
        · exact Function.bijective_id
        · apply tensorEqualizer_compRight_bijective
  erw [tensorEqualizer_comp_comp]
  dsimp
  apply Function.Bijective.comp
  · apply AlgEquiv.bijective
  · apply Function.Bijective.comp
    · exact this
    · apply AlgEquiv.bijective

end Algebra

end

end Src_DotTwoTamePort034
