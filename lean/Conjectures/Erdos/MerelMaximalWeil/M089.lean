import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Connected.Basic
import Conjectures.Erdos.MerelMaximalWeil.M013
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M022
import Conjectures.Erdos.MerelMaximalWeil.M040
import Conjectures.Erdos.MerelMaximalWeil.M041
import Conjectures.Erdos.MerelMaximalWeil.M042
import Conjectures.Erdos.MerelMaximalWeil.M048
import Conjectures.Erdos.MerelMaximalWeil.M049
import Conjectures.Erdos.MerelMaximalWeil.M054
import Conjectures.Erdos.MerelMaximalWeil.M063
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M072
import Conjectures.Erdos.MerelMaximalWeil.M073
import Conjectures.Erdos.MerelMaximalWeil.M078
import Conjectures.Erdos.MerelMaximalWeil.M084
import Conjectures.Erdos.MerelMaximalWeil.M086
import Conjectures.Erdos.MerelMaximalWeil.M087

section Src_DotTwoActualChevalleyRelativeDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.MarkedChevalleyActionDraft
noncomputable section
universe u

set_option maxHeartbeats 300000 in
def actualChevalleyOfRelative
    {k : Type u} [Field k] (G : CG k) {W V : Scheme.{u}}
    (i : W ⟶ G.X.left) (LW : RelativeGroupLaw k (i ≫ G.X.hom))
    (h : ℕ) (fV : V ⟶ Spec (CommRingCat.of k)) (LV : RelativeGroupLaw k fV)
    (a : ℕ) (q : SchemeHomOver G.X.hom fV)
    (hi : IsClosedImmersion i) (hWa : IsAffine W) (hWc : ConnectedSpace W)
    (hWs : SmoothOfRelativeDimension h (i ≫ G.X.hom)) (hWcomm : LW.IsCommutative)
    (him : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t (i ≫ G.X.hom)),
      schemeHomOverComp (LW.mul t x y) (⟨i, rfl⟩ : SchemeHomOver (i ≫ G.X.hom) G.X.hom) =
        (relativeGroupLawOfBundledCommGrp G).mul t
          (schemeHomOverComp x (⟨i, rfl⟩ : SchemeHomOver (i ≫ G.X.hom) G.X.hom))
          (schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ G.X.hom) G.X.hom)))
    (hVproper : IsProper fV) (hVs : SmoothOfRelativeDimension a fV)
    (hVcomm : LV.IsCommutative) (hVgc : GeometricallyConnected fV)
    (hqm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t G.X.hom),
      schemeHomOverComp ((relativeGroupLawOfBundledCommGrp G).mul t x y) q =
        LV.mul t (schemeHomOverComp x q) (schemeHomOverComp y q))
    (hqs : SmoothOfRelativeDimension h q.1) (hsurj : Surjective q.1)
    (hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x : SchemeHomOver t G.X.hom),
      schemeHomOverComp x q = LV.one t ↔
        ∃ y : SchemeHomOver t (i ≫ G.X.hom),
          schemeHomOverComp y (⟨i, rfl⟩ : SchemeHomOver (i ≫ G.X.hom) G.X.hom) = x)
    (hh : 0 < h) : ActualChevalley G := by
  let L := relativeGroupLawOfBundledCommGrp G
  let A := RelativeNativeMarkDraft.nativeOfLaw LW hWcomm
  let B := RelativeNativeMarkDraft.nativeOfLaw LV hVcomm
  let i' : SchemeHomOver A.X.hom G.X.hom := ⟨i, rfl⟩
  have hAm {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t A.X.hom) :
      (relativeGroupLawOfBundledCommGrp A).mul t x y = LW.mul t x y :=
    relativeGroupLawOfGrpObj_grpObjOverMk_mul LW t x y
  have hBm {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t B.X.hom) :
      (relativeGroupLawOfBundledCommGrp B).mul t x y = LV.mul t x y :=
    relativeGroupLawOfGrpObj_grpObjOverMk_mul LV t x y
  have hB1 {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
      (relativeGroupLawOfBundledCommGrp B).one t = LV.one t :=
    relativeGroupLawOfGrpObj_grpObjOverMk_one LV t
  have hi' {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t A.X.hom) :
      schemeHomOverComp ((relativeGroupLawOfBundledCommGrp A).mul t x y) i' =
        L.mul t (schemeHomOverComp x i') (schemeHomOverComp y i') := by
    rw [hAm]
    exact him t x y
  have hq' {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t G.X.hom) :
      schemeHomOverComp (L.mul t x y) q =
        (relativeGroupLawOfBundledCommGrp B).mul t
          (schemeHomOverComp x q) (schemeHomOverComp y q) := by
    rw [hBm]
    exact hqm t x y
  let incl := NativeHomRelativeCoreDraft.nativeHomFromRelative A G i' hi'
  let proj := NativeHomRelativeCoreDraft.nativeHomFromRelative G B q hq'
  let ai := incl.hom.hom.hom
  let bq := proj.hom.hom.hom
  have hPoint (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ G.X) :
      x ≫ bq = 1 ↔ ∃ y : T ⟶ A.X, y ≫ ai = x := by
    let x0 := overHomEquivSchemeHomOver T G.X.hom x
    let D := overHomEquivSchemeHomOver T B.X.hom
    let F := overHomEquivSchemeHomOver T G.X.hom
    let A0 := overHomEquivSchemeHomOver T A.X.hom
    have hqPost : D (x ≫ bq) = schemeHomOverComp x0 q := Subtype.ext rfl
    have hiPost (y : T ⟶ A.X) :
        F (y ≫ ai) = schemeHomOverComp (A0 y) i' := Subtype.ext rfl
    have hOne : D (1 : T ⟶ B.X) = LV.one T.hom :=
      (RelativeNativeMarkDraft.bundledPoint_one B T).trans (hB1 T.hom)
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (hker T.hom x0).mp (hqPost.symm.trans ((congrArg D hx).trans hOne))
      obtain ⟨z, rfl⟩ := A0.surjective y
      exact ⟨z, F.injective ((hiPost z).trans hy)⟩
    · rintro ⟨y, hy⟩
      apply D.injective
      exact hqPost.trans (((hker T.hom x0).mpr
        ⟨A0 y, (hiPost y).symm.trans (congrArg F hy)⟩).trans hOne.symm)
  exact {
    affine := A, quotient := B, h := h, a := a, inclusion := incl, projection := proj
    affine_isAffine := hWa, affine_connected := hWc, affine_dim := hWs
    quotient_proper := hVproper, quotient_dim := hVs, quotient_gc := hVgc
    inclusion_closed := hi, projection_dim := hqs, projection_surjective := hsurj
    positive := hh, kernelPoints := hPoint }

end
end DotTwoMerel.MarkedChevalleyActionDraft

end Src_DotTwoActualChevalleyRelativeDraft

section Src_DotTwoCharZeroNativeRankDraft

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization MerelFD.Cube
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj
namespace DotTwoMerel.CharZeroRank
noncomputable section

theorem charZero_natCard_native_torsion_of_ufd
    {K : Type} [Field K] [CharZero K] {X : Scheme} {f : X ⟶ Spec (.of K)}
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    {g : ℕ} (hdim : topologicalKrullDim X = g)
    (hUFD : let k := Spec.algebraMap K (AlgebraicClosure K)
      ∀ x : ((Over.pullback k).obj (Over.mk f)).left,
        UniqueFactorizationMonoid (((Over.pullback k).obj (Over.mk f)).left.presheaf.stalk x))
    (n : ℕ) (hn : IsUnit (n : K)) :
    Nat.card (Submodule.torsionBy ℤ (L.AlgPoints hc (AlgebraicClosure K)) (n : ℤ)) = n ^ (2*g) := by
  let A := Over.mk f
  let G := MultiplicationNonzeroDraft.ofRelativeLaw L hc
  letI : IsProper A.hom := inferInstanceAs (IsProper f)
  letI : Smooth A.hom := inferInstanceAs (Smooth f)
  letI : GeometricallyConnected A.hom := inferInstanceAs (GeometricallyConnected f)
  let _ := G.group A
  let m : A ⟶ A := n • 𝟙 A
  have hcmp : m.left = L.schemeNsmul n :=
    congrArg Subtype.val (MultiplicationNonzeroDraft.relative_mul_comparison L hc n)
  letI : IsFiniteEtale (L.schemeNsmul n) := L.isFiniteEtale_schemeNsmul_of_isUnit hc n hn
  have hm : IsFinite (L.schemeNsmul n) ∧ Etale (L.schemeNsmul n) := ⟨inferInstance, inferInstance⟩
  have hfin : IsFinite m.left ∧ Etale m.left := by rw [hcmp]; exact hm
  let y := (L.one (𝟙 (Spec (.of K)))).val (IsLocalRing.closedPoint K)
  have hd : m.left.finrank y = n ^ (2*g) :=
    charZero_nsmul_finrank_of_ufd G hdim y hUFD n hfin
  rw [hcmp] at hd
  exact (nativeTorsionCard_eq_finrank L hc n hm y).trans hd
end
end DotTwoMerel.CharZeroRank

end Src_DotTwoCharZeroNativeRankDraft

section Src_DotTwoExactResidueReceiver

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian

namespace DotTwoMerel
universe u

theorem model_receiver_of_good_model_exact_residue
    {R Q K k M : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field Q] [Field K] [Field k] [Algebra R K] [IsFractionRing R K] [AddCommGroup M]
    {X A : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    {q : A ⟶ Spec (CommRingCat.of Q)}
    [Smooth f] [IsProper f] [GeometricallyConnected f] [Smooth q]
    (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (Gq : RelativeGroupLaw Q q)
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Q))
    (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅ pullback q b)
    (ek : IsLocalRing.ResidueField R ≃+* k)
    (g : ℕ) (hg : topologicalKrullDim A = g)
    (p : ℕ) (hp : p.Prime) [CharP (IsLocalRing.ResidueField R) p]
    (ι : let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
      let _ := overFibreAddCommGroup G hc j (Over.mk (𝟙 _))
      M →+ FibreTerminalPoint j f)
    (hi : Function.Injective ι) :
    let B := Spec (CommRingCat.of k)
    ∃ (Y : Over B) (J : ∀ T : Over B, AddCommGroup (T ⟶ Y)),
      IsProper Y.hom ∧ Smooth Y.hom ∧ GeometricallyConnected Y.hom ∧
      PointAdditionNatural Y J ∧ topologicalKrullDim Y.left = g ∧
      let _ := J (Over.mk (𝟙 B))
      ∃ ρ : M →+ (Over.mk (𝟙 B) ⟶ Y),
        ∀ x : M, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) p → ρ x = 0 → x = 0 := by
  obtain ⟨Y, J, hprop, hsm, hconn, hnat, hdim, ρ, hker⟩ :=
    model_receiver_of_good_model G hc Gq b e g hg p hp ι hi
  let _ : IsProper Y.hom := hprop
  let _ : Smooth Y.hom := hsm
  let _ : GeometricallyConnected Y.hom := hconn
  exact retagReceiver (specRingEquiv ek) g p Y J hnat hdim ρ hker

end DotTwoMerel

end Src_DotTwoExactResidueReceiver

section Src_DotTwoFiniteTorsionPointOrbitDraft

open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped AlgebraicGeometry AlgebraicGeometry.FiniteEtale
namespace DotTwoMerel
universe u

theorem exists_finiteGalois_fixing_torsion_point
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K))
    (x : ProCGroups.torsionLevel (L.AlgPoints hc Ω) n) :
    ∃ E : FiniteGaloisIntermediateField K Ω, ∀ g : Ω ≃ₐ[K] Ω,
      g ∈ E.fixingSubgroup → g • x.val = x.val := by
  classical
  let X := L.unitTorsionCover hc n hn
  let e := L.torsionLevelEquivUnitKernelPoints hc Ω n hn
  let Ehom := AlgebraicGeometry.FiniteEtale.pointHomAlgEquiv K Ω X
  let φ := Ehom (e x)
  letI : Module.Finite K Γ(X.left, ⊤) :=
    AlgebraicGeometry.FiniteEtale.sections_moduleFinite K X
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := Γ(X.left, ⊤))
  let S : Set Ω := ↑(s.image φ)
  letI : Finite S := (s.image φ).finite_toSet
  let E := FiniteGaloisIntermediateField.adjoin K S
  refine ⟨E, ?_⟩
  intro g hg
  let mp := AlgebraicGeometry.FiniteEtale.mapPointHom K Ω g X (e x)
  have hm : mp = e x := by
    apply Ehom.injective
    change Ehom (AlgebraicGeometry.FiniteEtale.mapPointHom K Ω g X (e x)) = Ehom (e x)
    rw [AlgebraicGeometry.FiniteEtale.pointHomAlgEquiv_mapPointHom]
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    change g (φ a) = φ a
    have haS : φ a ∈ S := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    exact (IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField g).mp hg _
      (FiniteGaloisIntermediateField.subset_adjoin K S haS)
  let z : ProCGroups.torsionLevel (L.AlgPoints hc Ω) n := ⟨g • x.val, by
    change (n : ℕ) • DistribSMul.toAddMonoidHom (L.AlgPoints hc Ω) g x.val = 0
    rw [← map_nsmul, x.property, map_zero]⟩
  have hz : e z = mp := by
    apply Over.OverMorphism.ext
    exact L.torsionLevelEquivAlgSchemeKerPoints_map hc g.toAlgHom n x z rfl
  exact congrArg Subtype.val (e.injective (hz.trans hm))

end DotTwoMerel

end Src_DotTwoFiniteTorsionPointOrbitDraft

section Src_DotTwoGenericPrimeDivisibilityDraft

open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace DotTwoMerel
universe u

theorem generic_prime_nsmul_surjective
    {K Ω : Type u} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    [IsProper f] [Smooth f] [GeometricallyConnected f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (l : ℕ) (hl : IsUnit (l : K)) :
    Function.Surjective (fun x : L.AlgPoints hc Ω => l • x) := by
  letI : IsFiniteEtale (L.schemeNsmul l) := L.isFiniteEtale_schemeNsmul_of_isUnit hc l hl
  letI : ConnectedSpace A := GeometricallyConnected.connectedSpace_of_subsingleton f
  have hcl : IsClopen (Set.range (L.schemeNsmul l)) :=
    ⟨(L.schemeNsmul l).isClosedMap.isClosed_range, (L.schemeNsmul l).isOpenMap.isOpen_range⟩
  letI : Surjective (L.schemeNsmul l) :=
    ⟨Set.range_eq_univ.mp (hcl.eq_univ (Set.range_nonempty _))⟩
  intro x
  let t := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let tx := GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint x
  obtain ⟨y₀, hy₀⟩ := AlgebraicGeometry.exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
    (L.schemeNsmul l) tx.val
  let y : NeronModelInfra.SchemeHomOver t f := ⟨y₀, by
    rw [← L.schemeNsmul_over l, ← Category.assoc, hy₀]
    exact tx.property⟩
  have hid : GoodReductionJacobian.schemeHomOverComp y.val y.property
      GoodReductionJacobian.RelativeGroupLaw.idPoint = y := Subtype.ext (Category.comp_id _)
  have hy : y.val ≫ L.schemeNsmul l = (L.nsmul t l y).val := by
    have H := L.nsmul_natural f t y.val y.property l GoodReductionJacobian.RelativeGroupLaw.idPoint
    rw [hid] at H
    exact congrArg Subtype.val H
  refine ⟨GoodReductionJacobian.RelativeGroupLaw.AlgPoints.ofPoint y, ?_⟩
  apply GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_injective
  rw [GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_nsmul,
    GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_ofPoint]
  exact Subtype.ext (hy.symm.trans hy₀)
end DotTwoMerel

end Src_DotTwoGenericPrimeDivisibilityDraft

section Src_DotTwoIdentityAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
noncomputable section
universe u
variable {K : Type u} [Field K]
variable {G H : (CommGrp (Over (Spec (CommRingCat.of (K)))))} (i : H ⟶ G) [IsOpenImmersion i.hom.hom.hom.left]

def groupIdentityPoint (G : (CommGrp (Over (Spec (CommRingCat.of (K)))))) : G.X.left :=
  (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X).left (IsLocalRing.closedPoint K)

theorem groupIdentityPoint_preserved (f : G ⟶ G) :
    f.hom.hom.hom.left (groupIdentityPoint G) = groupIdentityPoint G := by
  have h : (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X) ≫ f.hom.hom.hom = 1 :=
    MonObj.one_comp f.hom.hom.hom
  exact congrArg (fun x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X =>
    x.left (IsLocalRing.closedPoint K)) h

variable (hrange : Set.range i.hom.hom.hom.left = connectedComponent (groupIdentityPoint G))

include hrange in
theorem groupIdentityRestrict_range (f : G ⟶ G) :
    Set.range (i.hom.hom.hom.left ≫ f.hom.hom.hom.left) ⊆ Set.range i.hom.hom.hom.left := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Hom.comp_apply, hrange]
  have hx : i.hom.hom.hom.left x ∈ connectedComponent (groupIdentityPoint G) :=
    hrange ▸ Set.mem_range_self x
  have hm := f.hom.hom.hom.left.continuous.mapsTo_connectedComponent (groupIdentityPoint G) hx
  rwa [groupIdentityPoint_preserved] at hm

def groupIdentityRestrictUnderlying (f : G ⟶ G) : H.X ⟶ H.X := by
  let v := IsOpenImmersion.lift i.hom.hom.hom.left
    (i.hom.hom.hom.left ≫ f.hom.hom.hom.left) (groupIdentityRestrict_range i hrange f)
  refine Over.homMk v ?_
  have hv : v ≫ i.hom.hom.hom.left = i.hom.hom.hom.left ≫ f.hom.hom.hom.left :=
    IsOpenImmersion.lift_fac _ _ _
  rw [← Over.w i.hom.hom.hom, ← Category.assoc, hv, Category.assoc,
    Over.w f.hom.hom.hom, Over.w i.hom.hom.hom]

theorem groupIdentityRestrictUnderlying_fac (f : G ⟶ G) :
    groupIdentityRestrictUnderlying i hrange f ≫ i.hom.hom.hom =
      i.hom.hom.hom ≫ f.hom.hom.hom := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

def groupIdentityRestrict (f : G ⟶ G) : H ⟶ H := by
  let v := groupIdentityRestrictUnderlying i hrange f
  let w := f.hom.hom.hom
  let j := i.hom.hom.hom
  have hv : v ≫ j = j ≫ w := groupIdentityRestrictUnderlying_fac i hrange f
  let _ : Mono j := Over.mono_of_mono_left j
  let _ : IsMonHom v := by
    constructor
    · apply (cancel_mono j).mp
      rw [Category.assoc, hv, ← Category.assoc, IsMonHom.one_hom j,
        IsMonHom.one_hom w]
    · apply (cancel_mono j).mp
      calc
        (μ[H.X] ≫ v) ≫ j = μ[H.X] ≫ (j ≫ w) := by rw [Category.assoc, hv]
        _ = ((j ≫ w) ⊗ₘ (j ≫ w)) ≫ μ[G.X] := IsMonHom.mul_hom _
        _ = ((v ≫ j) ⊗ₘ (v ≫ j)) ≫ μ[G.X] := by rw [hv]
        _ = (v ⊗ₘ v) ≫ ((j ⊗ₘ j) ≫ μ[G.X]) := by
          rw [← tensorHom_comp_tensorHom, Category.assoc]
        _ = ((v ⊗ₘ v) ≫ μ[H.X]) ≫ j := by
          rw [Category.assoc, IsMonHom.mul_hom j]
  exact InducedCategory.homMk (Grp.homMk v)

theorem groupIdentityRestrict_fac (f : G ⟶ G) :
    (groupIdentityRestrict i hrange f).hom.hom.hom ≫ i.hom.hom.hom =
      i.hom.hom.hom ≫ f.hom.hom.hom :=
  groupIdentityRestrictUnderlying_fac i hrange f

theorem groupIdentityRestrict_id :
    groupIdentityRestrict i hrange (𝟙 G) = 𝟙 H := by
  apply CommGrp.hom_ext
  let _ : Mono i.hom.hom.hom := Over.mono_of_mono_left _
  apply (cancel_mono i.hom.hom.hom).mp
  rw [groupIdentityRestrict_fac]
  change i.hom.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ i.hom.hom.hom
  simp

theorem groupIdentityRestrict_comp (g f : G ⟶ G) :
    groupIdentityRestrict i hrange (g ≫ f) =
      groupIdentityRestrict i hrange g ≫ groupIdentityRestrict i hrange f := by
  apply CommGrp.hom_ext
  let _ : Mono i.hom.hom.hom := Over.mono_of_mono_left _
  apply (cancel_mono i.hom.hom.hom).mp
  rw [groupIdentityRestrict_fac]
  change i.hom.hom.hom ≫ (g.hom.hom.hom ≫ f.hom.hom.hom) =
    ((groupIdentityRestrict i hrange g).hom.hom.hom ≫
      (groupIdentityRestrict i hrange f).hom.hom.hom) ≫ i.hom.hom.hom
  rw [Category.assoc, groupIdentityRestrict_fac]
  simp only [← Category.assoc, groupIdentityRestrict_fac]

theorem groupIdentityRestrict_add (g f : G ⟶ G) :
    groupIdentityRestrict i hrange (pointwiseTorusProduct g f) =
      pointwiseTorusProduct (groupIdentityRestrict i hrange g) (groupIdentityRestrict i hrange f) := by
  apply CommGrp.hom_ext
  let _ : Mono i.hom.hom.hom := Over.mono_of_mono_left _
  apply (cancel_mono i.hom.hom.hom).mp
  rw [groupIdentityRestrict_fac, pointwiseTorusProduct_hom, pointwiseTorusProduct_hom,
    MonObj.mul_comp, MonObj.comp_mul, groupIdentityRestrict_fac, groupIdentityRestrict_fac]

end
end DotTwoMerel

end Src_DotTwoIdentityAction

section Src_DotTwoNativeFiniteFieldFrobeniusDetDraft

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace DotTwoMerel

noncomputable section

def finiteFieldPointGroups
    {k : Type} [Field k] (B : CommGrp (Over (Spec (CommRingCat.of k))))
    (T : Over (Spec (CommRingCat.of k))) : AddCommGroup (T ⟶ B.X) :=
  inferInstanceAs (AddCommGroup (Additive (T ⟶ B.X)))

theorem finiteFieldPointAdditionNatural
    {k : Type} [Field k] (B : CommGrp (Over (Spec (CommRingCat.of k)))) :
    PointAdditionNatural B.X (finiteFieldPointGroups B) := by
  intro T U f x y
  exact MonObj.comp_mul f x y

theorem finiteFieldIsAV
    {k : Type} [Field k] (B : CommGrp (Over (Spec (CommRingCat.of k))))
    [IsProper B.X.hom] [Smooth B.X.hom] [GeometricallyConnected B.X.hom] :
    MerelFD.IsAV B.X (finiteFieldPointGroups B) :=
  ⟨inferInstance, inferInstance, inferInstance, finiteFieldPointAdditionNatural B⟩

abbrev finiteFieldTestObj (k L : Type) [Field k] [CommRing L] [Algebra k L] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L)))

theorem finiteFieldTest_over
    {k L M : Type} [Field k] [CommRing L] [CommRing M] [Algebra k L] [Algebra k M]
    (a : L →ₐ[k] M) :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (finiteFieldTestObj k L).hom =
      (finiteFieldTestObj k M).hom := by
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k L)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  ext t
  exact a.commutes t

def finiteFieldTestIso
    {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
    (a : L ≃ₐ[k] M) : finiteFieldTestObj k M ≅ finiteFieldTestObj k L :=
  Over.isoMk (Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.op)
    (finiteFieldTest_over a.toAlgHom)

def finiteFieldCoeffPointAction
    {k L : Type} [Field k] [CommRing L] [Algebra k L]
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) (σ : L →ₐ[k] L) :
    AddMonoid.End (Additive (finiteFieldTestObj k L ⟶ B.X)) :=
  let z : finiteFieldTestObj k L ⟶ finiteFieldTestObj k L :=
    Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (finiteFieldTest_over σ)
  AddMonoidHom.mk' (fun x => z ≫ x) (MonObj.comp_mul z)

theorem finiteFieldCoeffPointAction_eq_post
    {k L : Type} [Field k] [Fintype k] [CommRing L] [Algebra k L]
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) (σ : L →ₐ[k] L)
    (hσ : ∀ a : L, σ a = a ^ Fintype.card k) (F : B.X ⟶ B.X)
    (hF : ∀ (L : Type) [CommRing L] (σ : L →+* L),
      (∀ a : L, σ a = a ^ Fintype.card k) → ∀ x : Spec (CommRingCat.of L) ⟶ B.X.left,
        x ≫ F.left = Spec.map (CommRingCat.ofHom σ) ≫ x)
    (x : finiteFieldTestObj k L ⟶ B.X) :
    finiteFieldCoeffPointAction B σ x = x ≫ F := by
  apply Over.OverMorphism.ext
  exact (hF L σ.toRingHom hσ x.left).symm

private theorem tate_det_of_add_equiv
    {ℓ : ℕ} [Fact ℓ.Prime] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (a : AddMonoid.End M) (b : AddMonoid.End N) (e : M ≃+ N)
    (h : ∀ x, e (a x) = b (e x)) :
    LinearMap.det ((TateModule.map ℓ b).baseChange ℚ_[ℓ]) =
      LinearMap.det ((TateModule.map ℓ a).baseChange ℚ_[ℓ]) := by
  let A := TateModule.map ℓ a
  let B := TateModule.map ℓ b
  let E := TateModule.congr ℓ e
  have hT : E.toLinearMap.comp A = B.comp E.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact h ((x : ℕ → M) n)
  let E' := E.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  let A' := A.baseChange ℚ_[ℓ]
  let B' := B.baseChange ℚ_[ℓ]
  have hT' : E'.toLinearMap.comp A' = B'.comp E'.toLinearMap := by
    simpa only [E', A', B', LinearMap.baseChange_comp, LinearEquiv.coe_baseChange] using
      congrArg (LinearMap.baseChange ℚ_[ℓ]) hT
  have hB' : B' = E'.toLinearMap ∘ₗ A' ∘ₗ E'.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hT' (E'.symm x)
    change E' (A' (E'.symm x)) = B' (E' (E'.symm x)) at hx
    rw [E'.apply_symm_apply] at hx
    exact hx.symm
  change LinearMap.det B' = LinearMap.det A'
  exact (congrArg LinearMap.det hB').trans (LinearMap.det_conj A' E')

theorem finiteFieldNativeTate_det_of_power
    {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L] [IsAlgClosure k L]
    (B : CommGrp (Over (Spec (CommRingCat.of k))))
    [IsProper B.X.hom] [Smooth B.X.hom] [GeometricallyConnected B.X.hom]
    (g : ℕ) (hg : 1 ≤ g) (hdim : topologicalKrullDim B.X.left = g) (y : B.X.left)
    (σ : L →ₐ[k] L) (hσ : ∀ a : L, σ a = a ^ Fintype.card k)
    (p ℓ : ℕ) [CharP k p] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ) :
    LinearMap.det ((TateModule.map ℓ (finiteFieldCoeffPointAction B σ)).baseChange ℚ_[ℓ]) =
      (Fintype.card k : ℚ_[ℓ]) ^ g := by
  obtain ⟨F, hF, hFall⟩ := exists_finiteFieldFrobeniusOnPoints B.X
  let τ := FiniteField.frobeniusAlgHom k (AlgebraicClosure k)
  let a := finiteFieldCoeffPointAction B τ
  let b := finiteFieldCoeffPointAction B σ
  let I := finiteFieldTestIso (IsAlgClosure.equiv k (AlgebraicClosure k) L)
  let E := precompPointAddEquiv B.X (finiteFieldPointGroups B)
    (finiteFieldPointAdditionNatural B) I
  have ha (x : finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X) : a x = x ≫ F :=
    finiteFieldCoeffPointAction_eq_post B τ (fun _ => rfl) F hFall x
  have hb (x : finiteFieldTestObj k L ⟶ B.X) : b x = x ≫ F :=
    finiteFieldCoeffPointAction_eq_post B σ hσ F hFall x
  have hE (x : Additive (finiteFieldTestObj k (AlgebraicClosure k) ⟶ B.X)) :
      E (a x) = b (E x) := by
    change I.hom ≫ (a x).toMul =
      (b (Additive.ofMul (I.hom ≫ x.toMul))).toMul
    have hax : (a x).toMul = x.toMul ≫ F := ha x.toMul
    have hbx : (b (Additive.ofMul (I.hom ≫ x.toMul))).toMul =
        (I.hom ≫ x.toMul) ≫ F := hb (I.hom ≫ x.toMul)
    exact (congrArg (fun t => I.hom ≫ t) hax).trans
      ((Category.assoc I.hom x.toMul F).symm.trans hbx.symm)
  have hd : LinearMap.det ((TateModule.map ℓ a).baseChange ℚ_[ℓ]) =
      (Fintype.card k : ℚ_[ℓ]) ^ g :=
    DotTwoActualFrobeniusDet.actual_frobenius_det (finiteFieldPointGroups B)
      (finiteFieldIsAV B) hg hdim F hF y p ℓ hpℓ a ha
  exact (tate_det_of_add_equiv a b E hE).trans hd

end

end DotTwoMerel

end Src_DotTwoNativeFiniteFieldFrobeniusDetDraft

section Src_DotTwoNativeImageFormationDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel.NativeImageFormationDraft
noncomputable section
universe u


set_option maxHeartbeats 350000 in
private theorem relative_mul_comp_of_native {k : Type u} [Field k]
    {A B : (CommGrp (Over (Spec (CommRingCat.of (k)))))} (f : A ⟶ B) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t A.X.hom) :
    let e : SchemeHomOver A.X.hom B.X.hom := ⟨f.hom.hom.hom.left, Over.w f.hom.hom.hom⟩
    schemeHomOverComp ((relativeGroupLawOfBundledCommGrp A).mul t x y) e =
      (relativeGroupLawOfBundledCommGrp B).mul t (schemeHomOverComp x e) (schemeHomOverComp y e) := by
  intro e
  let T' := Over.mk t
  let U : (T' ⟶ A.X) ≃ SchemeHomOver t A.X.hom :=
    overHomEquivSchemeHomOver T' A.X.hom
  let V : (T' ⟶ B.X) ≃ SchemeHomOver t B.X.hom :=
    overHomEquivSchemeHomOver T' B.X.hom
  let g : A.X ⟶ B.X := f.hom.hom.hom
  obtain ⟨x', rfl⟩ := U.surjective x
  obtain ⟨y', rfl⟩ := U.surjective y
  have hpost (z : T' ⟶ A.X) :
      V (z ≫ g) = schemeHomOverComp (U z) e := Subtype.ext rfl
  let _ : IsMonHom g := f.hom.hom.isMonHom_hom
  have hA : U (x' * y') = (relativeGroupLawOfBundledCommGrp A).mul t (U x') (U y') :=
    RelativeNativeMarkDraft.bundledPoint_mul A T' x' y'
  have hB : V ((x' ≫ g) * (y' ≫ g)) =
      (relativeGroupLawOfBundledCommGrp B).mul t (V (x' ≫ g)) (V (y' ≫ g)) :=
    RelativeNativeMarkDraft.bundledPoint_mul B T' _ _
  have h₁ : schemeHomOverComp ((relativeGroupLawOfBundledCommGrp A).mul t (U x') (U y')) e =
      V ((x' * y') ≫ g) :=
    ((hpost (x' * y')).trans
      (congrArg (fun z : SchemeHomOver t A.X.hom => schemeHomOverComp z e) hA)).symm
  have h₂ : V ((x' * y') ≫ g) = V ((x' ≫ g) * (y' ≫ g)) :=
    congrArg V (MonObj.mul_comp x' y' g)
  have h₃ := congrArg₂ ((relativeGroupLawOfBundledCommGrp B).mul t) (hpost x') (hpost y')
  exact h₁.trans (h₂.trans (hB.trans h₃))

theorem exists_native_image {k : Type u} [Field k] (H : (CommGrp (Over (Spec (CommRingCat.of (k)))))) (f : H ⟶ H)
    [QuasiCompact f.hom.hom.hom.left] :
    ∃ (P : (CommGrp (Over (Spec (CommRingCat.of (k)))))) (a : H ⟶ P) (i : P ⟶ H),
      a ≫ i = f ∧ IsClosedImmersion i.hom.hom.hom.left ∧
      IsSchemeTheoreticallyDominant a.hom.hom.hom.left ∧ QuasiCompact a.hom.hom.hom.left := by
  let L := relativeGroupLawOfBundledCommGrp H
  let φ : SchemeHomOver H.X.hom H.X.hom := ⟨f.hom.hom.hom.left, Over.w f.hom.hom.hom⟩
  let _ : QuasiCompact φ.1 := inferInstanceAs (QuasiCompact f.hom.hom.hom.left)
  have hφ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
      (x y : SchemeHomOver t H.X.hom) :
      schemeHomOverComp (L.mul t x y) φ =
        L.mul t (schemeHomOverComp x φ) (schemeHomOverComp y φ) :=
    relative_mul_comp_of_native f t x y
  obtain ⟨LP, hi, ha⟩ :=
    AbelianVarieties.NOSProofs.Subgroups.MonoClosedImmersion.exists_law_image L L φ hφ
  let g := φ.1.imageι ≫ H.X.hom
  let i' : SchemeHomOver g H.X.hom := ⟨φ.1.imageι, rfl⟩
  let a' : SchemeHomOver H.X.hom g := ⟨φ.1.toImage, by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, φ.2]⟩
  have hc : LP.IsCommutative := by
    intro T t x y
    apply (AbelianVarieties.NOSProofs.Subgroups.MonoClosedImmersion.injective_comp_ιPt φ t)
    exact (hi t x y).trans ((relativeGroupLawOfBundledCommGrp_comm H t _ _).trans
      (hi t y x).symm)
  let P := RelativeNativeMarkDraft.nativeOfLaw LP hc
  have hmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t g) :
      (relativeGroupLawOfBundledCommGrp P).mul t x y = LP.mul t x y :=
    relativeGroupLawOfGrpObj_grpObjOverMk_mul LP t x y
  have hi' {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t g) :
      schemeHomOverComp ((relativeGroupLawOfBundledCommGrp P).mul t x y) i' =
        L.mul t (schemeHomOverComp x i') (schemeHomOverComp y i') := by
    rw [hmul]
    exact hi t x y
  have ha' {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t H.X.hom) :
      schemeHomOverComp (L.mul t x y) a' =
        (relativeGroupLawOfBundledCommGrp P).mul t (schemeHomOverComp x a') (schemeHomOverComp y a') := by
    exact (ha t x y).trans (hmul t (schemeHomOverComp x a') (schemeHomOverComp y a')).symm
  let i := NativeHomRelativeCoreDraft.nativeHomFromRelative P H i' hi'
  let a := NativeHomRelativeCoreDraft.nativeHomFromRelative H P a' ha'
  refine ⟨P, a, i, ?_, ?_, ?_, ?_⟩
  · apply CommGrp.hom_ext
    apply Over.OverMorphism.ext
    exact φ.1.toImage_imageι
  · exact inferInstanceAs (IsClosedImmersion φ.1.imageι)
  · exact AbelianVarieties.NOSProofs.Subgroups.FlatImage.isSchemeTheoreticallyDominant_toImage φ
  · exact inferInstanceAs (QuasiCompact φ.1.toImage)

end
end DotTwoMerel.NativeImageFormationDraft

end Src_DotTwoNativeImageFormationDraft

section Src_DotTwoNeronFixedModelPointLiftDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra EtaleFundamentalGroups.Inertia

namespace DotTwoMerel

universe u

private noncomputable local instance s4NIIA {A K L : Type*}
    [CommRing A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra.IsAlgebraic K L] :
    MulSemiringAction (L ≃ₐ[K] L) (integralClosure A L) :=
  normalizationInertiaImageAction A K L

private theorem specAlgebraMap_comp_of_tower
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] :
    Spec.algebraMap S T ≫ Spec.algebraMap R S = Spec.algebraMap R T := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h : R →+* T => Spec.map (CommRingCat.ofHom h))
    (IsScalarTower.algebraMap_eq R S T).symm

private theorem torsionPoint_retag
    {R : Type u} [CommRing R] {X T : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) {a b : T ⟶ Spec (CommRingCat.of R)}
    (h : a = b) (n : ℕ) (x : SchemeHomOver a f) (hx : L.IsTorsionPoint a n x) :
    L.IsTorsionPoint b n ⟨x.1, x.2.trans h⟩ := by
  subst b
  exact hx

private theorem baseChangePointToBase_nsmul
    {R K : Type u} [CommRing R] [CommRing K]
    {X T : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (i : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (t : T ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    (x : SchemeHomOver t (RelativeGroupLaw.baseChangeStr i f)) :
    RelativeGroupLaw.baseChangePointToBase i ((L.baseChange i).nsmul t n x) =
      L.nsmul (t ≫ i) n (RelativeGroupLaw.baseChangePointToBase i x) := by
  induction n with
  | zero => exact RelativeGroupLaw.baseChangePointToBase_one i L t
  | succ n ih =>
    rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ,
      RelativeGroupLaw.baseChangePointToBase_mul, ih]

theorem neron_point_valuation_torsion_lift_of_fixed_model_point
    {R K Ω : Type u} [CommRing R] [IsDomain R] [CharZero R]
    [IsDiscreteValuationRing R] [Field K] [Field Ω]
    [Algebra R K] [IsFractionRing R K] [Algebra K Ω] [Algebra R Ω]
    [IsScalarTower R K Ω] [IsGalois K Ω]
    (Q : Ideal (integralClosure R Ω)) [Q.IsMaximal] [Q.LiesOver (IsLocalRing.maximalIdeal R)]
    [(Q.inertia (Ω ≃ₐ[K] Ω)).Normal]
    (V : ValuationSubring Ω) [Algebra R V] [IsScalarTower R V Ω]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f]
    [IsProper (RelativeGroupLaw.genericFibreStr K f)]
    [Smooth (RelativeGroupLaw.genericFibreStr K f)]
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (hN : NeronUniqueExtension R K f)
    (n : ℕ) (hn : IsUnit (n : K)) :
    let j := Spec.algebraMap V Ω
    let t := Spec.algebraMap R V
    ∀ (p : SchemeHomOver (j ≫ t) f), L.IsTorsionPoint (j ≫ t) n p →
      (∀ (σ : Ω ≃ₐ[K] Ω), σ ∈ Q.inertia (Ω ≃ₐ[K] Ω) →
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.1 = p.1) →
      ∃ x : SchemeHomOver t f, L.IsTorsionPoint t n x ∧ j ≫ x.1 = p.1 := by
  intro j t p hp hfix
  let i := specGenericFibreInclusion R K
  let τ := Spec.algebraMap K Ω
  let LG := L.genericFibre K
  have hτ : (j ≫ t) = τ ≫ i :=
    (specAlgebraMap_comp_of_tower (R := R) (S := ↥V) (T := Ω)).trans
      (specAlgebraMap_comp_of_tower (R := R) (S := K) (T := Ω)).symm
  let p₀ : SchemeHomOver (τ ≫ i) f := ⟨p.1, p.2.trans hτ⟩
  have hp₀ : L.IsTorsionPoint (τ ≫ i) n p₀ := torsionPoint_retag L hτ n p hp
  let y := RelativeGroupLaw.baseChangePointOfBase i p₀
  have hb : RelativeGroupLaw.baseChangePointToBase i y = p₀ :=
    RelativeGroupLaw.baseChangePointToBase_ofBase i p₀
  have hy : LG.IsTorsionPoint τ n y := by
    change LG.nsmul τ n y = LG.one τ
    apply (RelativeGroupLaw.baseChangePointEquiv i τ).injective
    change RelativeGroupLaw.baseChangePointToBase i (LG.nsmul τ n y) =
      RelativeGroupLaw.baseChangePointToBase i (LG.one τ)
    rw [baseChangePointToBase_nsmul, RelativeGroupLaw.baseChangePointToBase_one, hb]
    exact hp₀
  have hyproj : y.1 ≫ pullback.fst f i = p.1 := congrArg Subtype.val hb
  have hyfix (σ : Ω ≃ₐ[K] Ω) (hσ : σ ∈ Q.inertia (Ω ≃ₐ[K] Ω)) :
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ y.1 = y.1 := by
    have hσK : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ τ = τ := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun h : K →+* Ω => Spec.map (CommRingCat.ofHom h))
        (RingHom.ext σ.commutes)
    apply pullback.hom_ext
    · rw [Category.assoc, hyproj]
      exact hfix σ hσ
    · rw [Category.assoc, y.2]
      exact hσK
  have hLGc : LG.IsCommutative := RelativeGroupLaw.IsCommutative.baseChange i hc
  letI : IsFiniteEtale (LG.schemeKerStr n) := LG.isFiniteEtale_schemeKerStr_of_isUnit hLGc n hn
  let Z := FiniteEtale.mk (LG.schemeKerStr n)
  let e := (LG.one (𝟙 (Spec (CommRingCat.of K)))).1
  have hm : Mono e := by
    have : Mono (e ≫ RelativeGroupLaw.genericFibreStr K f) := by
      rw [show e ≫ RelativeGroupLaw.genericFibreStr K f = 𝟙 _ from
        (LG.one (𝟙 _)).2]
      infer_instance
    exact mono_of_mono e (RelativeGroupLaw.genericFibreStr K f)
  let k := pullback.fst (LG.schemeNsmul n) e
  letI : Mono k := inferInstanceAs (Mono (pullback.fst (LG.schemeNsmul n) e))
  let y₁ := LG.torsionSubsetEquivSchemeKerPoints τ n ⟨y, hy⟩
  let yZ : Over.mk τ ⟶ Z.toComma := Over.homMk y₁.1 y₁.2
  have hy₁ : y₁.1 ≫ k = y.1 := LG.torsionSubsetEquivSchemeKerPoints_comp_fst τ n ⟨y, hy⟩
  have hyZ : ∀ (σ : Ω ≃ₐ[K] Ω), σ ∈ Q.inertia (Ω ≃ₐ[K] Ω) →
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ yZ.left = yZ.left := by
    intro σ hσ
    apply (cancel_mono k).mp
    change (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ y₁.1) ≫ k = y₁.1 ≫ k
    rw [Category.assoc, hy₁]
    exact hyfix σ hσ
  let q := k ≫ pullback.fst f i
  have hq : q ≫ f = Z.hom ≫ Spec.algebraMap R K := by
    change (k ≫ pullback.fst f i) ≫ f = LG.schemeKerStr n ≫ i
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun z => z ≫ i)
      (LG.endKerι_comp_base (LG.nsmul (RelativeGroupLaw.genericFibreStr K f) n
        RelativeGroupLaw.idPoint))
  have hyp : yZ.left ≫ q = p.1 := by
    change y₁.1 ≫ k ≫ pullback.fst f i = p.1
    rw [← Category.assoc, hy₁]
    exact congrArg Subtype.val hb
  exact neron_point_valuation_torsion_lift_of_fixed_finiteCoverPoint Q V L hN n Z q hq
    yZ hyZ p hp hyp

end DotTwoMerel

end Src_DotTwoNeronFixedModelPointLiftDraft

section Src_DotTwoNeronModelAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

namespace DotTwoMerel
universe u
noncomputable section
variable {S η : Scheme.{u}} (j : η ⟶ S)
variable (N : CommGrp (Over S)) [Smooth N.X.hom]
variable (Aη : CommGrp (Over η))
variable (i : ((Over.pullback j).mapCommGrp.obj N) ≅ Aη)
variable (mp : ∀ (T : Over S), Smooth T.hom →
  Function.Bijective (fun x : T ⟶ N.X => (Over.pullback j).map x ≫ ((CommGrp.forget (Over η)).mapIso i).hom))

include mp in
theorem neronNativeRestrictionBijective (T : Over S) (hT : Smooth T.hom) :
    Function.Bijective ((Over.pullback j).map : (T ⟶ N.X) → _) := by
  constructor
  · intro x y h
    exact (mp T hT).1 (congrArg (fun x => x ≫ ((CommGrp.forget (Over η)).mapIso i).hom) h)
  · intro y
    obtain ⟨x, hx⟩ := (mp T hT).2 (y ≫ ((CommGrp.forget (Over η)).mapIso i).hom)
    exact ⟨x, (cancel_mono ((CommGrp.forget (Over η)).mapIso i).hom).mp hx⟩

def neronModelNativeEndRestriction : End N ≃* End Aη :=
  neronEndRestrictionEquiv (Over.pullback j) N Aη i
    (neronNativeRestrictionBijective j N Aη i mp N.X inferInstance)
    (neronNativeRestrictionBijective j N Aη i mp (𝟙_ (Over S))
      (by rw [Over.tensorUnit_hom]; let _ : IsOpenImmersion (𝟙 S) := IsOpenImmersion.of_isIso _; exact SmoothOfRelativeDimension.smooth 0 _)).1
    (neronNativeRestrictionBijective j N Aη i mp (N.X ⊗ N.X)
      (by rw [Over.tensorObj_hom]; infer_instance)).1

theorem neronModelNativeEndRestriction_symm_product (x y : End Aη) :
    (neronModelNativeEndRestriction j N Aη i mp).symm (nativeGroupEndProduct x y) =
      nativeGroupEndProduct ((neronModelNativeEndRestriction j N Aη i mp).symm x)
        ((neronModelNativeEndRestriction j N Aη i mp).symm y) := by
  exact neronEndRestrictionEquiv_symm_product (Over.pullback j) N Aη i _ _ _ x y

end
end DotTwoMerel

end Src_DotTwoNeronModelAction

section Src_DotTwoNeronPort274

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_isProper

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

end OModulePresheaf_cechFinite_of_isProper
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
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_of_isProper
universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
      [IsProper π]
    (F : OModulePresheaf π) (hc : F.IsCoherent) (hq : F.IsQuasicoherent) (K :
      V.OrderedAffineCover) :
    F.CechFinite K := by
  refine AlgebraicGeometry.OModulePresheaf.cechFinite_of_forall_integral π K ?_ ⊤ F hc hq ?_
  · intro Z₀ _ hint ih0
    have := hint
    have : IsProper ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π) := inferInstance
    exact (AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_iff
        (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι (OModulePresheaf.unit _) K).mpr
      (AlgebraicGeometry.OModulePresheaf.cechFinite_unit_of_isIntegral_of_ih
        ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π) (K.preimage _)
        fun F' hc' hq' Y' hY' hs' =>
          AlgebraicGeometry.OModulePresheaf.cechFinite_preimage_of_ih π K ih0 F' hc' hq' Y' hY' hs')
  · intro U hU
    have hUbot : (U : V.Opens) = ⊥ :=
      le_bot_iff.mp fun x hx => (Set.ext_iff.mp hU x).mp ⟨hx, trivial⟩
    have : Subsingleton Γ(V, U.1) := hUbot ▸ (inferInstance : Subsingleton Γ(V, (⊥ : V.Opens)))
    exact Module.subsingleton Γ(V, U.1) _
end

end Src_DotTwoNeronPort274

section Src_DotTwoPositiveCharMultiplicationDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open GoodReductionJacobian GoodReductionJacobian.RelativeGroupLaw

namespace DotTwoMerel.PositiveCharMultiplicationDraft

noncomputable section

universe u

theorem isFinite_schemeKerStr_of_ne_zero
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} [IsProper f]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeKerStr n) := by
  let β : SchemeHomOver f f := L.nsmul f n RelativeGroupLaw.idPoint
  have hβ : RelativeGroupLaw.IsHom L L β := L.pointEval_nsmul_mul hc n
  obtain ⟨LK, hLK, hLKcomm, -, -⟩ := ActualKernelLawDraft.exists_kerLaw L L β hβ
  let _ : IsProper (L.schemeNsmul n ≫ f) := by
    rw [L.schemeNsmul_over]
    infer_instance
  let _ : IsProper (L.schemeNsmul n) := IsProper.of_comp _ f
  let _ : IsProper (L.schemeKerStr n) := inferInstanceAs
    (IsProper (pullback.snd (L.schemeNsmul n) (L.one (𝟙 _)).1))
  obtain ⟨N, i, LN, d, hci, hIrr, hsm, -, -, -, hdim, hi, hcLN, S, hS, hcov⟩ :=
    ReducedIdentityPortDraft.exists_reduced_identity_component k
      (f := L.schemeKerStr n) LK
  let _ : IsClosedImmersion i := hci
  let _ : IrreducibleSpace N := hIrr
  let _ : SmoothOfRelativeDimension d (i ≫ L.schemeKerStr n) := hsm
  let _ : Smooth (i ≫ L.schemeKerStr n) := SmoothOfRelativeDimension.smooth d _
  let _ : IsIntegral N := isIntegral_of_smooth_of_preconnectedSpace (i ≫ L.schemeKerStr n)
  let a : SchemeHomOver (i ≫ L.schemeKerStr n) (L.schemeKerStr n) := ⟨i, rfl⟩
  let j := schemeHomOverComp a (ActualKernelLawDraft.kerIncl L β)
  have hj : j.1 = i ≫ pullback.fst (L.schemeNsmul n) (L.one (𝟙 _)).1 := rfl
  have ha : RelativeGroupLaw.IsHom LN LK a := hi
  exact MultiplicationFiniteReceiverDraft.finite_actual_multiplication_kernel_from_cover
    p L n hn LK i LN (hcLN (hLKcomm hc)) d hdim j hj (ha.comp hLK) S hS hcov

theorem finite_and_surjective_schemeNsmul_of_ne_zero
    {k : Type u} [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} [IsProper f] [IsIntegral A]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (d n : ℕ)
    [SmoothOfRelativeDimension d f] (hdim : topologicalKrullDim A = d) (hn : n ≠ 0) :
    IsFinite (L.schemeNsmul n) ∧ Surjective (L.schemeNsmul n) := by
  let β : SchemeHomOver f f := L.nsmul f n RelativeGroupLaw.idPoint
  let _ : IsFinite (L.schemeKerStr n) := isFinite_schemeKerStr_of_ne_zero p L hc n hn
  let _ : IsFinite (L.endKerStr β) := inferInstanceAs (IsFinite (L.schemeKerStr n))
  have hfin : IsFinite β.1 :=
    RelativeGroupLaw.isFinite_of_isFinite_endKerStr k f L β (L.pointEval_nsmul_mul hc n)
  let _ : IsFinite (L.schemeNsmul n) := hfin
  exact ⟨hfin, MultiplicationFiniteReceiverDraft.finite_endomorphism_surjective
    f d hdim (L.schemeNsmul n)⟩

theorem finite_and_surjective_schemeNsmul_algClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} [IsProper f] [IsIntegral A]
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (d n : ℕ)
    [SmoothOfRelativeDimension d f] (hdim : topologicalKrullDim A = d) (hn : n ≠ 0) :
    IsFinite (L.schemeNsmul n) ∧ Surjective (L.schemeNsmul n) := by
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · let _ : Fact (ringChar k).Prime := ⟨hp⟩
    exact finite_and_surjective_schemeNsmul_of_ne_zero (ringChar k) L hc d n hdim hn
  · let _ : CharP k 0 := h0 ▸ inferInstanceAs (CharP k (ringChar k))
    let _ : CharZero k := CharP.charP_to_charZero k
    let _ : Smooth f := SmoothOfRelativeDimension.smooth d f
    let _ : IsFiniteEtale (L.schemeNsmul n) :=
      L.isFiniteEtale_schemeNsmul_of_isUnit hc n (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
    exact ⟨inferInstance, MultiplicationFiniteReceiverDraft.finite_endomorphism_surjective
      f d hdim (L.schemeNsmul n)⟩

end
end DotTwoMerel.PositiveCharMultiplicationDraft

end Src_DotTwoPositiveCharMultiplicationDraft

section Src_DotTwoTamePort084

noncomputable section

open Polynomial
open UniqueFactorizationMonoid

namespace DiscreteValuationField

theorem polynomial_isPrimitive_of_residue_ne_zero
    {R : Type*} [CommRing R] [IsLocalRing R]
    {f : Polynomial R}
    (hf : f.map (IsLocalRing.residue R) ≠ 0) :
    f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  apply (IsLocalRing.residue_ne_zero_iff_isUnit r).mp
  intro hrzero
  rcases hr with ⟨q, hq⟩
  apply hf
  rw [hq, Polynomial.map_mul]
  rw [Polynomial.map_C, hrzero, map_zero, zero_mul]

theorem exists_isUnit_coeff_of_isPrimitive
    {K : Type*} [Field K] (V : ValuationSubring K)
    {f : Polynomial V} (hf : f.IsPrimitive) :
    ∃ i : ℕ, IsUnit (f.coeff i) := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  obtain ⟨i, hi, himax⟩ :=
    f.support.exists_max_image
      (fun n => V.valuation ((f.coeff n : V) : K))
      (Polynomial.support_nonempty.mpr hf0)
  refine ⟨i, hf (f.coeff i) ?_⟩
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro n
  by_cases hnzero : f.coeff n = 0
  · rw [hnzero]
    exact dvd_zero _
  · have hn : n ∈ f.support :=
      Polynomial.mem_support_iff.mpr hnzero
    obtain ⟨z, hz⟩ :=
      (V.valuation_le_iff
        ((f.coeff n : V) : K) ((f.coeff i : V) : K)).mp
        (himax n hn)
    refine ⟨z, ?_⟩
    apply V.subtype_injective
    change ((f.coeff n : V) : K) =
      ((f.coeff i : V) : K) * (z : K)
    rw [mul_comm, hz]

theorem polynomial_residue_ne_zero_of_isPrimitive
    {K : Type*} [Field K] (V : ValuationSubring K)
    {f : Polynomial V} (hf : f.IsPrimitive) :
    f.map (IsLocalRing.residue V) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_isUnit_coeff_of_isPrimitive V hf
  intro hzero
  have hcoeff := congrArg (fun p => p.coeff i) hzero
  change (f.map (IsLocalRing.residue V)).coeff i =
    (0 : Polynomial (IsLocalRing.ResidueField V)).coeff i at hcoeff
  rw [Polynomial.coeff_map] at hcoeff
  simp only [Polynomial.coeff_zero] at hcoeff
  exact ((IsLocalRing.residue_ne_zero_iff_isUnit (f.coeff i)).2 hi) hcoeff

theorem associated_multiset_map_prod_of_forall
    {I M : Type*} [CommMonoid M]
    (s : Multiset I) (f g : I → M)
    (h : ∀ i ∈ s, Associated (f i) (g i)) :
    Associated (s.map f).prod (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => exact Associated.refl 1
  | cons i s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (h i (Multiset.mem_cons_self i s)).mul_mul
        (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

theorem associated_of_isPrimitive_of_map_associated
    {K : Type*} [Field K] (V : ValuationSubring K)
    {f g : Polynomial V} (hf : f.IsPrimitive) (hg : g.IsPrimitive)
    (hassoc : Associated (f.map V.subtype) (g.map V.subtype)) :
    Associated f g := by
  classical
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨c, hcunit, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hscalar :
      f.map V.subtype * Polynomial.C c = g.map V.subtype := by
    rw [hcu]
    exact hu
  obtain ⟨i, hfi⟩ := exists_isUnit_coeff_of_isPrimitive V hf
  obtain ⟨uf, huf⟩ := hfi
  let cV : V := (uf⁻¹ : Vˣ) * g.coeff i
  have hicoeff := congrArg (fun P : Polynomial K => P.coeff i) hscalar
  change (f.map V.subtype * Polynomial.C c).coeff i =
    (g.map V.subtype).coeff i at hicoeff
  rw [Polynomial.coeff_mul_C] at hicoeff
  simp only [Polynomial.coeff_map] at hicoeff
  change ((f.coeff i : V) : K) * c =
    ((g.coeff i : V) : K) at hicoeff
  have hcV : ((cV : V) : K) = c := by
    dsimp [cV]
    change (((uf⁻¹ : Vˣ) : V) : K) * ((g.coeff i : V) : K) = c
    rw [← hicoeff, ← huf]
    have hinvV : ((uf⁻¹ : Vˣ) : V) * (uf : V) = 1 := Units.inv_mul uf
    have hinvK := congrArg V.subtype hinvV
    change (((uf⁻¹ : Vˣ) : V) : K) * ((uf : V) : K) = 1 at hinvK
    rw [← mul_assoc, hinvK, one_mul]
  obtain ⟨j, hgj⟩ := exists_isUnit_coeff_of_isPrimitive V hg
  have hjcoeff := congrArg (fun P : Polynomial K => P.coeff j) hscalar
  change (f.map V.subtype * Polynomial.C c).coeff j =
    (g.map V.subtype).coeff j at hjcoeff
  rw [Polynomial.coeff_mul_C] at hjcoeff
  simp only [Polynomial.coeff_map] at hjcoeff
  change ((f.coeff j : V) : K) * c =
    ((g.coeff j : V) : K) at hjcoeff
  have hjV : f.coeff j * cV = g.coeff j := by
    apply V.subtype_injective
    change ((f.coeff j : V) : K) * ((cV : V) : K) =
      ((g.coeff j : V) : K)
    rw [hcV]
    exact hjcoeff
  have hcVunit : IsUnit cV := by
    apply isUnit_of_mul_isUnit_right
    rw [hjV]
    exact hgj
  have hfg : f * Polynomial.C cV = g := by
    apply Polynomial.map_injective V.subtype V.subtype_injective
    rw [Polynomial.map_mul, Polynomial.map_C]
    change f.map V.subtype * Polynomial.C ((cV : V) : K) =
      g.map V.subtype
    rw [hcV]
    exact hscalar
  exact
    (associated_mul_unit_right f (Polynomial.C cV)
      (Polynomial.isUnit_C.mpr hcVunit)).trans
      (Associated.of_eq hfg)

theorem isPrimitive_mul_of_valuationSubring
    {K : Type*} [Field K] (V : ValuationSubring K)
    {f g : Polynomial V} (hf : f.IsPrimitive) (hg : g.IsPrimitive) :
    (f * g).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_contentIdeal_eq_top] at hf hg ⊢
  exact Polynomial.contentIdeal_mul_eq_top_of_contentIdeal_eq_top hf hg

theorem isPrimitive_finset_prod_of_valuationSubring
    {K I : Type*} [Field K] (V : ValuationSubring K)
    (s : Finset I) (f : I → Polynomial V)
    (hf : ∀ i ∈ s, (f i).IsPrimitive) :
    (∏ i ∈ s, f i).IsPrimitive := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Polynomial.isPrimitive_one
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isPrimitive_mul_of_valuationSubring V
        (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem isPrimitive_multiset_prod_of_valuationSubring
    {K : Type*} [Field K] (V : ValuationSubring K)
    (s : Multiset (Polynomial V))
    (hs : ∀ f ∈ s, f.IsPrimitive) :
    s.prod.IsPrimitive := by
  induction s using Multiset.induction_on with
  | empty => exact Polynomial.isPrimitive_one
  | cons f s ih =>
      rw [Multiset.prod_cons]
      exact isPrimitive_mul_of_valuationSubring V
        (hs f (Multiset.mem_cons_self f s))
        (ih (fun g hg => hs g (Multiset.mem_cons_of_mem hg)))

theorem exists_primitive_irreducible_lift_of_irreducible
    {K : Type*} [Field K] (V : ValuationSubring K)
    {p : Polynomial K} (hp : Irreducible p) :
    ∃ q : Polynomial V,
      q.IsPrimitive ∧ Irreducible q ∧
        Associated (q.map V.subtype) p := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨i, hi, himax⟩ :=
    p.support.exists_max_image (fun n => V.valuation (p.coeff n))
      (Polynomial.support_nonempty.mpr hp0)
  let a : K := p.coeff i
  have ha : a ≠ 0 := by
    simpa [a, Polynomial.mem_support_iff] using hi
  let coeffV : ℕ → V := fun n =>
    if hn : n ∈ p.support then
      ⟨p.coeff n / a, by
        obtain ⟨z, hz⟩ :=
          (V.valuation_le_iff (p.coeff n) a).mp (himax n hn)
        have hzdiv : p.coeff n / a = (z : K) := by
          rw [← hz]
          simp [ha]
        rw [hzdiv]
        exact z.2⟩
    else 0
  let q : Polynomial V :=
    ∑ n ∈ p.support, Polynomial.monomial n (coeffV n)
  have hqcoeffV (n : ℕ) : q.coeff n = coeffV n := by
    dsimp only [q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · exact Polynomial.coeff_monomial_same n (coeffV n)
    · intro j _ hj
      exact Polynomial.coeff_monomial_of_ne _ hj.symm
    · intro hn
      simp only [Polynomial.coeff_monomial_same, coeffV, dite_eq_right hn]
  have hqcoeff (n : ℕ) :
      ((q.coeff n : V) : K) = p.coeff n / a := by
    rw [hqcoeffV]
    by_cases hn : n ∈ p.support
    · have hcoeffne : p.coeff n ≠ 0 :=
        Polynomial.mem_support_iff.mp hn
      simp [coeffV, hcoeffne]
    · have hcoeffzero : p.coeff n = 0 :=
        Polynomial.notMem_support_iff.mp hn
      simp [coeffV, hcoeffzero]
  have hqcoeffi : q.coeff i = 1 := by
    apply V.subtype_injective
    simpa [a, ha] using hqcoeff i
  have hqprim : q.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨s, hs⟩
    apply IsUnit.of_mul_eq_one (s.coeff i)
    calc
      r * s.coeff i = (Polynomial.C r * s).coeff i :=
        (Polynomial.coeff_C_mul s).symm
      _ = q.coeff i := by rw [← hs]
      _ = 1 := hqcoeffi
  have hqmap : q.map V.subtype = Polynomial.C a⁻¹ * p := by
    ext n
    rw [Polynomial.coeff_map]
    change ((q.coeff n : V) : K) = _
    rw [hqcoeff]
    rw [Polynomial.coeff_C_mul, div_eq_mul_inv, mul_comm]
  have hunitC : IsUnit (Polynomial.C a⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero ha))
  have hqassoc : Associated (q.map V.subtype) p :=
    (Associated.of_eq hqmap).trans
      (associated_unit_mul_left p (Polynomial.C a⁻¹) hunitC)
  have hqirrMap : Irreducible (q.map V.subtype) :=
    hqassoc.symm.irreducible hp
  have hqirr : Irreducible q :=
    hqprim.irreducible_of_irreducible_map_of_injective
      V.subtype_injective hqirrMap
  exact ⟨q, hqprim, hqirr, hqassoc⟩

theorem primitive_associated_prod_primitive_irreducible_map_factors
    {K : Type*} [Field K] (V : ValuationSubring K)
    (f : Polynomial V) (hf : f.IsPrimitive) :
    ∃ factors : Multiset (Polynomial V),
      (∀ Q ∈ factors, Q.IsPrimitive ∧ Irreducible (Q.map V.subtype)) ∧
        Associated factors.prod f := by
  classical
  let fk : Polynomial K := f.map V.subtype
  have hfk0 : fk ≠ 0 :=
    (Polynomial.map_ne_zero_iff V.subtype_injective).2 hf.ne_zero
  let S : Multiset (Polynomial K) := normalizedFactors fk
  have hlift : ∀ q : Polynomial K, q ∈ S →
      ∃ Q : Polynomial V,
        Q.IsPrimitive ∧ Irreducible Q ∧ Associated (Q.map V.subtype) q := by
    intro q hq
    have hqS : q ∈ normalizedFactors fk := by simpa [S] using hq
    have hqirr : Irreducible q :=
      (Polynomial.mem_normalizedFactors_iff hfk0).1 hqS |>.1
    exact exists_primitive_irreducible_lift_of_irreducible V hqirr
  choose lift hlift_prim hlift_irr hlift_assoc using hlift
  let factors : Multiset (Polynomial V) :=
    S.attach.map (fun q => lift q.1 q.2)
  have hfactors : ∀ Q ∈ factors,
      Q.IsPrimitive ∧ Irreducible (Q.map V.subtype) := by
    intro Q hQ
    rcases Multiset.mem_map.mp hQ with ⟨q, hq, rfl⟩
    have hqmem : q.1 ∈ S := q.2
    have hqS : q.1 ∈ normalizedFactors fk := by
      simpa [S] using hqmem
    exact ⟨hlift_prim q.1 hqmem,
      (hlift_assoc q.1 hqmem).symm.irreducible
        ((Polynomial.mem_normalizedFactors_iff hfk0).1 hqS |>.1)⟩
  have hmapAssoc :
      Associated
        (factors.map (Polynomial.map V.subtype)).prod S.prod := by
    have h := associated_multiset_map_prod_of_forall S.attach
      (fun q => (lift q.1 q.2).map V.subtype) (fun q => q.1)
      (fun q _ => hlift_assoc q.1 q.2)
    simpa [factors] using h
  have hprodMapAssoc :
      Associated (factors.prod.map V.subtype) S.prod := by
    simpa only [Polynomial.map_multiset_prod] using hmapAssoc
  have hlc0 : fk.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hfk0
  have hCunit : IsUnit (Polynomial.C fk.leadingCoeff) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc0)
  have hSprod :
      Polynomial.C fk.leadingCoeff * S.prod = fk := by
    simpa [S] using Polynomial.leadingCoeff_mul_prod_normalizedFactors fk
  have hSassoc : Associated S.prod fk :=
    (associated_unit_mul_right S.prod
      (Polynomial.C fk.leadingCoeff) hCunit).trans
      (Associated.of_eq hSprod)
  have hprodprim : factors.prod.IsPrimitive :=
    isPrimitive_multiset_prod_of_valuationSubring V factors
      (fun Q hQ => (hfactors Q hQ).1)
  refine ⟨factors, hfactors, ?_⟩
  exact associated_of_isPrimitive_of_map_associated
    V hprodprim hf (hprodMapAssoc.trans hSassoc)

end DiscreteValuationField

end

end Src_DotTwoTamePort084

section Src_DotTwoTorsionSectionActionDraft

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace DotTwoMerel
universe u

noncomputable def actOnGeometricLevel {K T : Type u} [Field K] [Field T] [Algebra K T]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (m : ℕ+) (g : T ≃ₐ[K] T)
    (x : ProCGroups.torsionLevel (L.AlgPoints hc T) m) :
    ProCGroups.torsionLevel (L.AlgPoints hc T) m :=
  ⟨g • x.val, by
    change (m:ℕ) • DistribSMul.toAddMonoidHom (L.AlgPoints hc T) g x.val = 0
    rw [← map_nsmul, x.property, map_zero]⟩

theorem torsionKernelSections_actOnGeometricLevel
    {K T : Type u} [Field K] [Field T] [Algebra K T]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (m : ℕ+) (hm : IsUnit ((m : ℕ) : K)) (g : T ≃ₐ[K] T)
    (x : ProCGroups.torsionLevel (L.AlgPoints hc T) m) :
    L.torsionLevelEquivKernelSections hc T m hm (actOnGeometricLevel L hc m g x) =
      g.toAlgHom.comp (L.torsionLevelEquivKernelSections hc T m hm x) := by
  let X := L.unitTorsionCover hc m hm
  let e := L.torsionLevelEquivUnitKernelPoints hc T m hm
  let z := actOnGeometricLevel L hc m g x
  have he : e z = AlgebraicGeometry.FiniteEtale.mapPointHom K T g X (e x) := by
    apply Over.OverMorphism.ext
    exact L.torsionLevelEquivAlgSchemeKerPoints_map hc g.toAlgHom m x z rfl
  change AlgebraicGeometry.FiniteEtale.pointHomAlgEquiv K T X (e z) =
    g.toAlgHom.comp (AlgebraicGeometry.FiniteEtale.pointHomAlgEquiv K T X (e x))
  rw [he, AlgebraicGeometry.FiniteEtale.pointHomAlgEquiv_mapPointHom]

theorem geometric_torsion_fixed_after_algClosed_extension
    {K C Ω : Type u} [Field K] [Field C] [Field Ω] [Algebra K C] [Algebra K Ω]
    [IsGalois K C] [IsAlgClosed C] [IsAlgClosed Ω]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)} [IsProper f] [Smooth f]
    (L : GoodReductionJacobian.RelativeGroupLaw K f) (hc : L.IsCommutative)
    (m : ℕ+) (hm : IsUnit ((m : ℕ) : K))
    (hC : ∀ (g : C ≃ₐ[K] C) (x : L.AlgPoints hc C), (m : ℕ) • x = 0 → g • x = x)
    (g : Ω ≃ₐ[K] Ω) (x : L.AlgPoints hc Ω) (hx : (m : ℕ) • x = 0) : g • x = x := by
  let X := L.unitTorsionCover hc m hm
  let B := Γ(X.left, ⊤)
  letI : Module.Finite K B := AlgebraicGeometry.FiniteEtale.sections_moduleFinite K X
  let eC := L.torsionLevelEquivKernelSections hc C m hm
  have hB (ψ : B →ₐ[K] C) (σ : C ≃ₐ[K] C) : σ.toAlgHom.comp ψ = ψ := by
    let t := eC.symm ψ
    have ht : actOnGeometricLevel L hc m σ t = t := Subtype.ext (hC σ t.val t.property)
    have he := torsionKernelSections_actOnGeometricLevel L hc m hm σ t
    change eC (actOnGeometricLevel L hc m σ t) = σ.toAlgHom.comp (eC t) at he
    rw [ht, show eC t = ψ from eC.apply_symm_apply ψ] at he
    exact he.symm
  let ι : C →ₐ[K] Ω := IsAlgClosed.lift
  let eΩ := L.torsionLevelEquivKernelSections hc Ω m hm
  let t : ProCGroups.torsionLevel (L.AlgPoints hc Ω) m := ⟨x, hx⟩
  let φ := eΩ t
  have hp : g.toAlgHom.comp φ = φ := by
    apply AlgHom.ext
    intro a
    obtain ⟨b, hb⟩ := finite_algHom_has_base_values_of_geometric_fixed ι hB φ a
    change g (φ a) = φ a
    rw [← hb, g.commutes]
  have he : eΩ (actOnGeometricLevel L hc m g t) = eΩ t :=
    (torsionKernelSections_actOnGeometricLevel L hc m hm g t).trans hp
  exact congrArg Subtype.val (eΩ.injective he)

end DotTwoMerel

end Src_DotTwoTorsionSectionActionDraft

section Src_DotTwoTorusCoordinateFamily

open AlgebraicGeometry AlgebraicGeometry.GroupSchemes
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace DotTwoMerel
universe u
noncomputable section

abbrev torusSpecTestAlgebra {k L : Type u} [CommRing k] [CommRing L]
    (t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) : Algebra k L :=
  (Spec.preimage t).hom.toAlgebra

theorem algebraTest_torusSpecTestAlgebra {k L : Type u} [CommRing k] [CommRing L]
    (t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) :
    let _ := torusSpecTestAlgebra t
    algebraTest (k := k) L = t :=
  Spec.map_preimage t

def torusSpecTestAlgHom {k L M : Type u} [CommRing k] [CommRing L] [CommRing M]
    {s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)}
    {t : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of k)}
    (a : L →+* M) (ha : Spec.map (CommRingCat.ofHom a) ≫ s = t) :
    let _ := torusSpecTestAlgebra s
    let _ := torusSpecTestAlgebra t
    L →ₐ[k] M := by
  let _ := torusSpecTestAlgebra s
  let _ := torusSpecTestAlgebra t
  refine { toRingHom := a, commutes' := ?_ }
  intro x
  have h := congrArg (fun j : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of k) =>
    Spec.preimage j) ha
  have hcomp : Spec.preimage s ≫ CommRingCat.ofHom a = Spec.preimage t := by
    simpa only [Spec.preimage_comp, Spec.preimage_map] using h
  exact congrArg (fun z : CommRingCat.of k ⟶ CommRingCat.of M => z.hom x) hcomp

def splitTorus_specCoordinateMap {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) {n : ℕ}
    (g : splitTorus k n ⟶ A) (i : Fin n) (L : Type u) [CommRing L]
    (t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)) :
    let _ := (relativeGroupLawOfBundledCommGrp A).pointGroup t
    Lˣ →* SchemeHomOver t A.X.hom := by
  let _ := torusSpecTestAlgebra t
  exact splitTorus_rebasedCoordinateMap A g L i (algebraTest_torusSpecTestAlgebra t)

theorem splitTorus_specCoordinateMap_natural {k : Type u} [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of k)))) {n : ℕ}
    (g : splitTorus k n ⟶ A) (i : Fin n) {L M : Type u}
    [CommRing L] [CommRing M]
    {s : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k)}
    {t : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of k)}
    (a : L →+* M) (ha : Spec.map (CommRingCat.ofHom a) ≫ s = t) (c : Lˣ) :
    splitTorus_specCoordinateMap A g i M t (Units.map a.toMonoidHom c) =
      GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom a)) ha
        (splitTorus_specCoordinateMap A g i L s c) := by
  let _ := torusSpecTestAlgebra s
  let _ := torusSpecTestAlgebra t
  exact splitTorus_rebasedCoordinateMap_natural A g i
    (algebraTest_torusSpecTestAlgebra s) (algebraTest_torusSpecTestAlgebra t)
    (Spec.map (CommRingCat.ofHom a)) ha (torusSpecTestAlgHom a ha) rfl c

end
end DotTwoMerel

end Src_DotTwoTorusCoordinateFamily
