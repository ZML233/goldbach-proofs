import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Connected.TotallyDisconnected
import Conjectures.Erdos.MerelMaximalWeil.M064
import Conjectures.Erdos.MerelMaximalWeil.M084
import Conjectures.Erdos.MerelMaximalWeil.M089
import Conjectures.Erdos.MerelMaximalWeil.M096
import Conjectures.Erdos.MerelMaximalWeil.M099

section Src_DotTwoActualAffineCoordinatesDraft

open AlgebraicGeometry CategoryTheory Opposite WithConv
open Algebra.TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

namespace DotTwoMerel.ActualAffineCoordinatesDraft
noncomputable section
universe u

abbrev CG (k : Type u) [Field k] := CommGrp (Over (Spec (CommRingCat.of k)))

private theorem isCocomm_of_commutative_hopfSpec
    (k C : Type u) [Field k] [CommRing C] [HopfAlgebra k C]
    (A : CG k)
    (e : (hopfSpec (CommRingCat.of k)).obj (op (CommHopfAlgCat.of k C)) ≅ A.toGrp) :
    Coalgebra.IsCocomm k C := by
  let V := (hopfSpec (CommRingCat.of k)).obj (op (CommHopfAlgCat.of k C))
  let eX : V.X ≅ A.X := (Grp.forget _).mapIso e
  let j : (Spec (CommRingCat.of C)).asOver (Spec (CommRingCat.of k)) ⟶ A.X :=
    e.hom.hom.hom
  let _ : IsIso j := inferInstanceAs (IsIso eX.hom)
  let _ : IsMonHom j := inferInstanceAs (IsMonHom e.hom.hom.hom)
  let l : C →ₐ[k] C ⊗[k] C := includeLeft
  let r : C →ₐ[k] C ⊗[k] C := includeRight
  let E := Spec.mapMulEquiv (R := k) (S := C) (T := C ⊗[k] C)
  have hc : toConv l * toConv r = toConv r * toConv l := by
    apply E.injective
    apply (cancel_mono j).mp
    calc
      E (toConv l * toConv r) ≫ j = (E (toConv l) * E (toConv r)) ≫ j :=
        congrArg (fun z => z ≫ j) (map_mul E _ _)
      _ = (E (toConv l) ≫ j) * (E (toConv r) ≫ j) := MonObj.mul_comp _ _ j
      _ = (E (toConv r) ≫ j) * (E (toConv l) ≫ j) := mul_comm _ _
      _ = (E (toConv r) * E (toConv l)) ≫ j := (MonObj.mul_comp _ _ j).symm
      _ = E (toConv r * toConv l) ≫ j := (congrArg (fun z => z ≫ j) (map_mul E _ _)).symm
  have hL : productMap l r = AlgHom.id k (C ⊗[k] C) := by
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [l, r, includeLeft_apply, includeRight_apply, tmul_mul_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hR : productMap r l = (Algebra.TensorProduct.comm k C C).toAlgHom := by
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [l, r, includeLeft_apply, includeRight_apply, tmul_mul_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hprod := congrArg WithConv.ofConv hc
  simp only [AlgHom.convMul_def, WithConv.ofConv_toConv, ← AlgHom.comp_assoc,
    ← productMap_eq_comp_map, hL, hR, AlgHom.id_comp] at hprod
  constructor
  apply LinearMap.ext
  intro x
  exact (AlgHom.congr_fun hprod x).symm

structure ActualAffineCoordinates {k : Type u} [Field k] (A : CG k) where
  C : Type u
  [ringC : CommRing C]
  [hopfC : HopfAlgebra k C]
  [cocommC : Coalgebra.IsCocomm k C]
  iso : affineFrobeniusCommGrp k C ≅ A

instance ActualAffineCoordinates.s4inst0 {k : Type u} [Field k] {A : CG k} (T : ActualAffineCoordinates A) :
    CommRing T.C := T.ringC

instance ActualAffineCoordinates.s4inst1 {k : Type u} [Field k] {A : CG k} (T : ActualAffineCoordinates A) :
    HopfAlgebra k T.C := T.hopfC

instance ActualAffineCoordinates.s4inst2 {k : Type u} [Field k] {A : CG k} (T : ActualAffineCoordinates A) :
    Coalgebra.IsCocomm k T.C := T.cocommC

theorem exists_actual_affine_coordinates {k : Type u} [Field k] (A : CG k)
    (ha : IsAffine A.X.left) : Nonempty (ActualAffineCoordinates A) := by
  obtain ⟨H, ⟨e⟩⟩ := (essImage_hopfSpec (R := CommRingCat.of k) (G := A.toGrp)).mpr ha
  let C : Type u := H.unop
  let _ : CommRing C := inferInstanceAs (CommRing H.unop)
  let _ : HopfAlgebra k C := inferInstanceAs (HopfAlgebra k H.unop)
  have ei : (hopfSpec (CommRingCat.of k)).obj (op (CommHopfAlgCat.of k C)) ≅ A.toGrp := e
  let _ : Coalgebra.IsCocomm k C := isCocomm_of_commutative_hopfSpec k C A ei
  let ec : affineFrobeniusCommGrp k C ≅ A :=
    (CommGrp.fullyFaithfulForget₂Grp (Over (Spec (CommRingCat.of k)))).preimageIso ei
  exact ⟨⟨C, ec⟩⟩

end
end DotTwoMerel.ActualAffineCoordinatesDraft

end Src_DotTwoActualAffineCoordinatesDraft

section Src_DotTwoFinitePowerKernelRigidityDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace DotTwoMerel
noncomputable section
universe u

private abbrev basePoint (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of k)))

abbrev nativePowerKernel {k : Type u} [Field k]
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) (m : ℕ) : Scheme.{u} :=
  pullback (((𝟙 B.X) ^ m).left) ((1 : basePoint k ⟶ B.X).left)

abbrev nativePowerKernelStr {k : Type u} [Field k]
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) (m : ℕ) :
    nativePowerKernel B m ⟶ Spec (CommRingCat.of k) :=
  pullback.snd (((𝟙 B.X) ^ m).left) ((1 : basePoint k ⟶ B.X).left)

theorem nativePower_eq_relativeSchemeNsmul {k : Type u} [Field k]
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) (m : ℕ) :
    ((𝟙 B.X) ^ m).left = (relativeGroupLawOfBundledCommGrp B).schemeNsmul m := by
  let L := relativeGroupLawOfBundledCommGrp B
  let E := overHomEquivSchemeHomOver B.X B.X.hom
  have hId : E (𝟙 B.X) = RelativeGroupLaw.idPoint := rfl
  have hp (s : ℕ) : E ((𝟙 B.X) ^ s) = L.nsmul B.X.hom s RelativeGroupLaw.idPoint := by
    induction s with
    | zero =>
        rw [pow_zero, RelativeGroupLaw.nsmul_zero]
        exact RelativeNativeMarkDraft.bundledPoint_one B B.X
    | succ s hs =>
        rw [pow_succ, RelativeGroupLaw.nsmul_succ]
        change overHomEquivSchemeHomOver B.X B.X.hom ((𝟙 B.X) ^ s * 𝟙 B.X) = _
        rw [RelativeNativeMarkDraft.bundledPoint_mul B B.X]
        change L.mul B.X.hom (E ((𝟙 B.X) ^ s)) (E (𝟙 B.X)) = _
        rw [hs, hId]
  exact congrArg Subtype.val (hp m)

theorem nativePowerKernel_finite_of_relative {k : Type u} [Field k]
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) (m : ℕ)
    (hf : IsFinite ((relativeGroupLawOfBundledCommGrp B).schemeKerStr m)) :
    IsFinite (nativePowerKernelStr B m) := by
  have he :
      (1 : basePoint k ⟶ B.X).left =
        ((relativeGroupLawOfBundledCommGrp B).one (𝟙 (Spec (CommRingCat.of k)))).1 :=
    congrArg Subtype.val (RelativeNativeMarkDraft.bundledPoint_one B (basePoint k))
  change IsFinite (pullback.snd (((𝟙 B.X) ^ m).left) ((1 : basePoint k ⟶ B.X).left))
  rw [nativePower_eq_relativeSchemeNsmul, he]
  exact hf

theorem nativeHom_eq_unit_of_finite_powerKernel
    {k : Type u} [Field k] [IsAlgClosed k]
    (N B : CommGrp (Over (Spec (CommRingCat.of k))))
    [PreconnectedSpace N.X.left] [IsReduced N.X.left] [LocallyOfFiniteType N.X.hom]
    [IsSeparated B.X.hom] [LocallyOfFiniteType B.X.hom] (g : N ⟶ B) (m : ℕ)
    (hfinite : IsFinite (nativePowerKernelStr B m))
    (hpower : g.hom.hom.hom ^ m = 1) :
    g.hom.hom.hom = 1 := by
  let f : N.X ⟶ B.X := g.hom.hom.hom
  let e : N.X ⟶ B.X := 1
  let uN : basePoint k ⟶ N.X := 1
  let uB : basePoint k ⟶ B.X := 1
  let t : N.X ⟶ basePoint k := Over.homMk N.X.hom (Category.comp_id N.X.hom)
  have he : e = t ≫ uB := (MonObj.comp_one t).symm
  have hp : f ≫ (𝟙 B.X) ^ m = e := by
    rw [MonObj.comp_pow, Category.comp_id]
    exact hpower
  have hfac : f.left ≫ ((𝟙 B.X) ^ m).left = N.X.hom ≫ uB.left :=
    congrArg Over.Hom.left (hp.trans he)
  let w : N.X.left ⟶ nativePowerKernel B m := pullback.lift f.left N.X.hom hfac
  have hw : w ≫ pullback.fst (((𝟙 B.X) ^ m).left) uB.left = f.left :=
    pullback.lift_fst _ _ _
  let : IsFinite (nativePowerKernelStr B m) := hfinite
  let : IsLocallyArtinian (nativePowerKernel B m) :=
    IsLocallyArtinian.of_locallyQuasiFinite (nativePowerKernelStr B m)
  have hwconst : (fun z : N.X.left => w z).IsConst :=
    w.continuous.isConst_of_preconnectedSpace
  have hfconst (z z' : N.X.left) : f.left z = f.left z' := by
    let i := pullback.fst (((𝟙 B.X) ^ m).left) uB.left
    have h (y : N.X.left) : i (w y) = f.left y :=
      congrArg (fun v : N.X.left ⟶ B.X.left => v y) hw
    exact (h z).symm.trans ((congrArg (fun y : nativePowerKernel B m => i y)
      (hwconst z z')).trans (h z'))
  let s : (Spec (CommRingCat.of k)) := IsLocalRing.closedPoint k
  have hη : uN ≫ f = uB := MonObj.one_comp f
  have hfη : f.left (uN.left s) = uB.left s :=
    congrArg (fun v : basePoint k ⟶ B.X => v.left s) hη
  have heη (z : N.X.left) : e.left z = uB.left s := by
    have h := congrArg (fun v : N.X ⟶ B.X => v.left z) he
    change e.left z = uB.left (N.X.hom z) at h
    exact h.trans (congrArg (fun y : (Spec (CommRingCat.of k)) => uB.left y)
      (Subsingleton.elim _ _))
  let : LocallyOfFiniteType (f.left ≫ B.X.hom) :=
    f.w.symm ▸ (inferInstance : LocallyOfFiniteType N.X.hom)
  apply Over.OverMorphism.ext
  change f.left = e.left
  refine AlgebraicGeometry.ext_of_apply_eq B.X.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    (f.w.trans e.w.symm)
  intro z _ _
  exact (hfconst z (uN.left s)).trans (hfη.trans (heη z).symm)

theorem affineFrobeniusHom_eq_unit_of_finite_powerKernel
    (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] {m r : ℕ}
    [PreconnectedSpace (affineFrobeniusCommGrp k H).X.left]
    [IsReduced (affineFrobeniusCommGrp k H).X.left]
    [LocallyOfFiniteType (affineFrobeniusCommGrp k H).X.hom]
    (j : GroupSchemes.splitTorusAlgebra k r →ₐc[k] H)
    (q : H →ₐc[k] GroupSchemes.splitTorusAlgebra k r)
    (hq : j.comp q = affineGroupPowerPullback k H m)
    (B : CommGrp (Over (Spec (CommRingCat.of k)))) [IsProper B.X.hom]
    (g : affineFrobeniusCommGrp k H ⟶ B)
    (hfinite : IsFinite ((relativeGroupLawOfBundledCommGrp B).schemeKerStr m)) :
    g.hom.hom.hom = 1 :=
  nativeHom_eq_unit_of_finite_powerKernel _ B g m
    (nativePowerKernel_finite_of_relative B m hfinite)
    (affineGroupPower_comp_proper_is_unit k H j q hq B g)

end
end DotTwoMerel

end Src_DotTwoFinitePowerKernelRigidityDraft

section Src_DotTwoFiniteResidueTestRetagDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel

noncomputable section

def finiteResidueTestRetag
    {R k L : Type} [CommRing R] [Field k] [Field L] [Algebra k L]
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (r : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    RelativeTestPoints (relativeGroupLawOfBundledCommGrp A)
      (relativeGroupLawOfBundledCommGrp_comm A) ((finiteFieldTestObj k L).hom ≫ r) ≃+
      Additive (finiteFieldTestObj k L ⟶ ((Over.pullback r).mapCommGrp.obj A).X) := by
  let G := relativeGroupLawOfBundledCommGrp A
  let hc : G.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
  let T := finiteFieldTestObj k L
  let _ := relativePointCommGroup G hc (T.hom ≫ r)
  let _ := overFibreAddCommGroup G hc r T
  let E := ((overFibreHomEquiv r A.X.hom T).trans Additive.ofMul).addEquiv
  exact E.symm.trans (fibreNativePointAddEquiv A r T)

theorem finiteResidueTestRetag_model
    {R k L : Type} [CommRing R] [Field k] [Field L] [Algebra k L]
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (r : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (x : RelativeTestPoints (relativeGroupLawOfBundledCommGrp A)
      (relativeGroupLawOfBundledCommGrp_comm A) ((finiteFieldTestObj k L).hom ≫ r)) :
    (finiteResidueTestRetag A r x).toMul.left ≫ pullback.fst A.X.hom r =
      (relativeTestToPoint x).1 := by
  let G := relativeGroupLawOfBundledCommGrp A
  let hc : G.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
  let T := finiteFieldTestObj k L
  let _ := relativePointCommGroup G hc (T.hom ≫ r)
  let _ := overFibreAddCommGroup G hc r T
  let E := ((overFibreHomEquiv r A.X.hom T).trans Additive.ofMul).addEquiv
  let y := E.symm x
  have hy : (finiteResidueTestRetag A r x).toMul = y :=
    fibreNativePointAddEquiv_toMul A r T y
  calc
    _ = y.left ≫ pullback.fst A.X.hom r := congrArg (fun f => f.left ≫ pullback.fst A.X.hom r) hy
    _ = (relativeTestToPoint (E y)).1 := rfl
    _ = _ := congrArg (fun z => (relativeTestToPoint z).1) (E.apply_symm_apply x)

theorem finiteResidueTestRetag_action
    {R k L : Type} [CommRing R] [Field k] [Field L] [Algebra k L]
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (r : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) (σ : L →ₐ[k] L) :
    let b := (finiteFieldTestObj k L).hom ≫ r
    let a := Spec.map (CommRingCat.ofHom σ.toRingHom)
    ∀ ha : a ≫ b = b,
      (finiteResidueTestRetag A r).toAddMonoidHom.comp
        (relativeTestRestriction (relativeGroupLawOfBundledCommGrp A)
          (relativeGroupLawOfBundledCommGrp_comm A) b b a ha) =
      (finiteFieldCoeffPointAction ((Over.pullback r).mapCommGrp.obj A) σ).comp
        (finiteResidueTestRetag A r).toAddMonoidHom := by
  intro b a ha
  let G := relativeGroupLawOfBundledCommGrp A
  let hc : G.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
  let B := (Over.pullback r).mapCommGrp.obj A
  let E := finiteResidueTestRetag A r (L := L)
  let u := relativeTestRestriction G hc b b a ha
  let v := finiteFieldCoeffPointAction B σ
  apply AddMonoidHom.ext
  intro x
  change E (u x) = v (E x)
  apply Additive.ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have h₁ := finiteResidueTestRetag_model A r (u x)
    have h₂ := finiteResidueTestRetag_model A r x
    change (E (u x)).toMul.left ≫ pullback.fst A.X.hom r =
      (a ≫ (E x).toMul.left) ≫ pullback.fst A.X.hom r
    exact h₁.trans ((relativeTestRestriction_coe G hc b b a ha x).trans
      ((congrArg (fun f => a ≫ f) h₂.symm).trans (Category.assoc _ _ _).symm))
  · exact (Over.w (E (u x)).toMul).trans (Over.w (v (E x)).toMul).symm

end

end DotTwoMerel

end Src_DotTwoFiniteResidueTestRetagDraft

section Src_DotTwoNativeResidueIdentityFrobeniusRetagDraft

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace DotTwoMerel

universe u

noncomputable section


set_option maxHeartbeats 160000 in
set_option maxRecDepth 384 in
private theorem fibreRetag_val {R : Type u} [CommRing R] {X T : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {a b : T ⟶ Spec (CommRingCat.of R)} (h : a = b) (x : SchemeHomOver a f) :
    (relativeCastBaseAddEquiv L h (Additive.ofMul x)).toMul.1 = x.1 := by
  subst b
  rfl

set_option maxHeartbeats 160000 in
set_option maxRecDepth 384 in
private theorem fibreTerminalAddEquiv_model {R k : Type u} [CommRing R] [Field k]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative)
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) (p : FibreTerminalPoint b f) :
    (fibreTerminalAddEquiv L hc b p).toMul.1 = p.left ≫ pullback.fst f b := by
  let J : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  change (relativeCastBaseAddEquiv L (Category.id_comp b)
    (Additive.ofMul (overFibreHomEquiv b f J p))).toMul.1 = _
  exact fibreRetag_val L (Category.id_comp b) _

set_option maxHeartbeats 160000 in
set_option maxRecDepth 384 in
theorem relativeTestPoints_nativeFibreAddEquiv_model
    {R k : Type u} [CommRing R] [Field k]
    (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (x : RelativeTestPoints (relativeGroupLawOfBundledCommGrp A)
      (relativeGroupLawOfBundledCommGrp_comm A) b) :
    (relativeTestPoints_nativeFibreAddEquiv A b x).toMul.left ≫ pullback.fst A.X.hom b =
      (relativeTestToPoint x).1 := by
  let L := relativeGroupLawOfBundledCommGrp A
  let hc : L.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
  let J : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  letI : Group (SchemeHomOver b A.X.hom) := L.pointGroup b
  letI : AddCommGroup (J ⟶ Over.mk (pullback.snd A.X.hom b)) := overFibreAddCommGroup L hc b J
  let p := fibreTerminalAddEquiv L hc b
  let y := p.symm x
  have h : (relativeTestPoints_nativeFibreAddEquiv A b x).toMul = y :=
    fibreNativePointAddEquiv_toMul A b J y
  have h₁ := congrArg (fun z : FibreTerminalPoint b A.X.hom =>
    z.left ≫ pullback.fst A.X.hom b) h
  have h₂ := (fibreTerminalAddEquiv_model L hc b y).symm
  have h₃ : (fibreTerminalAddEquiv L hc b y).toMul.1 = (relativeTestToPoint x).1 :=
    congrArg (fun z : Additive (SchemeHomOver b A.X.hom) => z.toMul.1)
      (p.apply_symm_apply x)
  exact h₁.trans (h₂.trans h₃)

set_option maxHeartbeats 160000 in
set_option maxRecDepth 384 in
def geometricFibreCoefficientIso {R k : Type u} [CommRing R] [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) [IsIso a] (ha : a ≫ b = b) :
    pullback f b ≅ pullback f b := by
  letI : IsIso (geometricFibreCoefficientAction f b a ha) :=
    geometricFibreCoefficientAction_isIso f b a ha
  exact asIso (geometricFibreCoefficientAction f b a ha)

set_option maxHeartbeats 160000 in
set_option maxRecDepth 384 in
def nativeFibreCoefficientPointAction
    {R k : Type u} [CommRing R] [Field k] (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (ha : a ≫ b = b) :
    nativeAdditiveFieldPoints ((Over.pullback b).mapCommGrp.obj A) →+
      nativeAdditiveFieldPoints ((Over.pullback b).mapCommGrp.obj A) :=
  let p := relativeTestPoints_nativeFibreAddEquiv A b
  let L := relativeGroupLawOfBundledCommGrp A
  let hc : L.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
  p.toAddMonoidHom.comp ((relativeTestRestriction L hc b b a ha).comp p.symm.toAddMonoidHom)

set_option maxHeartbeats 160000 in
set_option maxRecDepth 384 in
theorem nativeFibreCoefficientPointAction_coe
    {R k : Type u} [CommRing R] [Field k] (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) [IsIso a] (ha : a ≫ b = b)
    (x : nativeAdditiveFieldPoints ((Over.pullback b).mapCommGrp.obj A)) :
    (nativeFibreCoefficientPointAction A b a ha x).toMul.left =
      a ≫ x.toMul.left ≫ (geometricFibreCoefficientIso A.X.hom b a ha).inv := by
  letI : IsIso (geometricFibreCoefficientAction A.X.hom b a ha) :=
    geometricFibreCoefficientAction_isIso A.X.hom b a ha
  let L := relativeGroupLawOfBundledCommGrp A
  let hc : L.IsCommutative := relativeGroupLawOfBundledCommGrp_comm A
  let p := relativeTestPoints_nativeFibreAddEquiv A b
  let y := p.symm x
  let z := relativeTestRestriction L hc b b a ha y
  let x₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (pullback.snd A.X.hom b) :=
    ⟨x.toMul.left, Over.w x.toMul⟩
  obtain ⟨hs, hf⟩ := geometricFibreCoefficientAction_on_section b a ha x₀
  have hy : (relativeTestToPoint y).1 = x.toMul.left ≫ pullback.fst A.X.hom b := by
    have h := relativeTestPoints_nativeFibreAddEquiv_model A b y
    change (p (p.symm x)).toMul.left ≫ pullback.fst A.X.hom b = _ at h
    rw [p.apply_symm_apply] at h
    exact h.symm
  apply pullback.hom_ext
  · change (p z).toMul.left ≫ pullback.fst A.X.hom b =
      (a ≫ x.toMul.left ≫ (geometricFibreCoefficientIso A.X.hom b a ha).inv) ≫ pullback.fst A.X.hom b
    have hz : (relativeTestToPoint z).1 = a ≫ (relativeTestToPoint y).1 :=
      relativeTestRestriction_coe L hc b b a ha y
    calc
      (p z).toMul.left ≫ pullback.fst A.X.hom b = (relativeTestToPoint z).1 :=
        relativeTestPoints_nativeFibreAddEquiv_model A b z
      _ = a ≫ (relativeTestToPoint y).1 := hz
      _ = a ≫ (x.toMul.left ≫ pullback.fst A.X.hom b) :=
        congrArg (fun m : Spec (CommRingCat.of k) ⟶ A.X.left => a ≫ m) hy
      _ = (a ≫ x.toMul.left ≫ (geometricFibreCoefficientIso A.X.hom b a ha).inv) ≫
          pullback.fst A.X.hom b := hf.symm
  · exact (Over.w (nativeFibreCoefficientPointAction A b a ha x).toMul).trans hs.symm

set_option maxHeartbeats 160000 in
set_option maxRecDepth 384 in
theorem exists_nativeIdentityCoefficientPointAction
    {R k : Type u} [CommRing R] [Field k] (A : CommGrp (Over (Spec (CommRingCat.of R))))
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) [IsIso a] (ha : a ≫ b = b)
    {H : CommGrp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ (Over.pullback b).mapCommGrp.obj A) [IsOpenImmersion i.hom.hom.hom.left]
    (e : H.X.left ≅ H.X.left)
    (he : e.hom ≫ i.hom.hom.hom.left =
      i.hom.hom.hom.left ≫ geometricFibreCoefficientAction A.X.hom b a ha) :
    ∃ h : nativeAdditiveFieldPoints H →+ nativeAdditiveFieldPoints H,
      (nativeAdditiveFieldPointMap i).comp h =
        (nativeFibreCoefficientPointAction A b a ha).comp (nativeAdditiveFieldPointMap i) ∧
      ∀ x, (h x).toMul.left = a ≫ x.toMul.left ≫ e.inv := by
  letI : IsIso (geometricFibreCoefficientAction A.X.hom b a ha) :=
    geometricFibreCoefficientAction_isIso A.X.hom b a ha
  let c := i.hom.hom.hom.left
  let inc := nativeAdditiveFieldPointMap i
  let φ := nativeFibreCoefficientPointAction A b a ha
  have hc : c ≫ pullback.snd A.X.hom b = H.X.hom := Over.w i.hom.hom.hom
  let sectionOf (x : nativeAdditiveFieldPoints H) :
      SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (c ≫ pullback.snd A.X.hom b) :=
    ⟨x.toMul.left, by rw [hc]; exact Over.w x.toMul⟩
  let act (x : nativeAdditiveFieldPoints H) : nativeAdditiveFieldPoints H :=
    Additive.ofMul (Over.homMk (a ≫ x.toMul.left ≫ e.inv) (by
      rw [← hc]
      exact (geometricIdentityCoefficientAction_on_section b a ha c e he (sectionOf x)).1))
  have hact (x : nativeAdditiveFieldPoints H) : inc (act x) = φ (inc x) := by
    apply Additive.ext
    apply Over.OverMorphism.ext
    change (a ≫ x.toMul.left ≫ e.inv) ≫ c =
      (nativeFibreCoefficientPointAction A b a ha (inc x)).toMul.left
    have hsect : (a ≫ x.toMul.left ≫ e.inv) ≫ c =
        a ≫ (inc x).toMul.left ≫ (geometricFibreCoefficientIso A.X.hom b a ha).inv :=
      (geometricIdentityCoefficientAction_on_section b a ha c e he (sectionOf x)).2
    exact hsect.trans (nativeFibreCoefficientPointAction_coe A b a ha (inc x)).symm
  have hi : Function.Injective inc := nativeAdditiveFieldPointMap_injective i
  let h : nativeAdditiveFieldPoints H →+ nativeAdditiveFieldPoints H :=
    { toFun := act
      map_zero' := hi (by rw [hact, map_zero, map_zero])
      map_add' := fun x y => hi (by rw [hact, map_add, map_add, map_add, hact, hact]) }
  exact ⟨h, AddMonoidHom.ext hact, fun _ => rfl⟩

end
end DotTwoMerel

end Src_DotTwoNativeResidueIdentityFrobeniusRetagDraft

section Src_DotTwoProperPowerImageReciprocalCharpolyDraft

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct CategoryTheory.MonObj

namespace DotTwoMerel.FrobeniusReciprocalPolynomialDraft
noncomputable section
open NativePowerBaseChangeDraft NativePowerPointFactorDraft

theorem exists_finiteProperPowerImageTateEquiv
    {k L : Type} [Field k] [Field L] [Algebra k L]
    {P H : CommGrp (Over (Spec (CommRingCat.of k)))}
    (a : H ⟶ P) (i : P ⟶ H) [IsClosedImmersion i.hom.hom.hom.left]
    (p ℓ m : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (hf : a ≫ i = nativePower H (p ^ m))
    (σ : L →ₐ[k] L) :
    let V (N : CommGrp (Over (Spec (CommRingCat.of k)))) :=
      ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ N.X))
    let f (N : CommGrp (Over (Spec (CommRingCat.of k)))) :=
      (TateModule.map ℓ (finiteFieldCoeffPointAction (k := k) (L := L) N σ)).baseChange ℚ_[ℓ]
    ∃ e : V P ≃ₗ[ℚ_[ℓ]] V H, e.toLinearMap.comp (f P) = (f H).comp e.toLinearMap := by
  intro V f
  let I := finiteFieldTestAdditiveMap (k := k) (L := L) i
  let A := finiteFieldTestAdditiveMap (k := k) (L := L) a
  have hi : Function.Injective I := finiteFieldTestAdditiveMap_injective_of_closed (L := L) i
  have hcop : ℓ.Coprime (p ^ m) := by
    simpa only [pow_one] using Nat.coprime_pow_primes 1 m
      (Fact.out : ℓ.Prime) (Fact.out : p.Prime) hpℓ.symm
  have hndvd := (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp hcop
  have hfact (x : Additive (finiteFieldTestObj k L ⟶ H.X)) : I (A x) = p ^ m • x :=
    finiteFieldTestAdditiveMap_factor_nativePower (L := L) a i (p ^ m) hf x
  let z : finiteFieldTestObj k L ⟶ finiteFieldTestObj k L :=
    Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (finiteFieldTest_over σ)
  let _ : AddCommGroup (Additive (finiteFieldTestObj k L ⟶ P.X)) :=
    finiteFieldPointGroups P (finiteFieldTestObj k L)
  let _ : AddCommGroup (Additive (finiteFieldTestObj k L ⟶ H.X)) :=
    finiteFieldPointGroups H (finiteFieldTestObj k L)
  have hact (x : Additive (finiteFieldTestObj k L ⟶ P.X)) :
      I (finiteFieldCoeffPointAction P σ x) = finiteFieldCoeffPointAction H σ (I x) :=
    Category.assoc z x.toMul i.hom.hom.hom
  let E := tateEquiv_of_mul_factor I A hi (p ^ m) hndvd hfact (ℓ := ℓ)
  let u := TateModule.map ℓ (finiteFieldCoeffPointAction (k := k) (L := L) P σ)
  let v := TateModule.map ℓ (finiteFieldCoeffPointAction (k := k) (L := L) H σ)
  have he : E.toLinearMap.comp u = v.comp E.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact hact ((x : ℕ → Additive (finiteFieldTestObj k L ⟶ P.X)) n)
  let e := E.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  refine ⟨e, ?_⟩
  change e.toLinearMap.comp (u.baseChange ℚ_[ℓ]) = (v.baseChange ℚ_[ℓ]).comp e.toLinearMap
  simpa only [e, LinearMap.baseChange_comp, LinearEquiv.coe_baseChange] using
    congrArg (LinearMap.baseChange ℚ_[ℓ]) he

theorem exists_finiteProperPowerImage_reciprocal_charpoly
    {k L : Type} [Field k] [Fintype k] [Field L] [Algebra k L] [IsAlgClosure k L]
    {P H : CommGrp (Over (Spec (CommRingCat.of k)))}
    [IsProper P.X.hom] [Smooth P.X.hom] [GeometricallyConnected P.X.hom]
    (a : H ⟶ P) (i : P ⟶ H) [IsClosedImmersion i.hom.hom.hom.left]
    (p ℓ m : ℕ) [CharP k p] [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (hf : a ≫ i = nativePower H (p ^ m))
    (d : ℕ) (hdim : topologicalKrullDim P.X.left = d) (y : P.X.left)
    (σ : L →ₐ[k] L) (hσ : ∀ z : L, σ z = z ^ Fintype.card k) :
    let V := ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (Additive (finiteFieldTestObj k L ⟶ H.X))
    let f := (TateModule.map ℓ (finiteFieldCoeffPointAction (k := k) (L := L) H σ)).baseChange ℚ_[ℓ]
    ∃ (Q : ℤ[X]) (c : Fin d → ℚ) (b : Module.Basis (Fin (2 * d)) ℚ_[ℓ] V),
      Q.Monic ∧ Q.map (Int.castRingHom ℚ) = MerelFD.linePoly (Fintype.card k : ℚ) c ∧
      (LinearMap.toMatrix b b f).charpoly = (Q.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℚ_[ℓ]) := by
  intro V f
  let fP := (TateModule.map ℓ (finiteFieldCoeffPointAction (k := k) (L := L) P σ)).baseChange ℚ_[ℓ]
  obtain ⟨e, he⟩ := exists_finiteProperPowerImageTateEquiv a i p ℓ m hpℓ hf σ
  obtain ⟨Q, c, b, hm, hc, hQ⟩ :=
    exists_native_frobenius_reciprocal_charpoly P d hdim y σ hσ p ℓ hpℓ
  let b' := b.map e
  have hconj : e.symm.toLinearMap.comp (f.comp e.toLinearMap) = fP := by
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun he x
    change e (fP x) = f (e x) at hx
    change e.symm (f (e x)) = fP x
    rw [← hx, e.symm_apply_apply]
  refine ⟨Q, c, b', hm, hc, ?_⟩
  have ht : LinearMap.toMatrix b' b' f =
      LinearMap.toMatrix b b (e.symm.toLinearMap.comp (f.comp e.toLinearMap)) := rfl
  exact (congrArg Matrix.charpoly (ht.trans (congrArg (LinearMap.toMatrix b b) hconj))).trans hQ

end
end DotTwoMerel.FrobeniusReciprocalPolynomialDraft

end Src_DotTwoProperPowerImageReciprocalCharpolyDraft

section Src_DotTwoSemiabelianDescendedAction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace DotTwoMerel
noncomputable section
universe u

theorem semiabelian_projection_isIso_of_descended_rank
    {K : Type u} [Field K] {G : CommGrp (Over (Spec (CommRingCat.of K)))}
    (E : SemiabelianExtension G)
    {r : ℕ} (e : E.torus ≅ GroupSchemes.splitTorus K r)
    {S R : Type*} [Ring S] [Ring R] [IsDomain R] [CharZero R] {g : ℕ}
    (eSR : S ≃+* R)
    (a : S → (G ⟶ G)) (hone : a 1 = 𝟙 G)
    (hmul : ∀ x y, a (x * y) = a y ≫ a x)
    (hadd : ∀ x y, a (x + y) = pointwiseTorusProduct (a x) (a y))
    (hg : 0 < g) (hr : Module.rank ℚ (ℚ ⊗[ℤ] R) = ((2 * g : ℕ) : Cardinal))
    (hdim : topologicalKrullDim G.X.left ≤ (g : WithBot ℕ∞)) :
    IsIso E.projection.hom.hom.hom.left := by
  let _ : Module.IsTorsionFree ℤ R := MerelRationalDivision.intTorsionFreeOfCharZeroDomain R
  let _ : DivisionRing (ℚ ⊗[ℤ] R) :=
    MerelRationalDivision.divisionRingRatTensorOfRank R hr
  let eD : (ℚ ⊗[ℤ] R) ≃ₐ[ℚ] (ℚ ⊗[ℤ] S) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) eSR.symm.toIntAlgEquiv
  have hf : Module.finrank ℚ (ℚ ⊗[ℤ] R) = 2 * g := by
    rw [Module.finrank, hr, Cardinal.toNat_natCast]
  exact semiabelian_projection_isIso_of_maximal_action E e a hone hmul hadd eD hg hf hdim

end
end DotTwoMerel

end Src_DotTwoSemiabelianDescendedAction

section Src_DotTwoTamePort088

noncomputable section

open Polynomial

namespace DiscreteValuationField
open ValuationTheory.DiscreteValuationField

universe u

theorem MonicResidualCoprimeFactorLifting.leadingCoeff_unit_branch
    {K : Type u} [Field K] {V : ValuationSubring K}
    (hlift : MonicResidualCoprimeFactorLifting V)
    {Q : Polynomial V} (hQprim : Q.IsPrimitive)
    (hQirr : Irreducible (Q.map V.subtype))
    (hlead : IsUnit Q.leadingCoeff) :
    let qbar := Q.map (IsLocalRing.residue V)
    qbar.natDegree = Q.natDegree ∧
      ∀ a b : Polynomial (IsLocalRing.ResidueField V),
        qbar = a * b → IsCoprime a b →
          a.natDegree = 0 ∨ b.natDegree = 0 := by
  let qbar : Polynomial (IsLocalRing.ResidueField V) :=
    Q.map (IsLocalRing.residue V)
  have hdegree : qbar.natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff
      (IsLocalRing.residue V) hlead
  refine ⟨hdegree, ?_⟩
  intro a b hfactor hcoprime
  let u : Vˣ := hlead.unit
  let F : Polynomial V := Polynomial.C ((u⁻¹ : Vˣ) : V) * Q
  have hu : (u : V) = Q.leadingCoeff := hlead.unit_spec
  have hFmonic : F.Monic := by
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    change (((u⁻¹ : Vˣ) : V) * Q.leadingCoeff) = 1
    rw [← hu]
    exact Units.inv_mul u
  have hscalarUnitK : IsUnit (((u⁻¹ : Vˣ) : V) : K) := by
    exact isUnit_iff_ne_zero.mpr
      (V.subtype_injective.ne (Units.ne_zero (u⁻¹ : Vˣ)))
  have hCunitK :
      IsUnit (Polynomial.C (((u⁻¹ : Vˣ) : V) : K)) :=
    Polynomial.isUnit_C.mpr hscalarUnitK
  have hFmap :
      F.map V.subtype =
        Polynomial.C (((u⁻¹ : Vˣ) : V) : K) * Q.map V.subtype := by
    dsimp [F]
    rw [Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hFirr : Irreducible (F.map V.subtype) := by
    have hassoc : Associated (F.map V.subtype) (Q.map V.subtype) := by
      rw [hFmap]
      exact associated_unit_mul_left _ _ hCunitK
    exact hassoc.symm.irreducible hQirr
  let c : IsLocalRing.ResidueField V :=
    IsLocalRing.residue V (((u⁻¹ : Vˣ) : V))
  have hcunit : IsUnit c :=
    (IsLocalRing.residue V).isUnit_map (Units.isUnit (u⁻¹ : Vˣ))
  have hCunit : IsUnit (Polynomial.C c) :=
    Polynomial.isUnit_C.mpr hcunit
  let a' : Polynomial (IsLocalRing.ResidueField V) := Polynomial.C c * a
  have hfactor' : F.map (IsLocalRing.residue V) = a' * b := by
    dsimp [F, a', c]
    rw [Polynomial.map_mul, Polynomial.map_C, hfactor]
    ring
  have hcoprime' : IsCoprime a' b :=
    (isCoprime_mul_unit_left_left hCunit a b).2 hcoprime
  have hqbar0 : qbar ≠ 0 :=
    residue_ne_zero_of_isPrimitive_valuationSubring V hQprim
  have hab0 : a ≠ 0 ∧ b ≠ 0 := by
    have hab : a * b ≠ 0 := by
      rw [← hfactor]
      exact hqbar0
    exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab⟩
  have ha'0 : a' ≠ 0 := by
    dsimp [a']
    exact mul_ne_zero hCunit.ne_zero hab0.1
  have ha'lead0 : a'.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr ha'0
  have hleadProduct : a'.leadingCoeff * b.leadingCoeff = 1 := by
    have hproductMonic : (a' * b).Monic := by
      rw [← hfactor']
      exact hFmonic.map (IsLocalRing.residue V)
    simpa only [Polynomial.Monic, Polynomial.leadingCoeff_mul] using hproductMonic
  let A : Polynomial (IsLocalRing.ResidueField V) :=
    Polynomial.C a'.leadingCoeff⁻¹ * a'
  let B : Polynomial (IsLocalRing.ResidueField V) :=
    Polynomial.C a'.leadingCoeff * b
  have hAmonic : A.Monic := by
    dsimp [A]
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    exact inv_mul_cancel₀ ha'lead0
  have hBmonic : B.Monic := by
    dsimp [B]
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    exact hleadProduct
  have hfactorAB : F.map (IsLocalRing.residue V) = A * B := by
    rw [hfactor']
    dsimp [A, B]
    rw [show
      (Polynomial.C a'.leadingCoeff⁻¹ * a') *
          (Polynomial.C a'.leadingCoeff * b) =
        (Polynomial.C a'.leadingCoeff⁻¹ *
          Polynomial.C a'.leadingCoeff) * (a' * b) by ring]
    rw [← Polynomial.C_mul, inv_mul_cancel₀ ha'lead0, Polynomial.C_1, one_mul]
  have hCinvUnit : IsUnit (Polynomial.C a'.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (inv_ne_zero ha'lead0))
  have hCleadUnit : IsUnit (Polynomial.C a'.leadingCoeff) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha'lead0)
  have hcoprimeAB : IsCoprime A B := by
    dsimp [A, B]
    exact
      (isCoprime_mul_units_left hCinvUnit hCleadUnit a' b).2 hcoprime'
  have hdegrees : A.natDegree = 0 ∨ B.natDegree = 0 :=
    hlift.irreducible_monic_reduction_coprime_factor_degree_zero
      hFmonic hFirr hAmonic hBmonic hfactorAB hcoprimeAB
  have hAdegree : A.natDegree = a'.natDegree := by
    dsimp [A]
    rw [Polynomial.natDegree_mul hCinvUnit.ne_zero ha'0,
      Polynomial.natDegree_C, Nat.zero_add]
  have hBdegree : B.natDegree = b.natDegree := by
    dsimp [B]
    rw [Polynomial.natDegree_mul hCleadUnit.ne_zero hab0.2,
      Polynomial.natDegree_C, Nat.zero_add]
  have ha'degree : a'.natDegree = a.natDegree := by
    dsimp [a']
    rw [Polynomial.natDegree_mul hCunit.ne_zero hab0.1,
      Polynomial.natDegree_C, Nat.zero_add]
  exact hdegrees.elim
    (fun hA ↦ Or.inl (ha'degree.symm.trans (hAdegree.symm.trans hA)))
    (fun hB ↦ Or.inr (hBdegree.symm.trans hB))

theorem primitiveIrreducibleReductionProperty_of_monicResidualCoprimeFactorLifting
    {K : Type u} [Field K] (V : ValuationSubring K)
    (hlift : MonicResidualCoprimeFactorLifting V) :
    PrimitiveIrreducibleReductionProperty V := by
  intro Q hQprim hQirr
  let qbar : Polynomial (IsLocalRing.ResidueField V) :=
    Q.map (IsLocalRing.residue V)
  have hqbar0 : qbar ≠ 0 :=
    residue_ne_zero_of_isPrimitive_valuationSubring V hQprim
  by_cases hlead : IsUnit Q.leadingCoeff
  · have hbranch := hlift.leadingCoeff_unit_branch hQprim hQirr hlead
    exact ⟨Or.inr hbranch.1, hbranch.2⟩
  · let L : Type u := (Q.map V.subtype).SplittingField
    obtain ⟨B, _hB, _hlocal, _hpullback, hExt⟩ :=
      (open ValuationTheory.DiscreteValuationField.Valuation in
        exists_extension_valuationSubring_with_hasExtension (L := L) V.valuation)
    let : V.valuation.HasExtension B.valuation := hExt
    let : Normal K L :=
      Normal.of_isSplittingField (Q.map V.subtype)
    have hsplit :
        ((Q.map V.subtype).map (algebraMap K L)).Splits :=
      IsSplittingField.splits L (Q.map V.subtype)
    have hrootsEq : ∀ {a b : L},
        a ∈ ((Q.map V.subtype).map (algebraMap K L)).roots →
        b ∈ ((Q.map V.subtype).map (algebraMap K L)).roots →
        B.valuation a = B.valuation b := by
      intro a b ha hb
      exact hlift.irreducible_roots_same_valuation B hQirr hsplit ha hb
    have hdegree : qbar.natDegree = 0 :=
      (open AlgebraicNumberTheory.Valuations in
        primitive_irreducible_reduction_natDegree_zero_of_leadingCoeff_nonunit_of_roots_eq
          V B Q hQprim hQirr hlead hrootsEq)
    refine ⟨Or.inl hdegree, ?_⟩
    intro a b hfactor _hcoprime
    have hab : a * b ≠ 0 := by
      rw [← hfactor]
      exact hqbar0
    have hmulDegree :=
      Polynomial.natDegree_mul (left_ne_zero_of_mul hab)
        (right_ne_zero_of_mul hab)
    have hsum : a.natDegree + b.natDegree = 0 := by
      rw [← hmulDegree, ← hfactor, hdegree]
    exact Or.inl (Nat.eq_zero_of_add_eq_zero_right hsum)

theorem henselianValuationExtension
    {K : Type u} [Field K] (V : ValuationSubring K)
    (hlift : MonicResidualCoprimeFactorLifting V) :
    HenselFactorizationProperty V :=
  henselFactorization_of_primitiveIrreducibleReductionProperty V
    (primitiveIrreducibleReductionProperty_of_monicResidualCoprimeFactorLifting
      V hlift)

theorem henselianValuationExtension_iff
    {K : Type u} [Field K] (V : ValuationSubring K) :
    MonicResidualCoprimeFactorLifting V ↔ HenselFactorizationProperty V :=
  ⟨henselianValuationExtension V,
    monicResidualCoprimeFactorLifting_of_henselFactorization⟩

end DiscreteValuationField

end

end Src_DotTwoTamePort088
